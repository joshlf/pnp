import PNP.S12ToG1StarBussBasic

/-!
# Cobham `lrn` Step Axioms, `G_1^*` Order/Min Combinators, & Core `BussBasicAx` Compilation

This module completes the propositional `G_1^*` compilation of all 14 pure `PV1EqAx` defining
equations and establishes the order, decidability, `addBvMin`, parity, and `bitLen` foundation for
Buss's `BASIC` axioms (Krajíček and Pudlák 1990; Krajíček 1995, Ch. 9):

1. **Section 1 — Cobham `lrnStepEven`, `lrnStepOdd`, and Choice-Free `PV1EqAxData`:**
   - Shifted `halfTerm` prefix equivalence `g0StarB_lrnPrev_eq_halfTerm`.
   - Uniform parity-indexed `lrn` step theorem `g1StarB_pv1Eq_lrnStep` (`lrnStepEven`,
     `lrnStepOdd`).
   - Choice-free `Type` reification `PV1EqAxData`, `pv1EqAx_to_nonempty_data`, and
     `g1StarB_pv1EqAxData`.
2. **Section 2 — `G_1^*` Order/Disjunction Bridges & `addBvMin` Propositional Order Laws:**
   - `G_1^*` `.le`, `.disj`, and dual `circuitSigma ↔ circuitPi` `polyCost` bridges (`g1StarB_proveLeR`,
     `gStarB_orR_poly`, `g1StarB_circuit_lem`, `g1StarB_proveImpLeLeR`, `g1StarB_proveImpConjLeLeR`,
     `g1StarB_proveImpConjLeEqR`).
   - Propositional `addBvMin` order laws (`g0StarB_le_split_mid`, `g0StarB_addBvMin_le_left`).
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

/-! ## Private Kernel & LRN/PolyBound Helpers -/

private theorem baLe {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

private theorem baRuleM {k : Nat} {Γs : List (BoolForm k)} {goal : BoolForm k}
    (h1 : Γs.all (fun g => Nat.ble g.size 50) = true) (h2 : Nat.ble goal.size 50 = true) :
    (∀ g ∈ Γs, g.size ≤ 50) ∧ goal.size ≤ 50 :=
  ⟨fun g hg => Nat.le_of_ble_eq_true (List.all_eq_true.mp h1 g hg), Nat.le_of_ble_eq_true h2⟩

private theorem baFin1 {P : Fin 1 → Prop} (h0 : P ⟨0, Nat.zero_lt_one⟩) : ∀ i : Fin 1, P i
  | ⟨0, _⟩ => h0 | ⟨_ + 1, h⟩ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 1 _))

private theorem baFin2 {P : Fin 2 → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ _⟩) (h1 : P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) :
    ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, h⟩ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 _))

private theorem baFin3 {P : Fin 3 → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ _⟩) (h1 : P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩)
    (h2 : P ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
  | ⟨_ + 3, h⟩ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 _))

private theorem baFin6 {P : Fin 6 → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ _⟩) (h1 : P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩)
    (h2 : P ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩)
    (h3 : P ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))⟩)
    (h4 : P ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))))⟩)
    (h5 : P ⟨5, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ
      (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))))⟩) : ∀ i : Fin 6, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5
  | ⟨_ + 6, h⟩ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 _))

private theorem baIn1 {α : Type} {P : α → Prop} {a : α} (ha : P a) : ∀ g ∈ [a], P g
  | _, .head _ => ha

private theorem baIn2 {α : Type} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) :
    ∀ g ∈ [a, b], P g
  | _, .head _ => ha | _, .tail _ (.head _) => hb

private theorem baIn4 {α : Type} {P : α → Prop} {a b c d : α}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) : ∀ g ∈ [a, b, c, d], P g
  | _, .head _ => ha | _, .tail _ (.head _) => hb
  | _, .tail _ (.tail _ (.head _)) => hc | _, .tail _ (.tail _ (.tail _ (.head _))) => hd

private theorem fin_cases_consBounds {k : Nat} (f : Fin (k + 1) → Nat) :
    consBounds (f 0) (fun i => f i.succ) = f := by
  funext i; cases i using Fin.cases <;> rfl

private theorem fin_cases_consBounds_pair {ctx k : Nat} {m : Fin ctx → Nat}
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) :
    consBounds (termWidth m x) (fun j => termWidth m (ys j)) = fun i => termWidth m (Fin.cases x ys i) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem fin_cases2_consBounds {k : Nat} (a b : Nat) (f : Fin k → Nat) :
    (fun i : Fin (k + 2) => Fin.cases a (Fin.cases b f) i) = consBounds a (consBounds b f) := by
  funext i; cases i using Fin.cases with | zero => rfl | succ i1 => cases i1 using Fin.cases <;> rfl

private theorem lrn_boundFn_idx_lt {k Wbd : Nat} {bound : PV1Func false (k + 1)}
    {ws : Fin (k + 1) → Nat} (hEq : funcOutWidth bound (consBounds (ws 0) (fun i => ws i.succ)) = Wbd)
    (j : Fin Wbd) : j.val < funcOutWidth bound (consBounds (ws 0) (fun i => ws i.succ)) := hEq ▸ j.isLt

private theorem compileLRNLoop_eq_of_d_eq {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit)
    (xw : Fin W0 → Nat) (zw : Nat) (hx : ∀ j, xw j < c.size) (hz : zw < c.size)
    (s0 : ∀ c' (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat), c.LogicExtends c' →
      (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
    (s1 : ∀ c' (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat), c.LogicExtends c' →
      (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
    (bd : ∀ c' (curW : Fin W0 → Nat), c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
    (hw : Wbd ≤ Wout) (bs : Fin Wout → Nat) (hbs : ∀ j, bs j < c.size)
    {d₁ d₂ : Nat} (hd₁ : d₁ ≤ W0) (hd₂ : d₂ ≤ W0) (hEq : d₁ = d₂) :
    compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d₁ hd₁ =
      compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d₂ hd₂ := by subst hEq; rfl

private theorem compileLRNLoop_extends_le {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit)
    (xw : Fin W0 → Nat) (zw : Nat) (hx : ∀ j, xw j < c.size) (hz : zw < c.size)
    (s0 : ∀ c' (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat), c.LogicExtends c' →
      (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
    (s1 : ∀ c' (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat), c.LogicExtends c' →
      (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
    (bd : ∀ c' (curW : Fin W0 → Nat), c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
    (hw : Wbd ≤ Wout) (bs : Fin Wout → Nat) (hbs : ∀ j, bs j < c.size)
    (d₀ : Nat) (hd₀ : d₀ ≤ W0) (d : Nat) (hd : d ≤ W0) (hle : d₀ ≤ d) :
    (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d₀ hd₀).circuit.Extends
      (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d hd).circuit := by
  induction d with
  | zero => have h0 : d₀ = 0 := Nat.le_zero.mp hle; subst h0; exact c.extends_refl
  | succ d0 ih =>
      if hlt : d₀ < d0 + 1 then
        let rP := compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d0 (by omega)
        exact (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d₀ hd₀).circuit.extends_trans
          (ih (by omega) (by omega)) (rP.circuit.extends_of_logicExtends
            (compileLRNStep_extends_prev c xw zw hx hz s0 s1 bd rP (W0 - (d0 + 1)) (by omega)))
      else
        have heq : d₀ = d0 + 1 := by omega
        subst heq
        exact (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs (d0 + 1) hd).circuit.extends_refl

private theorem peval_add3 {a b c : PolyBound} {M : Nat} :
    a.eval M + b.eval M + c.eval M ≤ ((a.add b).add c).eval M :=
  Nat.le_trans (Nat.add_le_add_right (PolyBound.le_eval_add a b M) _) (PolyBound.le_eval_add _ c M)

private theorem peval_mul_const (c : Nat) (p : PolyBound) (M : Nat) :
    (c + 1) * p.eval M ≤ ((PolyBound.const c).mul p).eval M := by
  simp only [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.le_refl _

private theorem peval_add_const (p : PolyBound) (c M : Nat) :
    p.eval M + (c + 1) ≤ (p.add (PolyBound.const c)).eval M := by
  simpa only [PolyBound.eval_const] using PolyBound.le_eval_add p (PolyBound.const c) M

private theorem peval_fout_maxL {k1 k2 : Nat} (f : PV1Func false k1) (g : PV1Func false k2)
    {ws : Fin k1 → Nat} {M : Nat} (hw : maxBitBound ws ≤ M) :
    funcOutWidth f ws ≤ ((lenPoly f).max (lenPoly g)).eval M :=
  Nat.le_trans (funcOutWidth_le_lenPoly f ws)
    (Nat.le_trans ((lenPoly f).eval_mono hw) (PolyBound.le_eval_max_left _ _ _))

private theorem peval_fout_maxR {k1 k2 : Nat} (f : PV1Func false k1) (g : PV1Func false k2)
    {ws : Fin k2 → Nat} {M : Nat} (hw : maxBitBound ws ≤ M) :
    funcOutWidth g ws ≤ ((lenPoly f).max (lenPoly g)).eval M :=
  Nat.le_trans (funcOutWidth_le_lenPoly g ws)
    (Nat.le_trans ((lenPoly g).eval_mono hw) (PolyBound.le_eval_max_right _ _ _))

private theorem peval_fout_compL {k1 k2 : Nat} (f : PV1Func false k1) (g : PV1Func false k2)
    {ws : Fin k1 → Nat} {c : PolyBound} {M N : Nat} (hw : maxBitBound ws ≤ M) (hMN : M ≤ c.eval N) :
    funcOutWidth f ws ≤ (((lenPoly f).max (lenPoly g)).comp c).eval N :=
  Nat.le_trans (peval_fout_maxL f g (Nat.le_trans hw hMN)) (PolyBound.le_eval_comp _ c N)

private theorem peval_fout_compR {k1 k2 : Nat} (f : PV1Func false k1) (g : PV1Func false k2)
    {ws : Fin k2 → Nat} {c : PolyBound} {M N : Nat} (hw : maxBitBound ws ≤ M) (hMN : M ≤ c.eval N) :
    funcOutWidth g ws ≤ (((lenPoly f).max (lenPoly g)).comp c).eval N :=
  Nat.le_trans (peval_fout_maxR f g (Nat.le_trans hw hMN)) (PolyBound.le_eval_comp _ c N)

private theorem lrn_mArgs_x_le {ctx k : Nat} {m : Fin ctx → Nat} {M : Nat} (hM : maxBitBound m ≤ M)
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) :
    termWidth m x ≤ ((termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))).eval M :=
  Nat.le_trans (termWidth_le_poly m x)
    (Nat.le_trans ((termBitPoly x).eval_mono hM) (PolyBound.le_eval_max_left _ _ M))

private theorem lrn_mArgs_ys_le {ctx k : Nat} {m : Fin ctx → Nat} {M : Nat} (hM : maxBitBound m ≤ M)
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) :
    maxBitBound (fun j => termWidth m (ys j)) ≤
      ((termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))).eval M :=
  maxBitBound_le fun j => Nat.le_trans (termWidth_le_poly m (ys j)) (Nat.le_trans
    ((termBitPoly (ys j)).eval_mono hM) (Nat.le_trans (le_eval_maxPolyFin (fun r => termBitPoly (ys r)) j M)
      (PolyBound.le_eval_max_right _ _ M)))

private theorem lrn_mArgs_cases_le {ctx k : Nat} {m : Fin ctx → Nat} {MArgs : Nat}
    {x0 : PV1Term false ctx} {ys : Fin k → PV1Term false ctx}
    (hx0 : termWidth m x0 ≤ MArgs) (hMYs : maxBitBound (fun j => termWidth m (ys j)) ≤ MArgs) :
    maxBitBound (fun i => termWidth m (Fin.cases x0 ys i)) ≤ MArgs :=
  maxBitBound_le fun i => by cases i using Fin.cases with
    | zero => exact hx0
    | succ j => exact Nat.le_trans (le_maxBitBound (fun r => termWidth m (ys r)) j) hMYs

private theorem lrn_mArgs_le_step {lOut : PolyBound} {MArgs : Nat} :
    MArgs ≤ (PolyBound.id.max lOut).eval MArgs := by
  have hIdL : MArgs + 1 ≤ (PolyBound.id.max lOut).eval MArgs := by
    rw [← PolyBound.eval_id MArgs]; exact PolyBound.le_eval_max_left PolyBound.id lOut MArgs
  exact Nat.le_of_succ_le hIdL

private theorem lrn_mStep_cons_le {k : Nat} {ws : Fin (k + 1) → Nat} {Wout MArgs MStep : Nat}
    (lOut : PolyBound) (hMStep : MStep = (PolyBound.id.max lOut).eval MArgs)
    (hx : ws 0 ≤ MArgs) (hWout : Wout ≤ lOut.eval MArgs) (hMYs : maxBitBound (fun i => ws i.succ) ≤ MArgs) :
    maxBitBound (consBounds (ws 0) (consBounds Wout (fun i => ws i.succ))) ≤ MStep := by
  subst hMStep; rw [maxBitBound_consBounds, maxBitBound_consBounds]
  exact Nat.max_le.mpr ⟨Nat.le_trans hx lrn_mArgs_le_step, Nat.max_le.mpr
    ⟨Nat.le_trans hWout (PolyBound.le_eval_max_right PolyBound.id lOut MArgs),
     Nat.le_trans hMYs lrn_mArgs_le_step⟩⟩

private theorem lrn_mStep_consBounds_le {k : Nat} (lOut : PolyBound) {MArgs MStep Wx Wt : Nat}
    {wy : Fin k → Nat} (hMStep : MStep = (PolyBound.id.max lOut).eval MArgs)
    (hx : Wx ≤ MArgs) (hWt : Wt ≤ lOut.eval MArgs) (hMYs : maxBitBound wy ≤ MArgs) :
    maxBitBound (consBounds Wx (consBounds Wt wy)) ≤ MStep := by
  subst hMStep; rw [maxBitBound_consBounds, maxBitBound_consBounds]
  exact Nat.max_le.mpr ⟨Nat.le_trans hx lrn_mArgs_le_step, Nat.max_le.mpr
    ⟨Nat.le_trans hWt (PolyBound.le_eval_max_right PolyBound.id lOut MArgs),
     Nat.le_trans hMYs lrn_mArgs_le_step⟩⟩

private theorem lrn_sumCongr_le {ctx k : Nat} (ys : Fin k → PV1Term false ctx) (M : Nat) :
    sumFinVec (fun j => (termCongrPoly (ys j)).eval M) ≤ (sumPolyFin (fun j => termCongrPoly (ys j))).eval M :=
  sumFinVec_le_sumPolyFin _ _ M (fun _ => Nat.le_refl _)

private theorem lrn_sumBit_le {ctx k : Nat} {m : Fin ctx → Nat} {M : Nat} (hM : maxBitBound m ≤ M)
    (ys : Fin k → PV1Term false ctx) :
    sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j))) ≤
      (sumPolyFin (fun j => termBitPoly (ys j))).eval M :=
  sumFinVec_le_sumPolyFin _ _ M fun j => by
    have hm : (termWidth m (ys j)).max (termWidth m (ys j)) = termWidth m (ys j) := Nat.max_self _
    change (termWidth m (ys j)).max (termWidth m (ys j)) ≤ (termBitPoly (ys j)).eval M
    rw [hm]; exact Nat.le_trans (termWidth_le_poly m (ys j)) ((termBitPoly (ys j)).eval_mono hM)

private theorem lrn_len_append2 (E1 E2 Γ : List QForm) : Γ.length ≤ (E1 ++ (E2 ++ Γ)).length := by
  simp only [List.length_append]; omega
private theorem lrn_qSz_append2 (E1 E2 Γ : List QForm) : qListSize Γ ≤ qListSize (E1 ++ (E2 ++ Γ)) := by
  simp only [qListSize_append]; omega
private theorem lrn_len_append3 (E1 E2 E3 a Γ : List QForm) :
    Γ.length ≤ (E1 ++ (E2 ++ (E3 ++ (a ++ Γ)))).length := by simp only [List.length_append]; omega
private theorem lrn_qSz_append3 (E1 E2 E3 a Γ : List QForm) :
    qListSize Γ ≤ qListSize (E1 ++ (E2 ++ (E3 ++ (a ++ Γ)))) := by simp only [qListSize_append]; omega

private theorem lrn_qSize_bvBitEq_le {W1 W2 : Nat} {u : BitVecQ W1} {v : BitVecQ W2} (b1 b2 : Nat)
    {w1 : Fin W1 → Nat} {w2 : Fin W2 → Nat} (hu : u = circuitBitVec b1 w1) (hv : v = circuitBitVec b2 w2) :
    qListSize (accumList (bvBitEq u v) (Nat.max W1 W2)) ≤ Nat.max W1 W2 * 7 :=
  qListSize_accumList_le _ 7 _ fun r _ => Nat.le_of_eq
    (qSize_bvBitEq (hu ▸ bitVecAtom_circuitBitVec b1 w1) (hv ▸ bitVecAtom_circuitBitVec b2 w2) r)

private theorem lrn_mem_append2_r {α : Type} {A B C : List α} {a : α} (h : a ∈ C) : a ∈ A ++ (B ++ C) :=
  List.mem_append_right _ (List.mem_append_right _ h)

private theorem lrn_mem_append3_cons {α : Type} {A B C D : List α} {x a : α} (h : a ∈ D) :
    a ∈ A ++ (B ++ (C ++ (x :: D))) :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ h)))

private theorem lrn_half_topH {ctx k d' b wZ : Nat} {cTH : QCircuit} {m : Fin ctx → Nat}
    {env : ∀ i : Fin ctx, BitVecQ (m i)} {x : PV1Term false ctx} {ys : Fin k → PV1Term false ctx}
    {EYs EX Γ : List QForm} (hWx : termWidth m x = d' + 1)
    (hHalf2 : (compileTerm cTH m env (halfTerm x)).wires = shiftRightWires 1 (compileTerm cTH m env x).wires wZ)
    (mHZH : qIff (.fvar (b + wZ)) .bot ∈ Γ) :
    qIff (.fvar (b + (compileTermFam cTH (fun i c' =>
        compileTerm c' m env (Fin.cases (halfTerm x) ys i))).wires 0
      ⟨d', by change d' < termWidth m x; omega⟩)) .bot ∈ EYs ++ (EX ++ Γ) := by
  have hd : d' < termWidth m x := by omega
  have hn : ¬(d' + 1 < termWidth m x) := by omega
  have hc := congrFun hHalf2 ⟨d', hd⟩
  have hEqW : (compileTermFam cTH (fun i c' =>
      compileTerm c' m env (Fin.cases (halfTerm x) ys i))).wires 0 ⟨d', hd⟩ = wZ := by
    change (compileTerm cTH m env (halfTerm x)).wires ⟨d', hd⟩ = wZ
    simpa only [shiftRightWires, hn, ↓reduceDIte] using hc
  rw [hEqW]; exact lrn_mem_append2_r mHZH

private theorem lrn_half_shiftXH {ctx k d' b wZ : Nat} {cTH : QCircuit} {m : Fin ctx → Nat}
    {env : ∀ i : Fin ctx, BitVecQ (m i)} {x : PV1Term false ctx} {ys : Fin k → PV1Term false ctx}
    {EYs Γ : List QForm} (hWx : termWidth m x = d' + 1)
    (hHalf2 : (compileTerm cTH m env (halfTerm x)).wires = shiftRightWires 1 (compileTerm cTH m env x).wires wZ)
    (j : Nat) (hj : j < d') :
    let rArgsL := compileTermFam QCircuit.empty (fun i c' => compileTerm c' m env (Fin.cases x ys i))
    let rArgsH := compileTermFam cTH (fun i c' => compileTerm c' m env (Fin.cases (halfTerm x) ys i))
    let rXL := compileTerm QCircuit.empty m env x; let rXH := compileTerm cTH m env x
    let EX := bvEqList (circuitBitVec b rXL.wires) (circuitBitVec b rXH.wires)
    qIff (.fvar (b + rArgsL.wires 0 ⟨j + 1, by change j + 1 < termWidth m x; omega⟩))
      (.fvar (b + rArgsH.wires 0 ⟨j, by change j < termWidth m x; omega⟩)) ∈ EYs ++ (EX ++ Γ) := by
  intro rArgsL rArgsH rXL rXH EX
  have hj0 : j < termWidth m x := by omega
  have hj1 : j + 1 < termWidth m x := by omega
  have hc := congrFun hHalf2 ⟨j, hj0⟩
  have hEqW : rArgsH.wires 0 ⟨j, hj0⟩ = rXH.wires ⟨j + 1, hj1⟩ := by
    change (compileTerm cTH m env (halfTerm x)).wires ⟨j, hj0⟩ = rXH.wires ⟨j + 1, hj1⟩
    simpa only [shiftRightWires, hj1, ↓reduceDIte] using hc
  rw [hEqW]
  have hms : (termWidth m x).max (termWidth m x) = termWidth m x := Nat.max_self _
  have hm := mem_accumList_of_lt (bvBitEq (circuitBitVec b rXL.wires) (circuitBitVec b rXH.wires))
    (show j + 1 < (termWidth m x).max (termWidth m x) by rw [hms]; exact hj1)
  have hBit : bvBitEq (circuitBitVec b rXL.wires) (circuitBitVec b rXH.wires) (j + 1) =
      qIff (.fvar (b + rXL.wires ⟨j + 1, hj1⟩)) (.fvar (b + rXH.wires ⟨j + 1, hj1⟩)) := by
    simp only [bvBitEq, bitAt, circuitBitVec, hj1, ↓reduceDIte]
  rw [hBit] at hm; exact List.mem_append_right _ (List.mem_append_left _ hm)

private theorem lrn_half_zero_prefix_top {W0 d' : Nat} {f : Fin W0 → Nat} {b : Nat}
    {Γ : List QForm} {q : QForm} (hW : W0 = d' + 1) (hd' : d' < W0)
    (hq : q = qIff (.fvar (b + f ⟨d', hd'⟩)) .bot) (hMem : q ∈ Γ) :
    ∀ r (hr : r < W0), d' ≤ r → qIff (.fvar (b + f ⟨r, hr⟩)) .bot ∈ Γ := by
  intro r hr hdr; have hrEq : r = d' := by omega
  have hFin : (⟨r, hr⟩ : Fin W0) = ⟨d', hd'⟩ := Fin.ext hrEq; rw [hFin, ← hq]; exact hMem

private theorem lrn_half_castL_bound {Wbd Wbd0 b : Nat} (hEq : Wbd0 = Wbd)
    {u₁ : Fin Wbd0 → Nat} {u₂ : Fin Wbd → Nat} {v : Fin Wbd → Nat}
    (hu : ∀ j : Fin Wbd, u₁ ⟨j.val, hEq ▸ j.isLt⟩ = u₂ j) (Γ : List QForm) :
    bvEqList (circuitBitVec b (fun j : Fin Wbd => u₁ ⟨j.val, hEq ▸ j.isLt⟩)) (circuitBitVec b v) ++ Γ =
    bvEqList (circuitBitVec b u₂) (circuitBitVec b v) ++ Γ := by
  have hfun : (fun j : Fin Wbd => u₁ ⟨j.val, hEq ▸ j.isLt⟩) = u₂ := funext hu; rw [hfun]

private theorem lrn_d_le_ws0 {W d' : Nat} (hW : W = d' + 1) : d' ≤ W := by omega
private theorem lrn_pos_ws0 {W d' : Nat} (hW : W = d' + 1) : 0 < W := by omega
/-! ## Section 1: Cobham `lrnStepEven`, `lrnStepOdd`, and Choice-Free `PV1EqAxData` -/

/-- Unfold the final iteration (`d = W0`, shift `0`) of `compileLRNLoop` when `W0 = d' + 1`. -/
theorem compileLRNLoop_last_eq {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit)
    (xw : Fin W0 → Nat) (zw : Nat) (hx : ∀ j, xw j < c.size) (hz : zw < c.size)
    (s0 : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
    (s1 : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
    (bd : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
    (hw : Wbd ≤ Wout) (bs : Fin Wout → Nat) (hbs : ∀ j, bs j < c.size)
    (d' : Nat) (hW0 : W0 = d' + 1) (hdPrev : d' ≤ W0) (h0Lt : 0 < W0) :
    compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs W0 (Nat.le_refl W0) =
      compileLRNStep c xw zw hx hz s0 s1 bd
        (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d' hdPrev) 0 h0Lt := by
  have hGen : ∀ (w : Nat) (hwEq : w = d' + 1) (hdw : w ≤ W0),
      compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs w hdw =
        compileLRNStep c xw zw hx hz s0 s1 bd
          (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d' hdPrev) 0 h0Lt := by
    intro w hwEq hdw
    subst hwEq
    dsimp only [compileLRNLoop]
    have hSub : ∀ (u₁ u₂ : Nat) (h₁ : u₁ < W0) (h₂ : u₂ < W0), u₁ = u₂ →
        compileLRNStep c xw zw hx hz s0 s1 bd
          (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d' hdPrev) u₁ h₁ =
          compileLRNStep c xw zw hx hz s0 s1 bd
            (compileLRNLoop c xw zw hx hz s0 s1 bd hw bs hbs d' hdPrev) u₂ h₂
      | _, _, _, _, rfl => rfl
    exact hSub (W0 - (d' + 1)) 0 _ h0Lt (hW0 ▸ Nat.sub_self (d' + 1))
  exact hGen W0 hW0 (Nat.le_refl W0)

/-- Propositional unfolding of `compileTerm c m env (halfTerm x)`. -/
theorem compileHalfTerm_eq {ctx : Nat} (c : QCircuit) (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (x : PV1Term false ctx) :
    (compileTerm c m env (halfTerm x)).circuit =
      (addConstFalse (compileTerm c m env x).circuit).circuit ∧
    (compileTerm c m env (halfTerm x)).wires =
      shiftRightWires 1 (compileTerm c m env x).wires
        (addConstFalse (compileTerm c m env x).circuit).wire := by
  simp only [halfTerm, compileTerm, compileTermFam, compileFunc, compileFuncCore, Fin.cases_zero]
  exact ⟨rfl, rfl⟩

/-- Polynomial `polyCost` envelope for `g0StarB_lrnPrev_eq_halfTerm`. -/
def lrnPrevHalfPoly {ctx k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx)
    (ys : Fin k → PV1Term false ctx) : PolyBound :=
  let mArgs := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let pArgs := (termCongrPoly x).add (sumPolyFin (fun j => termCongrPoly (ys j)))
  let wArgs := ((termBitPoly x).add (sumPolyFin (fun j => termBitPoly (ys j)))).add
    ((lenPoly (.lrn base step0 step1 bound)).comp mArgs)
  let pLrn := (funcCongrPoly (.lrn base step0 step1 bound)).comp mArgs
  ((pArgs.add pLrn).add ((PolyBound.const 32).mul wArgs)).add (PolyBound.const 200000)

/-- Pure `PolyBound` lower bounds on `lrnPrevHalfPoly` (zero circuits in scope). -/
theorem lrnPrevHalfPoly_eval_ge {ctx k : Nat} {m : Fin ctx → Nat}
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx)
    (ys : Fin k → PV1Term false ctx) {M : Nat} (hM : maxBitBound m ≤ M) :
    let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
    let MArgs := mArgsP.eval M
    let lOut := (lenPoly base).max (lenPoly bound)
    let lIn := PolyBound.id.max lOut
    let MStep := lIn.eval MArgs
    let lStep := ((lenPoly step0).max (lenPoly step1)).comp lIn
    let wSum := ((PolyBound.id.add lOut).add lStep).add (PolyBound.const 4)
    let sqCoeff := (PolyBound.const 700).mul (PolyBound.const 10000)
    let sqCost := ((wSum.mul wSum).mul sqCoeff).mul (PolyBound.const 10)
    PolyBound.id.eval MArgs + lOut.eval MArgs + lStep.eval MArgs + 5 ≤ wSum.eval MArgs ∧
      sqCost.eval MArgs = ((wSum.eval MArgs * wSum.eval MArgs) * ((700 + 1) * (10000 + 1))) * (10 + 1) ∧
      ((funcCongrPoly base).eval MArgs + sqCost.eval MArgs + 300001) +
          PolyBound.id.eval MArgs * ((funcCongrPoly step0).eval MStep +
            (funcCongrPoly step1).eval MStep + (funcCongrPoly bound).eval MArgs +
            sqCost.eval MArgs) ≤
        ((funcCongrPoly (.lrn base step0 step1 bound)).comp mArgsP).eval M ∧
      ((termCongrPoly x).eval M + sumFinVec (fun j => (termCongrPoly (ys j)).eval M) +
          ((funcCongrPoly (.lrn base step0 step1 bound)).comp mArgsP).eval M) +
          32 * (termWidth m x +
            sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j))) +
            lOut.eval MArgs) + 200000 ≤
        (lrnPrevHalfPoly base step0 step1 bound x ys).eval M := by
  dsimp only
  let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let MArgs := mArgsP.eval M
  let lOut := (lenPoly base).max (lenPoly bound); let lIn := PolyBound.id.max lOut
  let MStep := lIn.eval MArgs; let lStep := ((lenPoly step0).max (lenPoly step1)).comp lIn
  let wSum := ((PolyBound.id.add lOut).add lStep).add (PolyBound.const 4)
  let sqCost := ((wSum.mul wSum).mul ((PolyBound.const 700).mul (PolyBound.const 10000))).mul (PolyBound.const 10)
  have hwSumParts := Nat.le_trans
    (Nat.add_le_add_right (peval_add3 (a := PolyBound.id) (b := lOut) (c := lStep) (M := MArgs)) _)
    (by have h := PolyBound.le_eval_add ((PolyBound.id.add lOut).add lStep) (PolyBound.const 4) MArgs
        simp only [PolyBound.eval_const] at h; exact h)
  have hSqEq : sqCost.eval MArgs = ((wSum.eval MArgs * wSum.eval MArgs) * ((700 + 1) * (10000 + 1))) * (10 + 1) := by
    simp only [sqCost, PolyBound.eval_mul, PolyBound.eval_const]
  let pS0 := (funcCongrPoly step0).comp lIn; let pS1 := (funcCongrPoly step1).comp lIn
  let perStep := ((pS0.add pS1).add (funcCongrPoly bound)).add sqCost
  let initCost := ((funcCongrPoly base).add sqCost).add (PolyBound.const 300000)
  have hInitPoly : (funcCongrPoly base).eval MArgs + sqCost.eval MArgs + 300001 ≤ initCost.eval MArgs := by
    have h1 := PolyBound.le_eval_add (funcCongrPoly base) sqCost MArgs
    have h2 := PolyBound.le_eval_add ((funcCongrPoly base).add sqCost) (PolyBound.const 300000) MArgs
    dsimp only [initCost]; simp only [PolyBound.eval_const] at h2; omega
  have hPerPoly : (funcCongrPoly step0).eval MStep + (funcCongrPoly step1).eval MStep +
      (funcCongrPoly bound).eval MArgs + sqCost.eval MArgs ≤ perStep.eval MArgs := by
    have h1 : (funcCongrPoly step0).eval MStep ≤ pS0.eval MArgs := PolyBound.le_eval_comp _ _ _
    have h2 : (funcCongrPoly step1).eval MStep ≤ pS1.eval MArgs := PolyBound.le_eval_comp _ _ _
    have h3 := peval_add3 (a := pS0) (b := pS1) (c := funcCongrPoly bound) (M := MArgs)
    have h4 := PolyBound.le_eval_add ((pS0.add pS1).add (funcCongrPoly bound)) sqCost MArgs
    dsimp only [perStep] at h4 ⊢; omega
  have hLrnEval : ((funcCongrPoly base).eval MArgs + sqCost.eval MArgs + 300001) +
      PolyBound.id.eval MArgs * ((funcCongrPoly step0).eval MStep +
        (funcCongrPoly step1).eval MStep + (funcCongrPoly bound).eval MArgs +
        sqCost.eval MArgs) ≤ ((funcCongrPoly (.lrn base step0 step1 bound)).comp mArgsP).eval M := by
    have h1 : initCost.eval MArgs + PolyBound.id.eval MArgs * perStep.eval MArgs ≤
        (funcCongrPoly (.lrn base step0 step1 bound)).eval MArgs := by
      simp only [funcCongrPoly]; rw [← PolyBound.eval_mul]
      exact PolyBound.le_eval_add initCost (PolyBound.id.mul perStep) MArgs
    exact Nat.le_trans (Nat.add_le_add hInitPoly (Nat.mul_le_mul_left _ hPerPoly))
      (Nat.le_trans h1 (PolyBound.le_eval_comp _ _ M))
  have hPYs := lrn_sumCongr_le ys M; have hWYs := lrn_sumBit_le hM ys
  have hWx := Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
  have hOutComp := PolyBound.le_eval_comp (lenPoly (.lrn base step0 step1 bound)) mArgsP M
  let pLrn := (funcCongrPoly (.lrn base step0 step1 bound)).comp mArgsP
  let pArgs := (termCongrPoly x).add (sumPolyFin (fun j => termCongrPoly (ys j)))
  let wArgs := ((termBitPoly x).add (sumPolyFin (fun j => termBitPoly (ys j)))).add
    ((lenPoly (.lrn base step0 step1 bound)).comp mArgsP)
  have hpA := PolyBound.le_eval_add (termCongrPoly x) (sumPolyFin (fun j => termCongrPoly (ys j))) M
  have hwA := peval_add3 (a := termBitPoly x) (b := sumPolyFin (fun j => termBitPoly (ys j)))
    (c := (lenPoly (.lrn base step0 step1 bound)).comp mArgsP) (M := M)
  have ha1 := PolyBound.le_eval_add pArgs pLrn M
  have ha2 := PolyBound.le_eval_add (pArgs.add pLrn) ((PolyBound.const 32).mul wArgs) M
  have h32 := Nat.mul_le_mul (Nat.le_succ 32) (Nat.le_trans (Nat.add_le_add (Nat.add_le_add hWx hWYs) hOutComp) hwA)
  have hFin : ((termCongrPoly x).eval M + sumFinVec (fun j => (termCongrPoly (ys j)).eval M) + pLrn.eval M) +
      32 * (termWidth m x + sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j))) +
        lOut.eval MArgs) + 200000 ≤ (lrnPrevHalfPoly base step0 step1 bound x ys).eval M :=
    Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.add_le_add
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_left hPYs _) hpA) _) ha1)
      (Nat.le_trans h32 (peval_mul_const 32 wArgs M))) ha2) (Nat.le_succ 200000))
      (peval_add_const _ 200000 M)
  exact ⟨hwSumParts, hSqEq, hLrnEval, hFin⟩

/-- Pure `Nat` budget bound for `g0StarB_lrnPrev_eq_halfTerm` (zero circuits in scope). -/
theorem lrnPrevHalf_arith (Px PYs Wx WYs PBase W0 WoutL WoutH WbaL WbaH
    Ws0L Ws1L WbdL Ws0H Ws1H WbdH P0 P1 Pbd d' Wsum IdVal SqCost C701 C10001 C11
    PLrn Out PInit S KOut LOut : Nat)
    (hPI : PInit = ((PBase + (Nat.max WoutL WoutH * 5800 + 5800) +
        8 * Nat.max WbaL WbaH + 8 * Nat.max WoutL WoutH + 32) +
      ((1 + 1) * ((W0 + WoutH + 1) * 20000) + 20000) +
      Nat.max WoutL WoutH * 4320 + 16 * Nat.max WoutL WoutH + 16 * Nat.max WoutH WoutH + 4500))
    (hSEq : S = W0 + WoutL + Ws0L + Ws1L + WbdL + W0 + WoutH + Ws0H + Ws1H + WbdH + 2)
    (_hKO : KOut = Nat.max WoutL WoutH)
    (hdId : d' ≤ IdVal)
    (h0 : W0 ≤ Wsum) (hOutL : WoutL ≤ Wsum) (hOutH : WoutH ≤ Wsum)
    (hS0L : Ws0L ≤ Wsum) (hS0H : Ws0H ≤ Wsum) (hS1L : Ws1L ≤ Wsum) (hS1H : Ws1H ≤ Wsum)
    (hBdL : WbdL ≤ WoutL) (hBdH : WbdH ≤ WoutH)
    (hBaL : WbaL ≤ WoutL) (hBaH : WbaH ≤ WoutH)
    (hWpos : 4 ≤ Wsum)
    (h701 : 700 ≤ C701) (h10001 : 10000 ≤ C10001) (h11 : 10 ≤ C11)
    (hSq : ((Wsum * Wsum) * (C701 * C10001)) * C11 ≤ SqCost)
    (hPLrn : (PBase + SqCost + 300001) + IdVal * (P0 + P1 + Pbd + SqCost) ≤ PLrn)
    (hW0x : W0 ≤ Wx) (hKOLOut : KOut ≤ LOut)
    (hOut : (Px + PYs + PLrn) + 32 * (Wx + WYs + LOut) + 200000 ≤ Out) :
    Px + ((PYs + 8 * WYs) +
      ((32 + KOut + KOut * 7) + (PInit + d' * (P0 + P1 + Pbd + S * S * 410000))) +
      WYs + 7 * WYs) + 8 * Nat.max W0 W0 ≤ Out := by
  have hMain := lrn_congr_poly_arith W0 WoutL Ws0L Ws1L WbdL W0 WoutH Ws0H Ws1H WbdH d'
    PBase P0 P1 Pbd Wsum IdVal SqCost C701 C10001 C11
    hdId h0 h0 hOutL hOutH hS0L hS0H hS1L hS1H hBdL hBdH hWpos h701 h10001 h11 hSq
  let MO := Nat.max WoutL WoutH; let U := W0 + WoutL + W0 + WoutH + 4
  have hmOut : MO ≤ U := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hmBa : Nat.max WbaL WbaH ≤ U := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hmSelfH : Nat.max WoutH WoutH = WoutH := Nat.max_self WoutH
  have hmSelf0 : Nat.max W0 W0 = W0 := Nat.max_self W0
  let POff := (MO * 5800 + 5800) + 8 * Nat.max WbaL WbaH + 8 * MO + 32 +
    ((1 + 1) * ((W0 + WoutH + 1) * 20000) + 20000) +
    MO * 4320 + 16 * MO + 16 * WoutH + 4500
  have hPInitLe : PInit ≤ PBase + U * U * 180000 + 180000 := by
    have hU4 : 4 * U ≤ U * U := Nat.mul_le_mul_right U (by dsimp only [U]; omega)
    have hSub : POff ≤ (4 * U) * 15000 + 180000 := by
      dsimp only [POff, MO, U] at hmOut hmBa ⊢; clear hMain hSq hPLrn hOut hPI hSEq _hKO; omega
    have hMul : (4 * U) * 15000 ≤ (U * U) * 180000 := Nat.mul_le_mul hU4 (by omega)
    have hInit : PInit = PBase + POff := by
      rw [hPI, hmSelfH]; dsimp only [POff, MO]; simp only [← Nat.add_assoc]
    have hLin : ∀ (M1 UU : Nat), M1 ≤ (4 * U) * 15000 + 180000 → (4 * U) * 15000 ≤ UU →
        PBase + M1 ≤ PBase + UU + 180000 := by
      intro M1 UU _ _; clear hInit hSub hMul hU4 hMain hSq hPLrn hOut hPI hSEq _hKO; omega
    rw [hInit]; exact hLin POff ((U * U) * 180000) hSub hMul
  have hLoopLe : PInit + d' * (P0 + P1 + Pbd + S * S * 410000) ≤ PLrn := by
    rw [hSEq]; exact Nat.le_trans (Nat.add_le_add_right hPInitLe _) (Nat.le_trans hMain hPLrn)
  rw [hmSelf0]
  have hFin : ∀ L : Nat, L ≤ PLrn → W0 ≤ Wx → KOut ≤ LOut →
      (Px + PYs + PLrn) + 32 * (Wx + WYs + LOut) + 200000 ≤ Out →
      Px + ((PYs + 8 * WYs) + ((32 + KOut + KOut * 7) + L) + WYs + 7 * WYs) + 8 * W0 ≤ Out := by
    intro L _ _ _ _; clear hLoopLe hPInitLe hMain hSq hPLrn hmOut hmBa hPI hSEq _hKO; omega
  exact hFin _ hLoopLe hW0x hKOLOut hOut

private theorem lrn_le_wsH0 {W d' : Nat} (hW : W = d' + 1) : 1 ≤ W := by omega

private theorem lrn_one_le_sub_wsH0 {W d' : Nat} (hW : W = d' + 1) : 1 ≤ W - d' := by omega

/-- Shifted prefix congruence proving that `d'` iterations of `compileLRNLoop` inside `tL` agree
bitwise in `G_0^*` with
`compileTerm cTH m env (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys))`. -/
def g0StarB_lrnPrev_eq_halfTerm {ctx k d' : Nat} {cTH cTot : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (hWx : termWidth m x = d' + 1) (hdPrevL : d' ≤ termWidth m (Fin.cases x ys 0))
    (eL : (compileTerm QCircuit.empty m env
      (.app (.lrn base step0 step1 bound) (Fin.cases x ys))).circuit.Extends cTot)
    (eTH : (compileTerm cTH m env
      (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys))).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) :
    let stepArgsL := fun (i : Fin (k + 1)) (c' : QCircuit) => compileTerm c' m env (Fin.cases x ys i)
    let rArgsL := compileTermFam QCircuit.empty stepArgsL
    let wsL : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases x ys i)
    let WbaL := funcOutWidth base (fun i => wsL i.succ)
    let WbdL := funcOutWidth bound wsL
    let WoutL := Nat.max WbaL WbdL
    let rBaseL := compileFuncCore base rArgsL.circuit (fun i => rArgsL.wires i.succ)
      (fun i => rArgsL.lt i.succ)
    let h1L := rArgsL.circuit.size_le_of_extends (rArgsL.circuit.extends_of_logicExtends rBaseL.ext)
    let rZL := addConstFalse rBaseL.circuit
    let h2L := rBaseL.circuit.size_le_of_extends (rBaseL.circuit.extends_of_logicExtends rZL.ext)
    let eZL := rArgsL.circuit.logicExtends_trans rBaseL.ext rZL.ext
    let basePadL := padWireVec WoutL rBaseL.wires rZL.wire
    let hBasePadL := padWireVec_lt WoutL (fun j => Nat.lt_of_lt_of_le (rBaseL.lt j) h2L) rZL.lt
    let hxZL : ∀ j, rArgsL.wires 0 j < rZL.circuit.size :=
      fun j => Nat.lt_of_lt_of_le (rArgsL.lt 0 j) (Nat.le_trans h1L h2L)
    let step0FnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat) (prevW : Fin WoutL → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
        (hp : ∀ j, prevW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      compileFuncCore step0 c' (consWires curW (consWires prevW (fun i => rArgsL.wires i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz)))
    let step1FnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat) (prevW : Fin WoutL → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
        (hp : ∀ j, prevW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      compileFuncCore step1 c' (consWires curW (consWires prevW (fun i => rArgsL.wires i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz)))
    let boundFnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      let rB := compileFuncCore bound c' (consWires curW (fun i => rArgsL.wires i.succ))
        (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz))
      (⟨rB.circuit, fun j => rB.wires ⟨j.val, by
          have hEq : consBounds (wsL 0) (fun i => wsL i.succ) = wsL := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hEq]; exact j.isLt⟩,
        rB.ext, fun j => rB.lt _⟩ : CWireVec c' WbdL)
    let rPrevL := compileLRNLoop rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
      step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL d' hdPrevL
    GStarBounded 0
      (bvEqList (circuitBitVec b rPrevL.wires)
        (circuitBitVec b (compileTerm cTH m env
          (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys))).wires) ++ Γ)
      Δ BCont →
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((lrnPrevHalfPoly base step0 step1 bound x ys).eval M) Γ Δ) := by
  intro stepArgsL rArgsL wsL WbaL WbdL WoutL rBaseL h1L rZL h2L eZL basePadL hBasePadL hxZL
    step0FnL step1FnL boundFnL rPrevL dCont
  have hWsEqL : consBounds (wsL 0) (fun i => wsL i.succ) = wsL := fin_cases_consBounds wsL
  let stepArgsH := fun (i : Fin (k + 1)) (c' : QCircuit) =>
    compileTerm c' m env (Fin.cases (halfTerm x) ys i)
  let rArgsH := compileTermFam cTH stepArgsH
  let wsH : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases (halfTerm x) ys i)
  have hWsEqH : consBounds (wsH 0) (fun i => wsH i.succ) = wsH := fin_cases_consBounds wsH
  let WbaH := funcOutWidth base (fun i => wsH i.succ)
  let WbdH := funcOutWidth bound wsH
  have WbdEqH : funcOutWidth bound (consBounds (wsH 0) (fun i => wsH i.succ)) = WbdH :=
    congrArg (funcOutWidth bound) hWsEqH
  let WoutH := Nat.max WbaH WbdH
  let rBaseH := compileFuncCore base rArgsH.circuit (fun i => rArgsH.wires i.succ)
    (fun i => rArgsH.lt i.succ)
  let h1H := rArgsH.circuit.size_le_of_extends (rArgsH.circuit.extends_of_logicExtends rBaseH.ext)
  let rZH := addConstFalse rBaseH.circuit
  let h2H := rBaseH.circuit.size_le_of_extends (rBaseH.circuit.extends_of_logicExtends rZH.ext)
  let eZH := rArgsH.circuit.logicExtends_trans rBaseH.ext rZH.ext
  let basePadH := padWireVec WoutH rBaseH.wires rZH.wire
  let hBasePadH := padWireVec_lt WoutH (fun j => Nat.lt_of_lt_of_le (rBaseH.lt j) h2H) rZH.lt
  let hxZH : ∀ j, rArgsH.wires 0 j < rZH.circuit.size :=
    fun j => Nat.lt_of_lt_of_le (rArgsH.lt 0 j) (Nat.le_trans h1H h2H)
  let mkStepH := fun (f : PV1Func false (k + 2)) (c' : QCircuit) (curW : Fin (wsH 0) → Nat)
      (prevW : Fin WoutH → Nat) (he : rZH.circuit.LogicExtends c')
      (hc : ∀ j, curW j < c'.size) (hp : ∀ j, prevW j < c'.size) =>
    let hSz := rArgsH.circuit.size_le_of_extends
      (rArgsH.circuit.extends_of_logicExtends (rArgsH.circuit.logicExtends_trans eZH he))
    compileFuncCore f c' (consWires curW (consWires prevW (fun i => rArgsH.wires i.succ)))
      (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsH.lt i.succ j) hSz)))
  let step0FnH := mkStepH step0
  let step1FnH := mkStepH step1
  let boundFnH := fun (c' : QCircuit) (curW : Fin (wsH 0) → Nat)
      (he : rZH.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
    let hSz := rArgsH.circuit.size_le_of_extends
      (rArgsH.circuit.extends_of_logicExtends (rArgsH.circuit.logicExtends_trans eZH he))
    let rB := compileFuncCore bound c' (consWires curW (fun i => rArgsH.wires i.succ))
      (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (rArgsH.lt i.succ j) hSz))
    (⟨rB.circuit, fun j => rB.wires ⟨j.val, lrn_boundFn_idx_lt WbdEqH j⟩,
      rB.ext, fun _ => rB.lt _⟩ : CWireVec c' WbdH)
  let rEndL := compileLRNLoop rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
    step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL (wsL 0) (Nat.le_refl _)
  let rEndH := compileLRNLoop rZH.circuit (rArgsH.wires 0) rZH.wire hxZH rZH.lt
    step0FnH step1FnH boundFnH (Nat.le_max_right WbaH WbdH) basePadH hBasePadH (wsH 0) (Nat.le_refl _)
  have eEndL := eL; have eEndH := eTH
  have ePrevL := rPrevL.circuit.extends_trans
    (compileLRNLoop_extends_le _ _ _ _ _ _ _ _ _ _ _ d' hdPrevL (wsL 0) (Nat.le_refl _) hdPrevL) eEndL
  have h1b := lrn_le_wsH0 hWx
  have hdb : 1 + d' ≤ wsH 0 := Nat.le_of_eq (Nat.add_comm 1 d' |>.trans hWx.symm)
  have hLoop1Ext := (compileLRNLoop rZH.circuit (rArgsH.wires 0) rZH.wire hxZH rZH.lt
      step0FnH step1FnH boundFnH (Nat.le_max_right WbaH WbdH) basePadH hBasePadH 1 h1b).circuit.extends_trans
      (compileLRNLoop_extends_le _ _ _ _ _ _ _ _ _ _ _ 1 h1b (wsH 0) (Nat.le_refl _) h1b) eEndH
  have hLoopEqH : compileLRNLoop rZH.circuit (rArgsH.wires 0) rZH.wire hxZH rZH.lt
      step0FnH step1FnH boundFnH (Nat.le_max_right WbaH WbdH) basePadH hBasePadH (1 + d') hdb = rEndH :=
    compileLRNLoop_eq_of_d_eq _ _ _ _ _ _ _ _ _ _ _ hdb (Nat.le_refl _) ((Nat.add_comm 1 d').trans hWx.symm)
  have eZTotL := rZL.circuit.extends_trans (rZL.circuit.extends_of_logicExtends rEndL.ext) eEndL
  have eZTotH := rZH.circuit.extends_trans (rZH.circuit.extends_of_logicExtends rEndH.ext) eEndH
  have eBaseL := rBaseL.circuit.extends_trans (rBaseL.circuit.extends_of_logicExtends rZL.ext) eZTotL
  have eBaseH := rBaseH.circuit.extends_trans (rBaseH.circuit.extends_of_logicExtends rZH.ext) eZTotH
  have eArgsL := rArgsL.circuit.extends_trans (rArgsL.circuit.extends_of_logicExtends rBaseL.ext) eBaseL
  have eArgsH := rArgsH.circuit.extends_trans (rArgsH.circuit.extends_of_logicExtends rBaseH.ext) eBaseH
  let stepYs := fun (j : Fin k) (c' : QCircuit) => compileTerm c' m env (ys j)
  let rXL := compileTerm QCircuit.empty m env x; let rYsL := compileTermFam rXL.circuit stepYs
  have eXL := rXL.circuit.extends_trans rYsL.ext eArgsL
  let rXH := compileTerm cTH m env x; let rHZH := addConstFalse rXH.circuit
  have hHalf := compileHalfTerm_eq cTH m env x; let rYsH := compileTermFam (stepArgsH 0 cTH).circuit stepYs
  have eHalfH : (compileTerm cTH m env (halfTerm x)).circuit.Extends cTot :=
    (compileTerm cTH m env (halfTerm x)).circuit.extends_trans rYsH.ext eArgsH
  have eHZH : rHZH.circuit.Extends cTot := hHalf.1 ▸ eHalfH
  have eXH := rXH.circuit.extends_trans (rXH.circuit.extends_of_logicExtends rHZH.ext) eHZH
  have mHZH := mem_addConstFalse eHZH hDef
  let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j))); let MArgs := mArgsP.eval M
  have hMx := lrn_mArgs_x_le hM x ys; have hMYs := lrn_mArgs_ys_le hM x ys
  have hML := lrn_mArgs_cases_le hMx hMYs; have hMH := lrn_mArgs_cases_le hMx hMYs
  let lOut := (lenPoly base).max (lenPoly bound); let lIn := PolyBound.id.max lOut; let MStep := lIn.eval MArgs
  have hWbaLLe : WbaL ≤ lOut.eval MArgs := peval_fout_maxL base bound hMYs
  have hWbdLLe : WbdL ≤ lOut.eval MArgs := peval_fout_maxR base bound hML
  have hWbdHLe : WbdH ≤ lOut.eval MArgs := peval_fout_maxR base bound hMH
  have hWoutLLe : WoutL ≤ lOut.eval MArgs := Nat.max_le.mpr ⟨hWbaLLe, hWbdLLe⟩
  have hWoutHLe : WoutH ≤ lOut.eval MArgs := Nat.max_le.mpr ⟨hWbaLLe, hWbdHLe⟩
  let bsL := consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ))
  let bsH := consBounds (wsH 0) (consBounds WoutH (fun i => wsH i.succ))
  have hMStepL : maxBitBound bsL ≤ MStep := lrn_mStep_cons_le lOut rfl hMx hWoutLLe hMYs
  have hMStepH : maxBitBound bsH ≤ MStep := lrn_mStep_cons_le lOut rfl hMx hWoutHLe hMYs
  let EX := bvEqList (circuitBitVec b rXL.wires) (circuitBitVec b rXH.wires)
  let EYs := famEqList b b rYsL.wires rYsH.wires; let Γ1 := EX ++ Γ; let Γ2 := EYs ++ Γ1
  have hD2 : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ2 := fun φ hφ => lrn_mem_append2_r (hDef φ hφ)
  have hTopH := lrn_half_topH hWx hHalf.2 mHZH (ys := ys) (EX := EX) (EYs := EYs)
  have hShiftXH := lrn_half_shiftXH hWx hHalf.2 (b := b) (ys := ys) (EYs := EYs) (Γ := Γ)
  let KYs := sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j))); let KOut := Nat.max WoutL WoutH
  let dLeaf := dCont.weakenSubLPolyBase (Γ₂ := Γ2) (K := KOut) (Q := KOut * 7)
    (fun _ h => lrn_mem_append2_r h) (lrn_len_append2 EYs EX Γ) (lrn_qSz_append2 EYs EX Γ)
    (Nat.le_of_eq (accumList_length _ _)) (lrn_qSize_bvBitEq_le b b rfl rfl)
  let congrStep (f : PV1Func false (k + 2)) {c1a c1b c2a c2b : QCircuit}
      {cur₁ : Fin (wsL 0) → Nat} {cur₂ : Fin (wsH 0) → Nat}
      {prev₁ : Fin WoutL → Nat} {prev₂ : Fin WoutH → Nat}
      {h1a : ∀ i j, consWires cur₁ (consWires prev₁ (fun i => rArgsL.wires i.succ)) i j < c1a.size}
      {h2a : ∀ i j, consWires cur₂ (consWires prev₂ (fun i => rArgsH.wires i.succ)) i j < c2a.size}
      (exa : (compileFuncCore f c1a
        (consWires cur₁ (consWires prev₁ (fun i => rArgsL.wires i.succ))) h1a).circuit = c1b)
      (exb : (compileFuncCore f c2a
        (consWires cur₂ (consWires prev₂ (fun i => rArgsH.wires i.succ))) h2a).circuit = c2b)
      (e1 : c1b.Extends cTot) (e2 : c2b.Extends cTot) {Γ' : List QForm} (B' : Nat)
      (hSub : ∀ φ ∈ Γ2, φ ∈ Γ')
      (hcEq : ∀ r < Nat.max (wsL 0) (wsH 0), bvBitEq (circuitBitVec b cur₁) (circuitBitVec b cur₂) r ∈ Γ')
      (hpEq : ∀ r < Nat.max WoutL WoutH, bvBitEq (circuitBitVec b prev₁) (circuitBitVec b prev₂) r ∈ Γ')
      (dB' : GStarBounded 0
        (bvEqList (circuitBitVec b (compileFuncCore f c1a _ h1a).wires)
          (circuitBitVec b (compileFuncCore f c2a _ h2a).wires) ++ Γ') Δ B') :=
    g0StarB_compileFunc_bvEq_congr f (consWires cur₁ (consWires prev₁ (fun i => rArgsL.wires i.succ)))
      (consWires cur₂ (consWires prev₂ (fun i => rArgsH.wires i.succ))) _ _ MStep hMStepL hMStepH
      (exa ▸ e1) (exb ▸ e2) B' (fun φ hφ => hSub φ (hD2 φ hφ)) (fun φ hφ => hSub φ (hD2 φ hφ))
      (bvBitEq_consWires hcEq (bvBitEq_consWires hpEq
        (fun j r hr => hSub _ (List.mem_append_left _ (mem_famEqList b b rYsL.wires rYsH.wires j hr))))) dB'
  let hSubD2 {Γ' : List QForm} (h : ∀ φ ∈ Γ2, φ ∈ Γ') : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ' :=
    fun φ hφ => h φ (hD2 φ hφ)
  let hSubYs {Γ' : List QForm} (h : ∀ φ ∈ Γ2, φ ∈ Γ') (j : Fin k) {r}
      (hr : r < Nat.max (termWidth m (ys j)) (termWidth m (ys j))) :
      bvBitEq (circuitBitVec b (rYsL.wires j)) (circuitBitVec b (rYsH.wires j)) r ∈ Γ' :=
    h _ (List.mem_append_left _ (mem_famEqList b b rYsL.wires rYsH.wires j hr))
  let dShift := (g0StarB_compileLRNLoop_half_shift d' hWx hWx (hx₁ := hxZL) (hx₂ := hxZH) (hz₁ := rZL.lt)
    (hz₂ := rZH.lt) (Nat.le_max_right WbaL WbdL) (Nat.le_max_right WbaH WbdH) h1b
    (((funcCongrPoly base).eval MArgs + (Nat.max WoutL WoutH * 5800 + 5800) +
        8 * Nat.max WbaL WbaH + 8 * Nat.max WoutL WoutH + 32) +
      ((1 + 1) * ((wsH 0 + WoutH + 1) * 20000) + 20000) +
      Nat.max WoutL WoutH * 4320 + 16 * Nat.max WoutL WoutH + 16 * Nat.max WoutH WoutH + 4500)
    ((funcCongrPoly step0).eval MStep) ((funcCongrPoly step1).eval MStep) ((funcCongrPoly bound).eval MArgs)
    (Γ := Γ2) (Δ := Δ) hD2 hD2
    (lrn_mem_append2_r (mem_addConstFalse eZTotL hDef)) (lrn_mem_append2_r (mem_addConstFalse eZTotH hDef))
    hTopH hShiftXH
    (fun B' dB' => g0StarB_chain_bvEq (bitVecAtom_circuitBitVec b basePadL) (bitVecAtom_circuitBitVec b basePadH)
      (bitVecAtom_circuitBitVec b (compileLRNLoop rZH.circuit (rArgsH.wires 0) rZH.wire hxZH rZH.lt
        step0FnH step1FnH boundFnH (Nat.le_max_right WbaH WbdH) basePadH hBasePadH 1 h1b).wires)
      (fun {_} B1 hSub1 dB1 => g0StarB_pipe_bvEq (bitVecAtom_circuitBitVec b rBaseL.wires)
        (bitVecAtom_circuitBitVec b rBaseH.wires) (bitVecAtom_circuitBitVec b basePadL)
        (bitVecAtom_circuitBitVec b basePadH)
        (fun B1' dB1' => g0StarB_compileFunc_bvEq_congr base (fun i => rArgsL.wires i.succ)
          (fun i => rArgsH.wires i.succ) (fun i => rArgsL.lt i.succ) (fun i => rArgsH.lt i.succ)
          MArgs hMYs hMYs eBaseL eBaseH B1' (hSubD2 hSub1) (hSubD2 hSub1) (hSubYs hSub1) dB1')
        (fun B1'' dB1'' => g0StarB_padWireVec_congr (Nat.le_max_left WbaL WbdL) (Nat.le_max_left WbaH WbdH)
          rBaseL.wires rBaseH.wires rZL.wire rZH.wire b b B1''
          (List.mem_append_right _ (hSub1 _ (lrn_mem_append2_r (mem_addConstFalse eZTotL hDef))))
          (List.mem_append_right _ (hSub1 _ (lrn_mem_append2_r (mem_addConstFalse eZTotH hDef))))
          (fun r hr => List.mem_append_left _ (mem_accumList_of_lt _ hr)) dB1'') dB1)
      (fun {_} B2 hSub2 dB2 => g0StarB_compileLRNLoop_zero_prefix d' 1 h1b (lrn_one_le_sub_wsH0 hWx)
        hLoop1Ext B2 (hSubD2 hSub2)
        (hSub2 _ (lrn_mem_append2_r (mem_addConstFalse eZTotH hDef)))
        (fun r hr hd'r => lrn_half_zero_prefix_top hWx (hWx ▸ Nat.lt_succ_self d') rfl (hSub2 _ hTopH) r hr hd'r) dB2)
      dB')
    (fun {_ _ _ _ _ _ _ _ _ _ _ _} ex0a ex0b {_} B' hSub hcEq hpEq dB' =>
      congrStep step0 rfl rfl ex0a ex0b B' hSub hcEq hpEq dB')
    (fun {_ _ _ _ _ _ _ _ _ _ _ _} ex1a ex1b {_} B' hSub hcEq hpEq dB' =>
      congrStep step1 rfl rfl ex1a ex1b B' hSub hcEq hpEq dB')
    (fun {_ _ cur₁ cur₂ _ _ _ _} exba exbb {_} B' hSub hcEq dB' =>
      g0StarB_compileFunc_bvEq_congr bound (consWires cur₁ (fun i => rArgsL.wires i.succ))
        (consWires cur₂ (fun i => rArgsH.wires i.succ)) _ _ MArgs (hWsEqL.symm ▸ hML) (hWsEqH.symm ▸ hMH)
        exba exbb B' (hSubD2 hSub) (hSubD2 hSub) (bvBitEq_consWires hcEq (hSubYs hSub))
        (dB'.castL ((congrArg (fun l => l ++ _)
          (bvEqList_castWidth_eq (congrArg (funcOutWidth bound) hWsEqL).symm WbdEqH.symm b b _ _)))))
    d' (Nat.le_refl d') hdPrevL hdb ePrevL (hLoopEqH.symm ▸ eEndH) _
    (dLeaf.castL (congrArg (fun x => bvEqList (circuitBitVec b rPrevL.wires) (circuitBitVec b x.wires) ++ Γ2)
      hLoopEqH.symm))).mono
    ((Nat.add_assoc BCont _ _).le.trans (Nat.add_le_add_left (polyCost_add_self Γ2 Δ) BCont))
  let dStep2 := g0StarB_seq_ctx (K₁ := KYs) (Q₁ := 7 * KYs)
    (Nat.le_of_eq (famEqList_length b b rYsL.wires rYsH.wires))
    (qListSize_famEqList_le b b rYsL.wires rYsH.wires)
    (fun B dB => g0StarB_compileTermFam_congr stepYs stepYs eArgsL eArgsH
      (fun j => (termCongrPoly (ys j)).eval M) B
      (fun j c₁' c₂' ex₁ ex₂ {Γ''} B'' hSub dB'' =>
        g0StarB_compileTerm_sameEnv_congr (ys j) env hA M hM ex₁ ex₂ B''
          (fun φ hφ => hSub φ (List.mem_append_right _ (hDef φ hφ)))
          (fun φ hφ => hSub φ (List.mem_append_right _ (hDef φ hφ))) dB'')
      dB)
    dShift
  let dStep1 := g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec b rXL.wires) (bitVecAtom_circuitBitVec b rXH.wires)
    (fun B dB => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXL eXH B hDef hDef dB)
    dStep2
  have ⟨_, hSqEq, hPLrn, hOut⟩ := lrnPrevHalfPoly_eval_ge base step0 step1 bound x ys hM
  let lStep := ((lenPoly step0).max (lenPoly step1)).comp (PolyBound.id.max lOut)
  let wSumP := ((PolyBound.id.add lOut).add lStep).add (PolyBound.const 4)
  have hW := Nat.le_trans (Nat.add_le_add_right
    (peval_add3 (a := PolyBound.id) (b := lOut) (c := lStep) (M := MArgs)) _)
    (PolyBound.le_eval_add _ (PolyBound.const 4) MArgs)
  have hW4 := (fun (A B C W : Nat) (_ : A + B + C + 5 ≤ W) =>
    (by omega : A ≤ W ∧ B ≤ W ∧ C ≤ W ∧ 4 ≤ W)) _ _ _ _
    (by simp only [PolyBound.eval_const] at hW; exact hW)
  have hS0LLe := peval_fout_compL step0 step1 hMStepL (Nat.le_refl _)
  have hS0HLe := peval_fout_compL step0 step1 hMStepH (Nat.le_refl _)
  have hS1LLe := peval_fout_compR step0 step1 hMStepL (Nat.le_refl _)
  have hS1HLe := peval_fout_compR step0 step1 hMStepH (Nat.le_refl _)
  have hdId : d' ≤ PolyBound.id.eval MArgs := by
    rw [PolyBound.eval_id]; exact Nat.le_succ_of_le (Nat.le_trans (by omega) hMx)
  have h0Id : wsL 0 ≤ PolyBound.id.eval MArgs := by rw [PolyBound.eval_id]; exact Nat.le_succ_of_le hMx
  let PInit := ((funcCongrPoly base).eval MArgs + (KOut * 5800 + 5800) +
      8 * Nat.max WbaL WbaH + 8 * KOut + 32) +
    ((1 + 1) * ((wsH 0 + WoutH + 1) * 20000) + 20000) +
    KOut * 4320 + 16 * KOut + 16 * Nat.max WoutH WoutH + 4500
  let S := wsL 0 + WoutL + funcOutWidth step0 bsL + funcOutWidth step1 bsL + WbdL +
    wsH 0 + WoutH + funcOutWidth step0 bsH + funcOutWidth step1 bsH + WbdH + 2
  exact dStep1.mono (Nat.add_le_add_left (polyCost_mono (lrnPrevHalf_arith ((termCongrPoly x).eval M)
    (sumFinVec (fun j => (termCongrPoly (ys j)).eval M)) (termWidth m x) KYs ((funcCongrPoly base).eval MArgs)
    (wsL 0) WoutL WoutH WbaL WbaH _ _ WbdL _ _ WbdH
    ((funcCongrPoly step0).eval MStep) ((funcCongrPoly step1).eval MStep) ((funcCongrPoly bound).eval MArgs)
    d' (wSumP.eval MArgs) (PolyBound.id.eval MArgs) _ (700 + 1) (10000 + 1) (10 + 1)
    (((funcCongrPoly (.lrn base step0 step1 bound)).comp mArgsP).eval M)
    ((lrnPrevHalfPoly base step0 step1 bound x ys).eval M) PInit S KOut (lOut.eval MArgs) rfl rfl rfl hdId
    (Nat.le_trans h0Id hW4.1) (Nat.le_trans hWoutLLe hW4.2.1) (Nat.le_trans hWoutHLe hW4.2.1)
    (Nat.le_trans hS0LLe hW4.2.2.1) (Nat.le_trans hS0HLe hW4.2.2.1) (Nat.le_trans hS1LLe hW4.2.2.1)
    (Nat.le_trans hS1HLe hW4.2.2.1) (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    (Nat.le_max_left _ _) hW4.2.2.2 (baLe rfl) (baLe rfl) (baLe rfl) (Nat.le_of_eq hSqEq.symm) hPLrn
    (Nat.le_refl _) (Nat.max_le.mpr ⟨hWoutLLe, hWoutHLe⟩) hOut) Γ Δ) BCont)

/-- Polynomial `polyCost` envelope for `g0StarB_notIsZero_from_eqZero`. -/
def notIsZeroFromEqZeroPoly {ctx : Nat} (x : PV1Term false ctx) : PolyBound :=
  let w := (termBitPoly x).add (PolyBound.const 2)
  ((termCongrPoly x).add ((PolyBound.const 20000).mul (w.mul w))).add (PolyBound.const 40000)

/-- Pure `Nat` arithmetic helper for `g0StarB_notIsZero_from_eqZero` (zero circuits in scope). -/
theorem notIsZeroFromEqZero_arith (Wx Px Bw Wval Out : Nat)
    (h1 : Wx ≤ Bw) (hW : Bw + 3 ≤ Wval)
    (hOut : Px + 20001 * (Wval * Wval) + 40000 ≤ Out) :
    (Px + ((Wx + 1) * (Wx + 1) * 17000 + 30000) + 8 * Wx) + 2 + 2 ≤ Out := by
  have hm := Nat.mul_le_mul (by omega : Wx + 1 ≤ Wval) (by omega : Wx + 2 ≤ Wval)
  have hSub : (Wx + 1) * (Wx + 1) * 17000 + 8 * Wx ≤ ((Wx + 1) * (Wx + 2)) * 17000 := by
    rw [Nat.mul_add (Wx + 1) Wx 2, Nat.mul_add (Wx + 1) Wx 1]; clear hOut hm; omega
  have hSq : (Wx + 1) * (Wx + 1) * 17000 + 8 * Wx ≤ 20001 * (Wval * Wval) :=
    Nat.le_trans hSub (by rw [Nat.mul_comm _ 17000]; exact Nat.mul_le_mul (baLe rfl) hm)
  clear hm hSub; omega

private theorem notIsZeroFromEqZero_bound {ctx : Nat} {m : Fin ctx → Nat}
    (x : PV1Term false ctx) {M : Nat} (hM : maxBitBound m ≤ M) :
    ((termCongrPoly x).eval M + ((termWidth m x + 1) * (termWidth m x + 1) * 17000 + 30000) +
      8 * Nat.max (termWidth m x) (termWidth m x)) + 2 + 2 ≤
      (notIsZeroFromEqZeroPoly x).eval M := by
  have hWxLe : termWidth m x ≤ (termBitPoly x).eval M :=
    Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
  let w := (termBitPoly x).add (PolyBound.const 2)
  have hOutGe := Nat.le_trans (Nat.add_le_add
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_refl _))
      (by simp only [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.le_refl _)) _)
      (PolyBound.le_eval_add (termCongrPoly x) ((PolyBound.const 20000).mul (w.mul w)) M))
    (Nat.le_succ 40000)) (peval_add_const _ 40000 M)
  have hmSelf : Nat.max (termWidth m x) (termWidth m x) = termWidth m x := Nat.max_self _
  rw [hmSelf]
  exact notIsZeroFromEqZero_arith (termWidth m x) ((termCongrPoly x).eval M)
    ((termBitPoly x).eval M) (w.eval M) ((notIsZeroFromEqZeroPoly x).eval M)
    hWxLe (peval_add_const (termBitPoly x) 2 M) hOutGe

private theorem notIsZero_hEqCur {W1 W2 b1 b2 : Nat} {u : Fin W1 → Nat} {v : Fin W2 → Nat}
    {w : Fin W1 → Nat} (hW : W1 = W2) (huv : (fun j : Fin W1 => v ⟨j.val, hW ▸ j.isLt⟩) = w) :
    bvEqList (circuitBitVec b1 u) (circuitBitVec b2 v) =
      bvEqList (circuitBitVec b1 u) (circuitBitVec b2 w) := by
  rw [← huv]
  exact (bvEqList_castWidth_eq rfl hW b1 b2 u v).symm

/-- Derive `.neg (.fvar (bR + (addIsZero cCur curW hcur).wire))` from unpacked `¬(x = 0)` at `bZ`
when `curW = (compileTerm cX m env x).wires`. -/
def g0StarB_notIsZero_from_eqZero {ctx W : Nat} {cCur cX cTotR : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M) (x : PV1Term false ctx)
    {curW : Fin W → Nat} {hcur : ∀ j, curW j < cCur.size}
    (hW : termWidth m x = W)
    (hCurEq : (fun j : Fin (termWidth m x) => curW ⟨j.val, hW ▸ j.isLt⟩) =
      (compileTerm cX m env x).wires)
    (eZR : (addIsZero cCur curW hcur).circuit.Extends cTotR)
    (eXR : (compileTerm cX m env x).circuit.Extends cTotR)
    {bZ bR : Nat} {Γ Δ : List QForm}
    (hDefZ : ∀ φ ∈ circuitDefList (compileEqCircuit m env x zeroTerm).1 bZ, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTotR bR, φ ∈ Γ)
    (hLitZ : .neg (.fvar (bZ + (compileEqCircuit m env x zeroTerm).2)) ∈ Γ) :
    GStarBounded 0 Γ (.neg (.fvar (bR + (addIsZero cCur curW hcur).wire)) :: Δ)
      (polyCost ((notIsZeroFromEqZeroPoly x).eval M) Γ Δ) :=
  let cZ := (compileEqCircuit m env x zeroTerm).1
  let rXZ := compileTerm QCircuit.empty m env x
  let rZZ := compileTerm rXZ.circuit m env zeroTerm
  have hsZ := rXZ.circuit.size_le_of_extends rZZ.ext
  have eXZ := (compileEqCircuit_parts_ext m env x zeroTerm).1
  have eEqZ : (addBvEqFlex rZZ.circuit rXZ.wires rZZ.wires
      (fun j => Nat.lt_of_lt_of_le (rXZ.lt j) hsZ) rZZ.lt).circuit.Extends cZ :=
    cZ.extends_refl
  let rXR := compileTerm cX m env x
  let goal := QForm.neg (.fvar (bR + (addIsZero cCur curW hcur).wire))
  let E := bvEqList (circuitBitVec bZ rXZ.wires) (circuitBitVec bR rXR.wires)
  have hEqCur : bvEqList (circuitBitVec bZ rXZ.wires) (circuitBitVec bR curW) = E :=
    notIsZero_hEqCur hW hCurEq
  let dNz := ((g0StarB_notIsZero_of_notEqZero hW eEqZ eZR
    (Γ := E ++ Γ) (Δ := Δ)
    (fun φ hφ => List.mem_append_right _ (hDefZ φ hφ))
    (fun φ hφ => List.mem_append_right _ (hDefR φ hφ))
    (List.mem_append_right _ hLitZ)
    (fun _ hk => hEqCur ▸ List.mem_append_left _
      (mem_accumList_of_lt (bvBitEq (circuitBitVec bZ rXZ.wires) (circuitBitVec bR curW)) hk))).mono
    (polyCost_mono_consR _ (E ++ Γ) Δ goal)).mono (Nat.le_add_left _ 0)
  let dAll := ((g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec bZ rXZ.wires) (bitVecAtom_circuitBitVec bR rXR.wires)
    (fun B dB => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXZ eXR B hDefZ hDefR dB)
    dNz).mono (Nat.le_of_eq (Nat.zero_add _))).dropRPoly
    (R := goal) (Rsz := 2) (Nat.le_refl 2)
  dAll.mono (polyCost_mono (notIsZeroFromEqZero_bound x hM) Γ Δ)

/-- Polynomial `polyCost` envelope for `g0StarB_lrnBound_eq_vTerm`. -/
def lrnBoundVTermPoly {ctx k : Nat} (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) : PolyBound :=
  let mArgs := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let pArgs := (termCongrPoly x).add (sumPolyFin (fun j => termCongrPoly (ys j)))
  let wArgs := ((termBitPoly x).add (sumPolyFin (fun j => termBitPoly (ys j)))).add
    ((lenPoly bound).comp mArgs)
  ((pArgs.add ((funcCongrPoly bound).comp mArgs)).add ((PolyBound.const 48).mul wArgs)).add
    (PolyBound.const 1000)

/-- Left-only width-reindex invariance for `bvEqList` (leaves the right wire vector untouched). -/
theorem bvEqList_castWidth_left {Wa₁ Wa₂ Wb : Nat} (ha : Wa₁ = Wa₂)
    (b₁ b₂ : Nat) (u : Fin Wa₂ → Nat) (hu : ∀ j : Fin Wa₁, j.val < Wa₂) (v : Fin Wb → Nat) :
    bvEqList (circuitBitVec b₁ (fun j : Fin Wa₁ => u ⟨j.val, hu j⟩)) (circuitBitVec b₂ v) =
      bvEqList (circuitBitVec b₁ u) (circuitBitVec b₂ v) := by
  subst ha
  rfl

/-- Pure `Nat` budget helper for `g0StarB_lrnBound_eq_vTerm` (zero circuits in scope). -/
theorem lrnBoundVTerm_arith (Px PYs PBd Wx KYs WB Out : Nat)
    (hOut : (Px + PYs) + PBd + 48 * (Wx + KYs + WB) + 1000 ≤ Out) :
    Px + ((PYs + 8 * KYs) + ((32 + WB + WB * 7) + PBd) + KYs + 7 * KYs) +
      8 * Nat.max Wx Wx ≤ Out := by
  have hmX : Nat.max Wx Wx = Wx := Nat.max_self Wx
  rw [hmX]
  have hRe : Px + ((PYs + 8 * KYs) + ((32 + WB + WB * 7) + PBd) + KYs + 7 * KYs) + 8 * Wx =
      ((Px + PYs) + PBd) + (8 * Wx + (8 * KYs + KYs + 7 * KYs) + (WB + WB * 7)) + 32 := by ac_rfl
  rw [hRe]
  have hW : 8 * Wx + (8 * KYs + KYs + 7 * KYs) + (WB + WB * 7) ≤ 48 * (Wx + KYs + WB) := by
    have hL : 8 * Wx + (8 * KYs + KYs + 7 * KYs) + (WB + WB * 7) ≤ 16 * (Wx + KYs + WB) := by
      clear hOut hRe hmX; omega
    exact Nat.le_trans hL (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl))
  have hC : 32 ≤ 1000 := Nat.le_of_ble_eq_true rfl
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hW) hC) hOut

private theorem lrnBound_consMem {ctx k b : Nat} {m : Fin ctx → Nat}
    {env : ∀ i : Fin ctx, BitVecQ (m i)} {x : PV1Term false ctx} {ys : Fin k → PV1Term false ctx}
    {curW : Fin (termWidth m (@Fin.cases k (fun _ => PV1Term false ctx) x ys 0)) → Nat}
    {restW : ∀ j : Fin k, Fin (termWidth m (@Fin.cases k (fun _ => PV1Term false ctx) x ys j.succ)) → Nat}
    {cV : QCircuit}
    (hCurEq : curW = (compileTerm QCircuit.empty m env x).wires)
    (hRestEq : restW = (compileTermFam (compileTerm QCircuit.empty m env x).circuit
      (fun j c' => compileTerm c' m env (ys j))).wires)
    (Γ : List QForm) :
    let stepYs := fun (j : Fin k) (c' : QCircuit) => compileTerm c' m env (ys j)
    let rXL := compileTerm QCircuit.empty m env x
    let rYsL := compileTermFam rXL.circuit stepYs
    let rXV := compileTerm cV m env x
    let rYsV := compileTermFam rXV.circuit stepYs
    let rArgsV := compileTermFam cV (fun i c' => compileTerm c' m env (Fin.cases x ys i))
    let EX := bvEqList (circuitBitVec b rXL.wires) (circuitBitVec b rXV.wires)
    let EYs := famEqList b b rYsL.wires rYsV.wires
    let ws : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases x ys i)
    ∀ (i : Fin (k + 1)) (r : Nat),
      r < Nat.max (consBounds (termWidth m x) (fun j => termWidth m (ys j)) i) (ws i) →
      bvBitEq (circuitBitVec b (consWires curW restW i))
        (circuitBitVec b (rArgsV.wires i)) r ∈ EYs ++ (EX ++ Γ) := by
  intro stepYs rXL rYsL rXV rYsV rArgsV EX EYs ws i r hr
  cases i using Fin.cases with
  | zero =>
      change bvBitEq (circuitBitVec b curW) (circuitBitVec b rXV.wires) r ∈ EYs ++ (EX ++ Γ)
      rw [hCurEq]
      exact List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hr))
  | succ j =>
      change bvBitEq (circuitBitVec b (restW j)) (circuitBitVec b (rYsV.wires j)) r ∈ EYs ++ (EX ++ Γ)
      rw [hRestEq]
      exact List.mem_append_left _ (mem_famEqList b b rYsL.wires rYsV.wires j hr)

/-- Bitwise agreement in `G_0^*` between `rBd = boundFnL rRaw.circuit curW ...` inside `tL` and
`compileTerm cV m env (.app bound (Fin.cases x ys))`. -/
def g0StarB_lrnBound_eq_vTerm {ctx k : Nat} {cRaw cV cTot : QCircuit} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M)
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    {curW : Fin (termWidth m (@Fin.cases k (fun _ => PV1Term false ctx) x ys 0)) → Nat}
    {restW : ∀ j : Fin k,
      Fin (termWidth m (@Fin.cases k (fun _ => PV1Term false ctx) x ys j.succ)) → Nat}
    (hCurEq : curW = (compileTerm QCircuit.empty m env x).wires)
    (hRestEq : restW = (compileTermFam (compileTerm QCircuit.empty m env x).circuit
      (fun j c' => compileTerm c' m env (ys j))).wires)
    {hcur : ∀ j, curW j < cRaw.size}
    {hrest : ∀ i j, restW i j < cRaw.size}
    {huCast : ∀ j : Fin (funcOutWidth bound (fun i => termWidth m (Fin.cases x ys i))),
      j.val < funcOutWidth bound
        (consBounds (termWidth m (@Fin.cases k (fun _ => PV1Term false ctx) x ys 0))
          (fun i => termWidth m (@Fin.cases k (fun _ => PV1Term false ctx) x ys i.succ)))}
    (eArgsL : (compileTermFam (compileTerm QCircuit.empty m env x).circuit
      (fun j c' => compileTerm c' m env (ys j))).circuit.Extends cTot)
    (eBdL : (compileFuncCore bound cRaw (consWires curW restW)
      (consWires_lt hcur hrest)).circuit.Extends cTot)
    (eVR : (compileTerm cV m env (.app bound (Fin.cases x ys))).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList
        (circuitBitVec b (fun j : Fin (funcOutWidth bound (fun i => termWidth m (Fin.cases x ys i))) =>
          (compileFuncCore bound cRaw (consWires curW restW)
            (consWires_lt hcur hrest)).wires ⟨j.val, huCast j⟩))
        (circuitBitVec b (compileTerm cV m env (.app bound (Fin.cases x ys))).wires) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((lrnBoundVTermPoly bound x ys).eval M) Γ Δ) := by
  let ws : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases x ys i)
  have hWsEq : consBounds (termWidth m x) (fun j => termWidth m (ys j)) = ws :=
    fin_cases_consBounds_pair x ys
  have hWbdEq : funcOutWidth bound (consBounds (termWidth m x) (fun j => termWidth m (ys j))) =
      funcOutWidth bound ws := congrArg (funcOutWidth bound) hWsEq
  let stepYs := fun (j : Fin k) (c' : QCircuit) => compileTerm c' m env (ys j)
  let rXL := compileTerm QCircuit.empty m env x
  let rYsL := compileTermFam rXL.circuit stepYs
  have eXL : rXL.circuit.Extends cTot := rXL.circuit.extends_trans rYsL.ext eArgsL
  let rXV := compileTerm cV m env x
  let rYsV := compileTermFam rXV.circuit stepYs
  let stepArgs := fun (i : Fin (k + 1)) (c' : QCircuit) =>
    compileTerm c' m env (Fin.cases x ys i)
  let rArgsV := compileTermFam cV stepArgs
  let rOutV := compileFunc rArgsV.circuit bound rArgsV.wires rArgsV.lt
  have eOutV : rOutV.circuit.Extends cTot := eVR
  have eArgsV : rArgsV.circuit.Extends cTot :=
    rArgsV.circuit.extends_trans (rArgsV.circuit.extends_of_logicExtends rOutV.ext) eOutV
  have eYsV : rYsV.circuit.Extends cTot := eArgsV
  have eXV := rXV.circuit.extends_trans rYsV.ext eYsV
  let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let MArgs := mArgsP.eval M
  have hMx := lrn_mArgs_x_le hM x ys
  have hMYs := lrn_mArgs_ys_le hM x ys
  have hMArgs := lrn_mArgs_cases_le hMx hMYs
  let KYs := sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j)))
  let Wbd0 := funcOutWidth bound
    (consBounds (termWidth m ((Fin.cases x ys : Fin (k + 1) → PV1Term false ctx) 0))
      (fun j => termWidth m ((Fin.cases x ys : Fin (k + 1) → PV1Term false ctx) j.succ)))
  let Wbd := funcOutWidth bound ws
  let KOut := Nat.max Wbd0 Wbd
  let EX := bvEqList (circuitBitVec b rXL.wires) (circuitBitVec b rXV.wires)
  let EYs := famEqList b b rYsL.wires rYsV.wires
  let Γ1 := EX ++ Γ
  let Γ2 := EYs ++ Γ1
  let rBd0 := compileFunc cRaw bound (consWires curW restW) (consWires_lt hcur hrest)
  have eBd0 := eBdL
  let dContCast := dCont.castL (congrArg (fun l => l ++ Γ)
    (bvEqList_castWidth_left hWbdEq.symm b b rBd0.wires huCast rOutV.wires))
  let dLeaf := dContCast.weakenSubLPolyBase (Γ₂ := Γ2) (K := KOut) (Q := KOut * 7)
    (fun _ h => lrn_mem_append2_r h)
    (lrn_len_append2 EYs EX Γ)
    (lrn_qSz_append2 EYs EX Γ)
    (Nat.le_of_eq (accumList_length _ _))
    (lrn_qSize_bvBitEq_le b b rfl rfl)
  let hD2' {Γ' : List QForm} (h : ∀ φ ∈ Γ2, φ ∈ Γ') : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ' :=
    fun φ hφ => h φ (lrn_mem_append2_r (hDef φ hφ))
  let dBd := (g0StarB_compileFunc_bvEq_congr bound (consWires curW restW) rArgsV.wires
    (consWires_lt hcur hrest) rArgsV.lt MArgs (hWsEq.symm ▸ hMArgs) hMArgs eBd0 eOutV
    (BCont + polyCost (32 + KOut + KOut * 7) Γ2 Δ) (hD2' (fun _ h => h)) (hD2' (fun _ h => h))
    (lrnBound_consMem hCurEq hRestEq Γ) dLeaf).mono
    ((Nat.add_assoc BCont _ _).le.trans (Nat.add_le_add_left (polyCost_add_self Γ2 Δ) BCont))
  let d2 := g0StarB_seq_ctx (K₁ := KYs) (Q₁ := 7 * KYs)
    (Nat.le_of_eq (famEqList_length b b rYsL.wires rYsV.wires))
    (qListSize_famEqList_le b b rYsL.wires rYsV.wires)
    (fun B dB => g0StarB_compileTermFam_congr stepYs stepYs eArgsL eYsV
      (fun j => (termCongrPoly (ys j)).eval M) B
      (fun j _ _ ex₁ ex₂ {Γ'} B' hSub dB' =>
        let hD' := fun φ hφ => hSub φ (List.mem_append_right _ (hDef φ hφ))
        g0StarB_compileTerm_sameEnv_congr (ys j) env hA M hM ex₁ ex₂ B' hD' hD' dB')
      dB)
    dBd
  let d1 := g0StarB_seq_bvEq
    (bitVecAtom_circuitBitVec b rXL.wires) (bitVecAtom_circuitBitVec b rXV.wires)
    (fun B dB => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXL eXV B hDef hDef dB)
    d2
  have hKOutSelf : KOut = Wbd := by
    change Nat.max (funcOutWidth bound (consBounds (termWidth m x) (fun j => termWidth m (ys j)))) Wbd = Wbd
    rw [congrArg (funcOutWidth bound) hWsEq]; exact Nat.max_self _
  have hPYs := lrn_sumCongr_le ys M; have hKYs := lrn_sumBit_le hM ys
  have hWxLe : termWidth m x ≤ (termBitPoly x).eval M :=
    Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
  have hWbdLe : Wbd ≤ ((lenPoly bound).comp mArgsP).eval M := Nat.le_trans (funcOutWidth_le_lenPoly bound ws)
    (Nat.le_trans ((lenPoly bound).eval_mono hMArgs) (PolyBound.le_eval_comp _ _ M))
  have hBdComp := PolyBound.le_eval_comp (funcCongrPoly bound) mArgsP M
  let pArgsP := (termCongrPoly x).add (sumPolyFin (fun j => termCongrPoly (ys j)))
  let wXYP := (termBitPoly x).add (sumPolyFin (fun j => termBitPoly (ys j)))
  let wArgsP := wXYP.add ((lenPoly bound).comp mArgsP); let pBdP := (funcCongrPoly bound).comp mArgsP
  have hp0 := PolyBound.le_eval_add (termCongrPoly x) (sumPolyFin (fun j => termCongrPoly (ys j))) M
  have hw := peval_add3 (a := termBitPoly x) (b := sumPolyFin (fun j => termBitPoly (ys j)))
    (c := (lenPoly bound).comp mArgsP) (M := M)
  have ha := PolyBound.le_eval_add (pArgsP.add pBdP) ((PolyBound.const 48).mul wArgsP) M
  have ha1 := PolyBound.le_eval_add pArgsP pBdP M
  have h48 := Nat.mul_le_mul (Nat.le_succ 48) (Nat.le_trans (Nat.add_le_add (Nat.add_le_add hWxLe hKYs) hWbdLe) hw)
  have hOutGe := Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.add_le_add
    (Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.add_le_add_left hPYs _) hp0) hBdComp) ha1)
    (Nat.le_trans h48 (peval_mul_const 48 wArgsP M))) ha) (Nat.le_succ 1000)) (peval_add_const _ 1000 M)
  exact d1.mono (Nat.add_le_add_left (polyCost_mono (by
    dsimp only [KOut] at hKOutSelf ⊢; rw [hKOutSelf]
    exact lrnBoundVTerm_arith ((termCongrPoly x).eval M) (sumFinVec fun j => (termCongrPoly (ys j)).eval M)
      ((funcCongrPoly bound).eval MArgs) (termWidth m x) KYs Wbd
      ((lrnBoundVTermPoly bound x ys).eval M) hOutGe) Γ Δ) BCont)

/-- Polynomial `polyCost` envelope for `g0StarB_lrnRaw_eq_uTerm`. -/
def lrnRawUTermPoly (par : Bool) {ctx k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) : PolyBound :=
  let stepFn := if par then step1 else step0
  let mArgs := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let lOut := (lenPoly base).max (lenPoly bound)
  let lIn := PolyBound.id.max lOut
  let lInM := lIn.comp mArgs
  let lRaw := (((lenPoly step0).max (lenPoly step1)).comp lInM).add (PolyBound.const 2)
  let pArgs := ((termCongrPoly x).add (lrnPrevHalfPoly base step0 step1 bound x ys)).add
    (sumPolyFin (fun j => termCongrPoly (ys j)))
  let wArgs := (((termBitPoly x).add (lOut.comp mArgs)).add
    (sumPolyFin (fun j => termBitPoly (ys j)))).add lRaw
  let pStep := (funcCongrPoly stepFn).comp lInM
  ((((extractParPoly x).add pArgs).add pStep).add
    ((PolyBound.const 20000).mul wArgs)).add (PolyBound.const 100000)

/-- Pure `Nat` budget helper for `g0StarB_lrnRaw_eq_uTerm` (zero circuits in scope). -/
theorem lrnRawUTerm_arith (PPar Px PPrev PYs PStep Wx WO WY WR WRaw WsFnL WsFnU KOut Out : Nat)
    (h1 : WRaw ≤ WR) (h2 : WsFnL ≤ WRaw) (h3 : WsFnU ≤ WR) (h4 : KOut ≤ WR)
    (hOut : PPar + (Px + PPrev + PYs) + PStep + 20000 * (Wx + WO + WY + WR) + 100000 ≤ Out) :
    PPar + (Px + (PPrev + ((PYs + 8 * WY) +
        ((32 + KOut + KOut * 7) +
          (((WRaw + 1) * 10500 + 10500) + PStep +
            KOut * 4320 + 16 * Nat.max WRaw WsFnL +
            16 * Nat.max WsFnL WsFnU + 4500)) +
        WY + 7 * WY) + 8 * WO) + 8 * Nat.max Wx Wx) + 2 + 6 ≤ Out := by
  have hmA : Nat.max WRaw WsFnL = WRaw := Nat.max_eq_left h2
  have hmB : Nat.max WsFnL WsFnU ≤ WR := Nat.max_le.mpr ⟨Nat.le_trans h2 h1, h3⟩
  have hmC : Nat.max Wx Wx = Wx := Nat.max_self Wx
  rw [hmA, hmC, Nat.add_mul WRaw 1 10500]; omega
private theorem lrnRaw_hWsU {ctx k : Nat} {m : Fin ctx → Nat}
    (x tHalf : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) :
    (fun i : Fin (k + 2) => termWidth m (Fin.cases x (Fin.cases tHalf ys) i)) =
      consBounds (termWidth m x) (consBounds (termWidth m tHalf) (fun j => termWidth m (ys j))) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i1 => cases i1 using Fin.cases <;> rfl

private theorem lrnRaw_hConsEq {ctx k WoutL bR : Nat} {cU : QCircuit} {m : Fin ctx → Nat}
    {env : ∀ i : Fin ctx, BitVecQ (m i)} {x tHalf : PV1Term false ctx}
    {ys : Fin k → PV1Term false ctx}
    {curW : Fin (termWidth m x) → Nat}
    (hCurEq : curW = (compileTerm QCircuit.empty m env x).wires)
    (rPrevWires : Fin WoutL → Nat)
    (rYsLWires : ∀ j : Fin k, Fin (termWidth m (ys j)) → Nat)
    (hYsEq : rYsLWires =
      (compileTermFam (compileTerm QCircuit.empty m env x).circuit
        (fun j c' => compileTerm c' m env (ys j))).wires)
    (Γ0 : List QForm) :
    let rXL := compileTerm QCircuit.empty m env x
    let rYsL := compileTermFam rXL.circuit (fun j c' => compileTerm c' m env (ys j))
    let rXU := compileTerm cU m env x
    let rTHU := compileTerm rXU.circuit m env tHalf
    let rYsU := compileTermFam rTHU.circuit (fun j c' => compileTerm c' m env (ys j))
    let rArgsU := compileTermFam cU (fun i c' => compileTerm c' m env (Fin.cases x (Fin.cases tHalf ys) i))
    let EX := bvEqList (circuitBitVec bR rXL.wires) (circuitBitVec bR rXU.wires)
    let EPrev := bvEqList (circuitBitVec bR rPrevWires) (circuitBitVec bR rTHU.wires)
    let EYs := famEqList bR bR rYsL.wires rYsU.wires
    let Γ3 := EYs ++ (EPrev ++ (EX ++ Γ0))
    let wsL := fun i => termWidth m (Fin.cases x ys i)
    let wsU := fun i => termWidth m (Fin.cases x (Fin.cases tHalf ys) i)
    ∀ (i : Fin (k + 2)) (r : Nat),
      r < Nat.max (consBounds (wsL 0) (consBounds WoutL (fun j => wsL j.succ)) i) (wsU i) →
      bvBitEq
        (circuitBitVec bR (consWires curW (consWires rPrevWires rYsLWires) i))
        (circuitBitVec bR (rArgsU.wires i)) r ∈ Γ3 := by
  intro rXL rYsL rXU rTHU rYsU rArgsU EX EPrev EYs Γ3 wsL wsU i r hr
  cases i using Fin.cases with
  | zero =>
      change bvBitEq (circuitBitVec bR curW) (circuitBitVec bR rXU.wires) r ∈ Γ3
      rw [hCurEq]
      exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (mem_accumList_of_lt _ hr)))
  | succ i1 =>
      cases i1 using Fin.cases with
      | zero =>
          exact List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hr))
      | succ j =>
          change bvBitEq (circuitBitVec bR (rYsLWires j))
            (circuitBitVec bR (rYsU.wires j)) r ∈ Γ3
          rw [congrFun hYsEq j]
          exact List.mem_append_left _ (mem_famEqList bR bR rYsL.wires rYsU.wires j hr)

private theorem lrnRaw_eStepL {cBase cTot : QCircuit} {Wout : Nat} (a : CWireVec cBase Wout)
    {b : CWireVec cBase Wout} (h : a = b) (ha : a.circuit.Extends cTot) :
    b.circuit.Extends cTot := h ▸ ha

private theorem lrnRaw_hMStepU {ctx k : Nat} {m : Fin ctx → Nat} {MArgs MStep : Nat}
    (lOut : PolyBound) (hMStep : MStep = (PolyBound.id.max lOut).eval MArgs)
    {x tHalf : PV1Term false ctx} {ys : Fin k → PV1Term false ctx}
    (hx : termWidth m x ≤ MArgs) (hWt : termWidth m tHalf ≤ lOut.eval MArgs)
    (hMYs : maxBitBound (fun j => termWidth m (ys j)) ≤ MArgs) :
    maxBitBound (fun i => termWidth m (Fin.cases x (Fin.cases tHalf ys) i)) ≤ MStep := by
  rw [lrnRaw_hWsU x tHalf ys]
  exact lrn_mStep_consBounds_le lOut hMStep hx hWt hMYs

private def lrnRaw_dBranch {ctx k bR WoutL MStep : Nat}
    {cS0 cS1 cU cTot : QCircuit} {m : Fin ctx → Nat}
    (step0 step1 : PV1Func false (k + 2)) {x tHalf : PV1Term false ctx}
    {ys : Fin k → PV1Term false ctx} {curBit0 : Nat}
    (curW : Fin (termWidth m x) → Nat) (prevW : Fin WoutL → Nat)
    (rYsLWires : ∀ j : Fin k, Fin (termWidth m (ys j)) → Nat)
    (hs0 : ∀ i j, consWires curW (consWires prevW rYsLWires) i j < cS0.size)
    (hs1 : ∀ i j, consWires curW (consWires prevW rYsLWires) i j < cS1.size)
    (hBit0 : curBit0 < (compileFuncCore step1 cS1 (consWires curW (consWires prevW rYsLWires)) hs1).circuit.size)
    (hrS0 : ∀ j, (compileFuncCore step0 cS0 (consWires curW (consWires prevW rYsLWires)) hs0).wires j <
      (compileFuncCore step1 cS1 (consWires curW (consWires prevW rYsLWires)) hs1).circuit.size)
    (rArgsU : TermCWireFam cU (fun i => termWidth m (Fin.cases x (Fin.cases tHalf ys) i)))
    (hMStepL : maxBitBound (consBounds (termWidth m x) (consBounds WoutL (fun j => termWidth m (ys j)))) ≤ MStep)
    (hMStepU : maxBitBound (fun i => termWidth m (Fin.cases x (Fin.cases tHalf ys) i)) ≤ MStep)
    {Γ3 Δ : List QForm} (BCont : Nat)
    (hDef3 : ∀ φ ∈ circuitDefList cTot bR, φ ∈ Γ3)
    (hConsEq : ∀ (i : Fin (k + 2)) (r : Nat),
      r < Nat.max (consBounds (termWidth m x) (consBounds WoutL (fun j => termWidth m (ys j))) i)
        (termWidth m (Fin.cases x (Fin.cases tHalf ys) i)) →
      bvBitEq
        (circuitBitVec bR (consWires curW (consWires prevW rYsLWires) i))
        (circuitBitVec bR (rArgsU.wires i)) r ∈ Γ3)
    (par : Bool) :
    let rS0 := compileFuncCore step0 cS0 (consWires curW (consWires prevW rYsLWires)) hs0
    let rS1 := compileFuncCore step1 cS1 (consWires curW (consWires prevW rYsLWires)) hs1
    let Ws0L := funcOutWidth step0 (consBounds (termWidth m x) (consBounds WoutL (fun j => termWidth m (ys j))))
    let Ws1L := funcOutWidth step1 (consBounds (termWidth m x) (consBounds WoutL (fun j => termWidth m (ys j))))
    let WRaw := Nat.max Ws0L Ws1L
    let rRaw := addBvIte rS1.circuit WRaw curBit0 rS1.wires rS0.wires hBit0 rS1.lt hrS0
    let WsFnL := funcOutWidth (if par then step1 else step0)
      (consBounds (termWidth m x) (consBounds WoutL (fun j => termWidth m (ys j))))
    let WsFnU := funcOutWidth (if par then step1 else step0)
      (fun i => termWidth m (Fin.cases x (Fin.cases tHalf ys) i))
    let KOut := Nat.max WRaw WsFnU
    let rOutU := compileFuncCore (if par then step1 else step0) rArgsU.circuit rArgsU.wires rArgsU.lt
    rRaw.circuit.Extends cTot →
    rS0.circuit.Extends cTot →
    rS1.circuit.Extends cTot →
    rOutU.circuit.Extends cTot →
    (if par then QForm.fvar (bR + curBit0) else QForm.neg (.fvar (bR + curBit0))) ∈ Γ3 →
    GStarBounded 0 (bvEqList (circuitBitVec bR rRaw.wires) (circuitBitVec bR rOutU.wires) ++ Γ3)
      Δ (BCont + polyCost (32 + KOut + KOut * 7) Γ3 Δ) →
    GStarBounded 0 Γ3 Δ
      (BCont + polyCost ((32 + KOut + KOut * 7) +
        (((WRaw + 1) * 10500 + 10500) +
          (funcCongrPoly (if par then step1 else step0)).eval MStep +
          KOut * 4320 + 16 * Nat.max WRaw WsFnL + 16 * Nat.max WsFnL WsFnU + 4500)) Γ3 Δ) := by
  intro rS0 rS1 Ws0L Ws1L WRaw rRaw WsFnL WsFnU KOut rOutU
  let cw := consWires curW (consWires prevW rYsLWires)
  let mD {Γ' : List QForm} (h : ∀ φ ∈ Γ3, φ ∈ Γ') : ∀ φ ∈ circuitDefList cTot bR, φ ∈ Γ' :=
    fun φ hφ => h φ (hDef3 φ hφ)
  cases par
  · exact fun eRaw eS0 _ eOutU hLit3 dLeaf =>
      (g0StarB_chain_bvEq (bitVecAtom_circuitBitVec bR rRaw.wires)
        (bitVecAtom_circuitBitVec bR rS0.wires) (bitVecAtom_circuitBitVec bR rOutU.wires)
        (fun {_} B1 hSub1 dB1 => g0StarB_addBvIte_false (Nat.le_max_left Ws0L Ws1L) eRaw B1
          (mD hSub1) (hSub1 _ hLit3) dB1)
        (fun {_} B2 hSub2 dB2 => g0StarB_compileFunc_bvEq_congr step0 cw rArgsU.wires _ rArgsU.lt
          MStep hMStepL hMStepU eS0 eOutU B2 (mD hSub2) (mD hSub2)
          (fun i r hr => hSub2 _ (hConsEq i r hr)) dB2)
        dLeaf).mono ((Nat.add_assoc BCont _ _).le.trans (Nat.add_le_add_left (polyCost_add_self Γ3 Δ) BCont))
  · exact fun eRaw _ eS1 eOutU hLit3 dLeaf =>
      (g0StarB_chain_bvEq (bitVecAtom_circuitBitVec bR rRaw.wires)
        (bitVecAtom_circuitBitVec bR rS1.wires) (bitVecAtom_circuitBitVec bR rOutU.wires)
        (fun {_} B1 hSub1 dB1 => g0StarB_addBvIte_true (Nat.le_max_right Ws0L Ws1L) eRaw B1
          (mD hSub1) (hSub1 _ hLit3) dB1)
        (fun {_} B2 hSub2 dB2 => g0StarB_compileFunc_bvEq_congr step1 cw rArgsU.wires _ rArgsU.lt
          MStep hMStepL hMStepU eS1 eOutU B2 (mD hSub2) (mD hSub2)
          (fun i r hr => hSub2 _ (hConsEq i r hr)) dB2)
        dLeaf).mono ((Nat.add_assoc BCont _ _).le.trans (Nat.add_le_add_left (polyCost_add_self Γ3 Δ) BCont))

private theorem lrnRaw_hLitQF (par : Bool) (n : Nat) :
    IsQFree (if par then QForm.fvar n else QForm.neg (.fvar n)) = true := by
  cases par <;> rfl

private theorem lrnRaw_hLitSz (par : Bool) (n : Nat) :
    qSize (if par then QForm.fvar n else QForm.neg (.fvar n)) ≤ 2 := by
  cases par
  · exact Nat.le_refl 2
  · exact Nat.le_succ 1

private theorem lrnRaw_qSz_lit0 (par : Bool) (n : Nat) (Γ : List QForm) :
    qListSize ((if par then QForm.fvar n else QForm.neg (.fvar n)) :: Γ) ≤
      qListSize Γ + 2 := by
  have hs := lrnRaw_hLitSz par n
  simp only [qListSize]
  omega

private theorem lrnRaw_len_append3 (E1 E2 E3 : List QForm) (x : QForm) (Γ : List QForm) :
    Γ.length ≤ (E1 ++ (E2 ++ (E3 ++ x :: Γ))).length := by
  simp only [List.length_append, List.length_cons]; omega

private theorem lrnRaw_qSz_append3 (E1 E2 E3 : List QForm) (x : QForm) (Γ : List QForm) :
    qListSize Γ ≤ qListSize (E1 ++ (E2 ++ (E3 ++ x :: Γ))) := by
  simp only [qListSize_append, qListSize]; omega

private theorem lrnRaw_wsFnL_le (par : Bool) {k Ws0L Ws1L : Nat}
    {step0 step1 : PV1Func false (k + 2)} {ws : Fin (k + 2) → Nat}
    (h0 : Ws0L = funcOutWidth step0 ws) (h1 : Ws1L = funcOutWidth step1 ws) :
    funcOutWidth (if par then step1 else step0) ws ≤ Nat.max Ws0L Ws1L := by
  cases par
  · rw [h0]; exact Nat.le_max_left _ _
  · rw [h1]; exact Nat.le_max_right _ _

/-- Bitwise agreement in `G_0^*` between `rRaw` inside `compileLRNStep` at `s = 0` and
`compileTerm cU m env (.app stepFn (Fin.cases x (Fin.cases tHalf ys)))`. -/
def g0StarB_lrnRaw_eq_uTerm (par : Bool) {ctx k d' : Nat} {cU cTot : QCircuit}
    {m : Fin ctx → Nat} (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (M : Nat) (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (hWx : termWidth m x = d' + 1) (hdPrevL : d' ≤ termWidth m (Fin.cases x ys 0))
    (h0Lt : 0 < termWidth m (Fin.cases x ys 0))
    (eL : (compileTerm QCircuit.empty m env
      (.app (.lrn base step0 step1 bound) (Fin.cases x ys))).circuit.Extends cTot)
    (eUR : (compileTerm cU m env
      (.app (if par then step1 else step0)
        (Fin.cases x (Fin.cases
          (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))).circuit.Extends
      cTot)
    {bP bR : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDefP : ∀ φ ∈ circuitDefList (compileEqCircuit m env x (s0Term (halfTerm x))).1 bP, φ ∈ Γ)
    (hDefR : ∀ φ ∈ circuitDefList cTot bR, φ ∈ Γ)
    (hLitP : (if par then .neg (.fvar (bP + (compileEqCircuit m env x (s0Term (halfTerm x))).2))
      else .fvar (bP + (compileEqCircuit m env x (s0Term (halfTerm x))).2)) ∈ Γ) :
    let stepArgsL := fun (i : Fin (k + 1)) (c' : QCircuit) => compileTerm c' m env (Fin.cases x ys i)
    let rArgsL := compileTermFam QCircuit.empty stepArgsL
    let wsL : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases x ys i)
    let WbaL := funcOutWidth base (fun i => wsL i.succ)
    let WbdL := funcOutWidth bound wsL
    let WoutL := Nat.max WbaL WbdL
    let rBaseL := compileFuncCore base rArgsL.circuit (fun i => rArgsL.wires i.succ)
      (fun i => rArgsL.lt i.succ)
    let h1L := rArgsL.circuit.size_le_of_extends (rArgsL.circuit.extends_of_logicExtends rBaseL.ext)
    let rZL := addConstFalse rBaseL.circuit
    let h2L := rBaseL.circuit.size_le_of_extends (rBaseL.circuit.extends_of_logicExtends rZL.ext)
    let eZL := rArgsL.circuit.logicExtends_trans rBaseL.ext rZL.ext
    let basePadL := padWireVec WoutL rBaseL.wires rZL.wire
    let hBasePadL := padWireVec_lt WoutL (fun j => Nat.lt_of_lt_of_le (rBaseL.lt j) h2L) rZL.lt
    let hxZL : ∀ j, rArgsL.wires 0 j < rZL.circuit.size :=
      fun j => Nat.lt_of_lt_of_le (rArgsL.lt 0 j) (Nat.le_trans h1L h2L)
    let step0FnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat) (prevW : Fin WoutL → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
        (hp : ∀ j, prevW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      compileFuncCore step0 c' (consWires curW (consWires prevW (fun i => rArgsL.wires i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz)))
    let step1FnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat) (prevW : Fin WoutL → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size)
        (hp : ∀ j, prevW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      compileFuncCore step1 c' (consWires curW (consWires prevW (fun i => rArgsL.wires i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz)))
    let boundFnL := fun (c' : QCircuit) (curW : Fin (wsL 0) → Nat)
        (he : rZL.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
      let hSz := rArgsL.circuit.size_le_of_extends
        (rArgsL.circuit.extends_of_logicExtends (rArgsL.circuit.logicExtends_trans eZL he))
      let rB := compileFuncCore bound c' (consWires curW (fun i => rArgsL.wires i.succ))
        (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (rArgsL.lt i.succ j) hSz))
      (⟨rB.circuit, fun j => rB.wires ⟨j.val, by
          have hEq : consBounds (wsL 0) (fun i => wsL i.succ) = wsL := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hEq]; exact j.isLt⟩,
        rB.ext, fun j => rB.lt _⟩ : CWireVec c' WbdL)
    let rPrevL := compileLRNLoop rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
      step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL d' hdPrevL
    let h1S := rZL.circuit.size_le_of_extends (rZL.circuit.extends_of_logicExtends rPrevL.ext)
    let curW : Fin (wsL 0) → Nat := shiftRightWires 0 (rArgsL.wires 0) rZL.wire
    let hcur1 : ∀ j, curW j < rPrevL.circuit.size :=
      fun j => Nat.lt_of_lt_of_le (shiftRightWires_lt 0 hxZL rZL.lt j) h1S
    let rZero := addIsZero rPrevL.circuit curW hcur1
    let h2S := rPrevL.circuit.size_le_of_extends (rPrevL.circuit.extends_of_logicExtends rZero.ext)
    let eZS := rZL.circuit.logicExtends_trans rPrevL.ext rZero.ext
    let rS0 := step0FnL rZero.circuit curW rPrevL.wires eZS
      (fun j => Nat.lt_of_lt_of_le (hcur1 j) h2S) (fun j => Nat.lt_of_lt_of_le (rPrevL.lt j) h2S)
    let h3S := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
    let eS0S := rZL.circuit.logicExtends_trans eZS rS0.ext
    let rS1 := step1FnL rS0.circuit curW rPrevL.wires eS0S
      (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2S h3S))
      (fun j => Nat.lt_of_lt_of_le (rPrevL.lt j) (Nat.le_trans h2S h3S))
    let h4S := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
    let curBit0 := rArgsL.wires 0 ⟨0, h0Lt⟩
    let hBit0 : curBit0 < rS1.circuit.size :=
      Nat.lt_of_lt_of_le (hxZL ⟨0, h0Lt⟩)
        (Nat.le_trans h1S (Nat.le_trans h2S (Nat.le_trans h3S h4S)))
    let Ws0L := funcOutWidth step0 (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ)))
    let Ws1L := funcOutWidth step1 (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ)))
    let rRaw := addBvIte rS1.circuit (Nat.max Ws0L Ws1L) curBit0 rS1.wires rS0.wires hBit0
      rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4S)
    GStarBounded 0
      (bvEqList (circuitBitVec bR rRaw.wires)
        (circuitBitVec bR (compileTerm cU m env
          (.app (if par then step1 else step0)
            (Fin.cases x (Fin.cases
              (.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))).wires) ++ Γ)
      Δ BCont →
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((lrnRawUTermPoly par base step0 step1 bound x ys).eval M) Γ Δ) := by
  intro stepArgsL rArgsL wsL WbaL WbdL WoutL rBaseL h1L rZL h2L eZL basePadL hBasePadL hxZL
    step0FnL step1FnL boundFnL rPrevL h1S curW hcur1 rZero h2S eZS rS0 h3S eS0S rS1 h4S
    curBit0 hBit0 Ws0L Ws1L rRaw dCont
  let stepFn := if par then step1 else step0
  let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
  let stepArgsU := fun (i : Fin (k + 2)) (c' : QCircuit) =>
    compileTerm c' m env (Fin.cases x (Fin.cases tHalf ys) i)
  let rArgsU := compileTermFam cU stepArgsU
  let rOutU := compileFuncCore stepFn rArgsU.circuit rArgsU.wires rArgsU.lt
  have eOutU : rOutU.circuit.Extends cTot := eUR
  let stepYs := fun (j : Fin k) (c' : QCircuit) => compileTerm c' m env (ys j)
  let rXU := compileTerm cU m env x
  let rTHU := compileTerm rXU.circuit m env tHalf
  let rYsU := compileTermFam rTHU.circuit stepYs
  have eArgsU : rArgsU.circuit.Extends cTot :=
    rArgsU.circuit.extends_trans (rArgsU.circuit.extends_of_logicExtends rOutU.ext) eOutU
  have eTHU : rTHU.circuit.Extends cTot := rTHU.circuit.extends_trans rYsU.ext eArgsU
  exact
    let hLast := compileLRNLoop_last_eq rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
      step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL d' hWx hdPrevL h0Lt
    let eStepL := lrnRaw_eStepL
      (compileLRNLoop rZL.circuit (rArgsL.wires 0) rZL.wire hxZL rZL.lt
        step0FnL step1FnL boundFnL (Nat.le_max_right WbaL WbdL) basePadL hBasePadL (wsL 0) (Nat.le_refl _))
      hLast eL
    let eS1S := rZL.circuit.logicExtends_trans eS0S rS1.ext
    let h5S := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
    let eRawS := rZL.circuit.logicExtends_trans eS1S rRaw.ext
    let rBd := boundFnL rRaw.circuit curW eRawS
      (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2S (Nat.le_trans h3S (Nat.le_trans h4S h5S))))
    let h6S := rRaw.circuit.size_le_of_extends (rRaw.circuit.extends_of_logicExtends rBd.ext)
    let rMin := addBvMin rBd.circuit WoutL rRaw.wires rBd.wires
      (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6S) rBd.lt
    let h7S := rBd.circuit.size_le_of_extends (rBd.circuit.extends_of_logicExtends rMin.ext)
    let rNext := addBvIte rMin.circuit WoutL rZero.wire rPrevL.wires rMin.wires
      (Nat.lt_of_lt_of_le rZero.lt
        (Nat.le_trans h3S (Nat.le_trans h4S (Nat.le_trans h5S (Nat.le_trans h6S h7S)))))
      (fun j => Nat.lt_of_lt_of_le (rPrevL.lt j)
        (Nat.le_trans h2S (Nat.le_trans h3S (Nat.le_trans h4S (Nat.le_trans h5S (Nat.le_trans h6S h7S))))))
      rMin.lt
    let eNext := eStepL
    let eMin := rMin.circuit.extends_trans (rMin.circuit.extends_of_logicExtends rNext.ext) eNext
    let eBd := rBd.circuit.extends_trans (rBd.circuit.extends_of_logicExtends rMin.ext) eMin
    let eRaw := rRaw.circuit.extends_trans (rRaw.circuit.extends_of_logicExtends rBd.ext) eBd
    let eS1 := rS1.circuit.extends_trans (rS1.circuit.extends_of_logicExtends rRaw.ext) eRaw
    let eS0 := rS0.circuit.extends_trans (rS0.circuit.extends_of_logicExtends rS1.ext) eS1
    let eArgsL := rArgsL.circuit.extends_trans (rArgsL.circuit.extends_of_logicExtends eZL)
      (rZL.circuit.extends_trans (rZL.circuit.extends_of_logicExtends rPrevL.ext)
        (rPrevL.circuit.extends_trans (rPrevL.circuit.extends_of_logicExtends rZero.ext)
          (rZero.circuit.extends_trans (rZero.circuit.extends_of_logicExtends rS0.ext) eS0)))
    let rXL := compileTerm QCircuit.empty m env x
    let rYsL := compileTermFam rXL.circuit stepYs
    let eXL := rXL.circuit.extends_trans rYsL.ext eArgsL
    let hCurEq := shiftRightWires_zero (rArgsL.wires 0) rZL.wire
    let eXU := rXU.circuit.extends_trans rTHU.ext eTHU
    let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
    let MArgs := mArgsP.eval M
    let hMx := lrn_mArgs_x_le hM x ys
    let hMYs := lrn_mArgs_ys_le hM x ys
    let hML := lrn_mArgs_cases_le hMx hMYs
    let lOut := (lenPoly base).max (lenPoly bound); let lIn := PolyBound.id.max lOut; let MStep := lIn.eval MArgs
    let hWbaLLe : WbaL ≤ lOut.eval MArgs := peval_fout_maxL base bound hMYs
    let hWbdLLe : WbdL ≤ lOut.eval MArgs := peval_fout_maxR base bound hML
    let hWoutLLe : WoutL ≤ lOut.eval MArgs := Nat.max_le.mpr ⟨hWbaLLe, hWbdLLe⟩
    let wsH : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases (halfTerm x) ys i)
    let hMH := lrn_mArgs_cases_le hMx hMYs
    let hWbdHLe : funcOutWidth bound wsH ≤ lOut.eval MArgs := peval_fout_maxR base bound hMH
    let hTHLe : termWidth m tHalf ≤ lOut.eval MArgs := Nat.max_le.mpr ⟨hWbaLLe, hWbdHLe⟩
    let hMStepL := lrn_mStep_cons_le lOut rfl hMx hWoutLLe hMYs
    let hMStepU := lrnRaw_hMStepU lOut rfl hMx hTHLe hMYs
    let lit0 := if par then QForm.fvar (bR + curBit0) else QForm.neg (.fvar (bR + curBit0))
    let Γ0 := lit0 :: Γ
    let EX := bvEqList (circuitBitVec bR rXL.wires) (circuitBitVec bR rXU.wires)
    let EPrev := bvEqList (circuitBitVec bR rPrevL.wires) (circuitBitVec bR rTHU.wires)
    let EYs := famEqList bR bR rYsL.wires rYsU.wires
    let Γ1 := EX ++ Γ0
    let Γ2 := EPrev ++ Γ1
    let Γ3 := EYs ++ Γ2
    let WRaw := Nat.max Ws0L Ws1L
    let WsFnU := funcOutWidth stepFn (fun i => termWidth m (Fin.cases x (Fin.cases tHalf ys) i))
    let hConsEq := lrnRaw_hConsEq (x := x) (ys := ys) (tHalf := tHalf) (bR := bR) (cU := cU)
      hCurEq rPrevL.wires (fun j => rArgsL.wires j.succ) rfl Γ0
    let KOut := Nat.max WRaw WsFnU
    let dLeaf := dCont.weakenSubLPolyBase (Γ₂ := Γ3) (K := KOut) (Q := KOut * 7)
      (fun _ h => lrn_mem_append3_cons h)
      (lrnRaw_len_append3 EYs EPrev EX lit0 Γ)
      (lrnRaw_qSz_append3 EYs EPrev EX lit0 Γ)
      (Nat.le_of_eq (accumList_length _ _))
      (lrn_qSize_bvBitEq_le bR bR rfl rfl)
    let hDef3 : ∀ φ ∈ circuitDefList cTot bR, φ ∈ Γ3 :=
      fun φ hφ => lrn_mem_append3_cons (hDefR φ hφ)
    let hLit3 : lit0 ∈ Γ3 :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
    let dBranch := lrnRaw_dBranch step0 step1 curW rPrevL.wires (fun j => rArgsL.wires j.succ)
      _ _ hBit0 _ rArgsU hMStepL hMStepU BCont hDef3 hConsEq par eRaw eS0 eS1 eOutU hLit3 dLeaf
    let KYs := sumFinVec (fun j => Nat.max (termWidth m (ys j)) (termWidth m (ys j)))
    let hDR1 : ∀ φ ∈ circuitDefList cTot bR, φ ∈ lit0 :: Γ := fun _ h => List.mem_cons_of_mem _ (hDefR _ h)
    let d3 := g0StarB_seq_ctx (K₁ := KYs) (Q₁ := 7 * KYs)
      (Nat.le_of_eq (famEqList_length bR bR rYsL.wires rYsU.wires))
      (qListSize_famEqList_le bR bR rYsL.wires rYsU.wires)
      (fun B dB => g0StarB_compileTermFam_congr stepYs stepYs eArgsL eArgsU
        (fun j => (termCongrPoly (ys j)).eval M) B
        (fun j _ _ ex₁ ex₂ {Γ'} B' hSub dB' =>
          let hD' := fun φ hφ => hSub φ (List.mem_append_right _ (List.mem_append_right _ (hDR1 φ hφ)))
          g0StarB_compileTerm_sameEnv_congr (ys j) env hA M hM ex₁ ex₂ B' hD' hD' dB')
        dB)
      dBranch
    let d2 := g0StarB_seq_bvEq
      (bitVecAtom_circuitBitVec bR rPrevL.wires) (bitVecAtom_circuitBitVec bR rTHU.wires)
      (fun B dB => g0StarB_lrnPrev_eq_halfTerm env hA M hM base step0 step1 bound x ys
        hWx hdPrevL eL eTHU B (fun φ hφ => List.mem_append_right _ (hDR1 φ hφ)) dB)
      d3
    let d1 := g0StarB_seq_bvEq
      (bitVecAtom_circuitBitVec bR rXL.wires) (bitVecAtom_circuitBitVec bR rXU.wires)
      (fun B dB => g0StarB_compileTerm_sameEnv_congr x env hA M hM eXL eXU B hDR1 hDR1 dB)
      d2
    let dPar := g0StarB_extract_par_lsb par env hA M hM x hWx h0Lt eXL hDefP hDefR hLitP (Δ := Δ)
    let dAll := g0StarB_cut_single_cont lit0 2 (lrnRaw_hLitQF par (bR + curBit0))
      (lrnRaw_hLitSz par (bR + curBit0)) dPar d1
    let lInM := lIn.comp mArgsP
    let lRawP := (((lenPoly step0).max (lenPoly step1)).comp lInM).add (PolyBound.const 2)
    let WsFnL := funcOutWidth stepFn
      (consBounds (wsL 0) (consBounds WoutL (fun i => wsL i.succ)))
    let hMStepLe := PolyBound.le_eval_comp lIn mArgsP M
    let hWs0Le := peval_fout_compL step0 step1 hMStepL hMStepLe
    let hWs1Le := peval_fout_compR step0 step1 hMStepL hMStepLe
    let hWRawLe := Nat.le_trans (Nat.max_le.mpr ⟨hWs0Le, hWs1Le⟩)
      (Nat.le_trans (Nat.le_add_right _ _) (PolyBound.le_eval_add _ (PolyBound.const 2) M))
    let hWsFnLLe := lrnRaw_wsFnL_le par rfl rfl
    let hWsFnULe : WsFnU ≤ lRawP.eval M :=
      Nat.le_trans (by
        dsimp only [WsFnU, stepFn]; cases par
        · exact peval_fout_compL step0 step1 hMStepU hMStepLe
        · exact peval_fout_compR step0 step1 hMStepU hMStepLe)
        (Nat.le_trans (Nat.le_add_right _ _) (PolyBound.le_eval_add _ (PolyBound.const 2) M))
    let hPStepLe := Nat.le_trans ((funcCongrPoly stepFn).eval_mono hMStepLe) (PolyBound.le_eval_comp _ _ M)
    let hPYs := lrn_sumCongr_le ys M; let hKYs := lrn_sumBit_le hM ys
    let hWxP := Nat.le_trans (termWidth_le_poly m x) ((termBitPoly x).eval_mono hM)
    let hOutComp := PolyBound.le_eval_comp lOut mArgsP M
    let pArgsP := ((termCongrPoly x).add (lrnPrevHalfPoly base step0 step1 bound x ys)).add
      (sumPolyFin (fun j => termCongrPoly (ys j)))
    let wArgsP := (((termBitPoly x).add (lOut.comp mArgsP)).add
      (sumPolyFin (fun j => termBitPoly (ys j)))).add lRawP
    let pStepP := (funcCongrPoly stepFn).comp lInM
    let hp2 := peval_add3 (a := termCongrPoly x) (b := lrnPrevHalfPoly base step0 step1 bound x ys)
      (c := sumPolyFin (fun j => termCongrPoly (ys j))) (M := M)
    let hw3 := Nat.le_trans (Nat.add_le_add_right
      (peval_add3 (a := termBitPoly x) (b := lOut.comp mArgsP)
        (c := sumPolyFin (fun j => termBitPoly (ys j))) (M := M)) _) (PolyBound.le_eval_add _ lRawP M)
    let ha2 := peval_add3 (a := extractParPoly x) (b := pArgsP) (c := pStepP) (M := M)
    let ha3 := PolyBound.le_eval_add (((extractParPoly x).add pArgsP).add pStepP)
      ((PolyBound.const 20000).mul wArgsP) M
    let h20k := Nat.mul_le_mul (Nat.le_succ 20000) (Nat.le_trans (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add hWxP (Nat.max_le.mpr ⟨Nat.le_trans hWoutLLe hOutComp, Nat.le_trans hTHLe hOutComp⟩))
      hKYs) (Nat.max_le.mpr ⟨hWRawLe, Nat.max_le.mpr ⟨Nat.le_trans hWsFnLLe hWRawLe, hWsFnULe⟩⟩)) hw3)
    let hOutGe := Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.add_le_add
      (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left hPYs _) hp2) _)
        hPStepLe) ha2) (Nat.le_trans h20k (peval_mul_const 20000 wArgsP M))) ha3) (Nat.le_succ 100000))
      (peval_add_const _ 100000 M)
    dAll.mono (Nat.add_le_add_left (polyCost_mono (lrnRawUTerm_arith ((extractParPoly x).eval M)
      ((termCongrPoly x).eval M) ((lrnPrevHalfPoly base step0 step1 bound x ys).eval M)
      (sumFinVec (fun j => (termCongrPoly (ys j)).eval M)) ((funcCongrPoly stepFn).eval MStep)
      (termWidth m x) (Nat.max WoutL (termWidth m tHalf)) KYs (Nat.max WRaw (Nat.max WsFnL WsFnU))
      WRaw WsFnL WsFnU KOut ((lrnRawUTermPoly par base step0 step1 bound x ys).eval M)
      (Nat.le_max_left _ _) hWsFnLLe (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩)
      hOutGe) Γ Δ) BCont)
/-- Polynomial `pBody` envelope for `g1StarB_pv1Eq_lrnStep`. -/
def lrnStepBodyPoly (par : Bool) {ctx k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) : PolyBound :=
  let stepFn := if par then step1 else step0
  let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
  let uTerm := PV1Term.app stepFn (Fin.cases x (Fin.cases tHalf ys))
  let vTerm := PV1Term.app bound (Fin.cases x ys)
  let mArgs := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let lOut := ((lenPoly base).max (lenPoly bound)).comp mArgs
  let lInM := (PolyBound.id.max ((lenPoly base).max (lenPoly bound))).comp mArgs
  let lRaw := ((lenPoly step0).max (lenPoly step1)).comp lInM
  let wCap := (((PolyBound.const 2).mul lOut).add lRaw).add (PolyBound.const 6)
  let pMin := ((lrnRawUTermPoly par base step0 step1 bound x ys).add
    (lrnBoundVTermPoly bound x ys)).add (minTermBridgePoly uTerm vTerm wCap)
  (((notIsZeroFromEqZeroPoly x).add pMin).add ((PolyBound.const 30000).mul wCap)).add
    (PolyBound.const 100000)

private theorem lrnStepBody_lin {PNz PU PV PBr Out : Nat} (A0 A1 B0 B1 B2 B3 E F G : Nat)
    (h1 : A0 + A1 ≤ E + 10500) (h2 : B0 + B1 + B2 + B3 ≤ F) (h3 : E + F ≤ G)
    (h4 : PNz + (PU + PV + PBr) + G + 100000 ≤ Out) :
    PNz + ((32 + B2 + B3) + ((A0 + 10500) + (PU + PV + PBr) + B0 + A1 + B1 + 4500)) + 2 + 6 ≤ Out := by
  have hs : PNz + ((32 + B2 + B3) + ((A0 + 10500) + (PU + PV + PBr) + B0 + A1 + B1 + 4500)) + 2 + 6 =
      (PNz + (PU + PV + PBr)) + ((A0 + A1) + (B0 + B1 + B2 + B3)) + 15040 := by ac_rfl
  have h12 : (A0 + A1) + (B0 + B1 + B2 + B3) ≤ G + 10500 :=
    Nat.le_trans (Nat.add_le_add h1 h2) (by rw [Nat.add_right_comm]; exact Nat.add_le_add_right h3 10500)
  have hA := Nat.add_le_add_right (Nat.add_le_add_left h12 (PNz + (PU + PV + PBr))) 15040
  rw [Nat.add_assoc (PNz + (PU + PV + PBr)) (G + 10500) 15040, Nat.add_assoc G 10500 15040,
    ← Nat.add_assoc (PNz + (PU + PV + PBr)) G (10500 + 15040)] at hA
  rw [hs]; exact Nat.le_trans (Nat.le_trans hA (Nat.add_le_add_left (baLe rfl) _)) h4

/-- Pure `Nat` budget helper for `g1StarB_pv1Eq_lrnStep` (zero circuits in scope). -/
theorem lrnStepBody_arith (PNz PU PV PBr Wout KW WC Out : Nat)
    (hWout : Wout ≤ WC) (hKW : KW ≤ WC)
    (hOut : PNz + (PU + PV + PBr) + 30000 * WC + 100000 ≤ Out) :
    PNz + ((32 + KW + KW * 7) +
      (((Wout + 1) * 10500 + 10500) + (PU + PV + PBr) +
        KW * 4320 + 16 * Nat.max Wout Wout + 16 * KW + 4500)) + 2 + 6 ≤ Out := by
  have hm : Nat.max Wout Wout = Wout := Nat.max_self Wout
  have h105 : (Wout + 1) * 10500 + 16 * Wout ≤ WC * 10516 + 10500 := by
    have hc0 : (10500 : Nat) + 16 = 10516 := rfl
    have hW1 := Nat.mul_le_mul_right 10516 hWout
    have hEq : (Wout + 1) * 10500 + 16 * Wout = Wout * 10516 + 10500 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 16 Wout, Nat.add_right_comm, ← Nat.mul_add Wout 10500 16, hc0]
    rw [hEq]; exact Nat.add_le_add_right hW1 10500
  have h43 : KW * 4320 + 16 * KW + KW + KW * 7 ≤ WC * 4344 := by
    have hc1 : (4320 : Nat) + 16 + 1 + 7 = 4344 := rfl
    have hKW1 : KW = KW * 1 := (Nat.mul_one KW).symm
    have hK1 := Nat.mul_le_mul_right 4344 hKW
    have hEq : KW * 4320 + 16 * KW + KW + KW * 7 = KW * 4344 := by
      rw [Nat.mul_comm 16 KW]; nth_rw 3 [hKW1]
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hc1]
    rw [hEq]; exact hK1
  have h30 : WC * 10516 + WC * 4344 ≤ 30000 * WC := by
    have h1 : WC * (10516 + 4344) ≤ WC * 30000 := Nat.mul_le_mul_left WC (baLe rfl)
    rw [Nat.mul_add] at h1; rw [Nat.mul_comm 30000 WC]; exact h1
  rw [hm]
  exact lrnStepBody_lin ((Wout + 1) * 10500) (16 * Wout) (KW * 4320) (16 * KW) KW (KW * 7)
    (WC * 10516) (WC * 4344) (30000 * WC) h105 h43 h30 hOut

private theorem lrnStep_eNext {cBase cTot : QCircuit} {W : Nat} (a : CWireVec cBase W)
    {b : CWireVec cBase W} (h : a = b) (ha : a.circuit.Extends cTot) : b.circuit.Extends cTot := h ▸ ha

private def g1StarB_pv1Eq_lrnStep_body (par : Bool) {ctx k : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (d' : Nat) (hWx : termWidth m x = d' + 1)
    (bZ bP bR : Nat) {Γ' Δ' : List QForm} (B' : Nat)
    (hLitZ : .neg (.fvar (bZ + (compileEqCircuit m env x zeroTerm).2)) ∈ Γ')
    (hLitP : (if par then .neg (.fvar (bP + (compileEqCircuit m env x (s0Term (halfTerm x))).2))
      else .fvar (bP + (compileEqCircuit m env x (s0Term (halfTerm x))).2)) ∈ Γ')
    (hDefZ : ∀ φ ∈ circuitDefList (compileEqCircuit m env x zeroTerm).1 bZ, φ ∈ Γ')
    (hDefP : ∀ φ ∈ circuitDefList (compileEqCircuit m env x (s0Term (halfTerm x))).1 bP, φ ∈ Γ')
    (hDefR : ∀ φ ∈ circuitDefList (compileEqCircuit m env
      (PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys))
      (minTerm (.app (if par then step1 else step0) (Fin.cases x (Fin.cases
        (PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
        (.app bound (Fin.cases x ys)))).1 bR, φ ∈ Γ')
    (dB : GStarBounded 0
      (bvEqList (circuitBitVec bR (compileTerm QCircuit.empty m env
          (PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys))).wires)
        (circuitBitVec bR (compileTerm (compileTerm QCircuit.empty m env
          (PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys))).circuit m env
          (minTerm (.app (if par then step1 else step0) (Fin.cases x (Fin.cases
            (PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)) ys)))
            (.app bound (Fin.cases x ys)))).wires) ++ Γ')
      Δ' B') :
    GStarBounded 0 Γ' Δ' (B' + polyCost ((lrnStepBodyPoly par base step0 step1 bound x ys).eval M) Γ' Δ') :=
  let stepFn := if par then step1 else step0
  let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
  let tL := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)
  let uTerm := PV1Term.app stepFn (Fin.cases x (Fin.cases tHalf ys))
  let vTerm := PV1Term.app bound (Fin.cases x ys)
  let tR := minTerm uTerm vTerm
  let cTotR := (compileEqCircuit m env tL tR).1
  let e₁R := (compileEqCircuit_parts_ext m env tL tR).1
  let e₂R := (compileEqCircuit_parts_ext m env tL tR).2
  let stepArgs := fun (i : Fin (k + 1)) (c' : QCircuit) => compileTerm c' m env (Fin.cases x ys i)
  let rArgs := compileTermFam QCircuit.empty stepArgs
  let ws : Fin (k + 1) → Nat := fun i => termWidth m (Fin.cases x ys i)
  let hWsEq : consBounds (ws 0) (fun i => ws i.succ) = ws := fin_cases_consBounds ws
  let Wba := funcOutWidth base (fun i => ws i.succ)
  let Wbd := funcOutWidth bound ws
  let WbdEq : funcOutWidth bound (consBounds (ws 0) (fun i => ws i.succ)) = Wbd :=
    congrArg (funcOutWidth bound) hWsEq
  let Wout := Nat.max Wba Wbd
  let rBase := compileFuncCore base rArgs.circuit (fun i => rArgs.wires i.succ) (fun i => rArgs.lt i.succ)
  let h1 := rArgs.circuit.size_le_of_extends (rArgs.circuit.extends_of_logicExtends rBase.ext)
  let rZ := addConstFalse rBase.circuit
  let h2 := rBase.circuit.size_le_of_extends (rBase.circuit.extends_of_logicExtends rZ.ext)
  let eZ := rArgs.circuit.logicExtends_trans rBase.ext rZ.ext
  let basePad := padWireVec Wout rBase.wires rZ.wire
  let hBasePad := padWireVec_lt Wout (fun j => Nat.lt_of_lt_of_le (rBase.lt j) h2) rZ.lt
  let hxZ : ∀ j, rArgs.wires 0 j < rZ.circuit.size :=
    fun j => Nat.lt_of_lt_of_le (rArgs.lt 0 j) (Nat.le_trans h1 h2)
  let mkStep := fun (f : PV1Func false (k + 2)) (c' : QCircuit) (curW : Fin (ws 0) → Nat)
      (prevW : Fin Wout → Nat) (he : rZ.circuit.LogicExtends c')
      (hc : ∀ j, curW j < c'.size) (hp : ∀ j, prevW j < c'.size) =>
    let hSz := rArgs.circuit.size_le_of_extends
      (rArgs.circuit.extends_of_logicExtends (rArgs.circuit.logicExtends_trans eZ he))
    compileFuncCore f c' (consWires curW (consWires prevW (fun i => rArgs.wires i.succ)))
      (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (rArgs.lt i.succ j) hSz)))
  let step0Fn := mkStep step0
  let step1Fn := mkStep step1
  let boundFn := fun (c' : QCircuit) (curW : Fin (ws 0) → Nat)
      (he : rZ.circuit.LogicExtends c') (hc : ∀ j, curW j < c'.size) =>
    let hSz := rArgs.circuit.size_le_of_extends
      (rArgs.circuit.extends_of_logicExtends (rArgs.circuit.logicExtends_trans eZ he))
    let rB := compileFuncCore bound c' (consWires curW (fun i => rArgs.wires i.succ))
      (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (rArgs.lt i.succ j) hSz))
    (⟨rB.circuit, fun j => rB.wires ⟨j.val, lrn_boundFn_idx_lt WbdEq j⟩,
      rB.ext, fun _ => rB.lt _⟩ : CWireVec c' Wbd)
  let hdPrev : d' ≤ ws 0 := lrn_d_le_ws0 hWx
  let h0Lt : 0 < ws 0 := lrn_pos_ws0 hWx
  let rPrev := compileLRNLoop rZ.circuit (rArgs.wires 0) rZ.wire hxZ rZ.lt
    step0Fn step1Fn boundFn (Nat.le_max_right Wba Wbd) basePad hBasePad d' hdPrev
  let rEnd := compileLRNLoop rZ.circuit (rArgs.wires 0) rZ.wire hxZ rZ.lt
    step0Fn step1Fn boundFn (Nat.le_max_right Wba Wbd) basePad hBasePad (ws 0) (Nat.le_refl _)
  let hLast := compileLRNLoop_last_eq rZ.circuit (rArgs.wires 0) rZ.wire hxZ rZ.lt
    step0Fn step1Fn boundFn (Nat.le_max_right Wba Wbd) basePad hBasePad d' hWx hdPrev h0Lt
  let h1S := rZ.circuit.size_le_of_extends (rZ.circuit.extends_of_logicExtends rPrev.ext)
  let curW : Fin (ws 0) → Nat := shiftRightWires 0 (rArgs.wires 0) rZ.wire
  let hcur1 : ∀ j, curW j < rPrev.circuit.size :=
    fun j => Nat.lt_of_lt_of_le (shiftRightWires_lt 0 hxZ rZ.lt j) h1S
  let rZero := addIsZero rPrev.circuit curW hcur1
  let h2S := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rZero.ext)
  let eZS := rZ.circuit.logicExtends_trans rPrev.ext rZero.ext
  let rS0 := step0Fn rZero.circuit curW rPrev.wires eZS
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) h2S) (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) h2S)
  let h3S := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
  let eS0S := rZ.circuit.logicExtends_trans eZS rS0.ext
  let rS1 := step1Fn rS0.circuit curW rPrev.wires eS0S
    (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2S h3S))
    (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2S h3S))
  let h4S := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
  let eS1S := rZ.circuit.logicExtends_trans eS0S rS1.ext
  let curBit0 := rArgs.wires 0 ⟨0, h0Lt⟩
  let hBit0 : curBit0 < rS1.circuit.size :=
    Nat.lt_of_lt_of_le (hxZ ⟨0, h0Lt⟩)
      (Nat.le_trans h1S (Nat.le_trans h2S (Nat.le_trans h3S h4S)))
  let Ws0 := funcOutWidth step0 (consBounds (ws 0) (consBounds Wout (fun i => ws i.succ)))
  let Ws1 := funcOutWidth step1 (consBounds (ws 0) (consBounds Wout (fun i => ws i.succ)))
  let rRaw := addBvIte rS1.circuit (Nat.max Ws0 Ws1) curBit0 rS1.wires rS0.wires hBit0
    rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4S)
  let h24S := Nat.le_trans h2S (Nat.le_trans h3S h4S)
  let h5S := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
  let eRawS := rZ.circuit.logicExtends_trans eS1S rRaw.ext
  let h25S := Nat.le_trans h24S h5S
  let rBd := boundFn rRaw.circuit curW eRawS (fun j => Nat.lt_of_lt_of_le (hcur1 j) h25S)
  let h6S := rRaw.circuit.size_le_of_extends (rRaw.circuit.extends_of_logicExtends rBd.ext)
  let rMin := addBvMin rBd.circuit Wout rRaw.wires rBd.wires
    (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6S) rBd.lt
  let h7S := rBd.circuit.size_le_of_extends (rBd.circuit.extends_of_logicExtends rMin.ext)
  let h37S := Nat.le_trans h3S (Nat.le_trans h4S (Nat.le_trans h5S (Nat.le_trans h6S h7S)))
  let rNext := addBvIte rMin.circuit Wout rZero.wire rPrev.wires rMin.wires
    (Nat.lt_of_lt_of_le rZero.lt h37S) (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2S h37S)) rMin.lt
  let eNext := lrnStep_eNext rEnd hLast e₁R
  let eMin := rMin.circuit.extends_trans (rMin.circuit.extends_of_logicExtends rNext.ext) eNext
  let eBd := rBd.circuit.extends_trans (rBd.circuit.extends_of_logicExtends rMin.ext) eMin
  let eRaw := rRaw.circuit.extends_trans (rRaw.circuit.extends_of_logicExtends rBd.ext) eBd
  let eS1 := rS1.circuit.extends_trans (rS1.circuit.extends_of_logicExtends rRaw.ext) eRaw
  let eS0 := rS0.circuit.extends_trans (rS0.circuit.extends_of_logicExtends rS1.ext) eS1
  let eZero := rZero.circuit.extends_trans (rZero.circuit.extends_of_logicExtends rS0.ext) eS0
  let eArgs := rArgs.circuit.extends_trans (rArgs.circuit.extends_of_logicExtends eZ)
    (rZ.circuit.extends_trans (rZ.circuit.extends_of_logicExtends rPrev.ext)
      (rPrev.circuit.extends_trans (rPrev.circuit.extends_of_logicExtends rZero.ext) eZero))
  let rXL := compileTerm QCircuit.empty m env x
  let rYsL := compileTermFam rXL.circuit (fun j c' => compileTerm c' m env (ys j))
  let eXL := rXL.circuit.extends_trans rYsL.ext eArgs
  let hCurEq0 := shiftRightWires_zero (rArgs.wires 0) rZ.wire
  let mArgsP := (termBitPoly x).max (maxPolyFin (fun j => termBitPoly (ys j)))
  let lOutP := (lenPoly base).max (lenPoly bound)
  let lOutM := lOutP.comp mArgsP
  let lInM := (PolyBound.id.max lOutP).comp mArgsP
  let lRawM := ((lenPoly step0).max (lenPoly step1)).comp lInM
  let wCap := (((PolyBound.const 2).mul lOutM).add lRawM).add (PolyBound.const 6)
  let MArgs := mArgsP.eval M; let lInP := PolyBound.id.max lOutP
  let hMx := lrn_mArgs_x_le hM x ys; let hMYs := lrn_mArgs_ys_le hM x ys
  let hML := lrn_mArgs_cases_le hMx hMYs
  let hWbaLLe : Wba ≤ lOutM.eval M := peval_fout_compL base bound hMYs (Nat.le_refl _)
  let hWbdLLe : Wbd ≤ lOutM.eval M := peval_fout_compR base bound hML (Nat.le_refl _)
  let hWoutLLe := Nat.max_le.mpr ⟨hWbaLLe, hWbdLLe⟩
  let hMStepL : maxBitBound (consBounds (ws 0) (consBounds Wout (fun i => ws i.succ))) ≤ lInM.eval M := by
    rw [maxBitBound_consBounds, maxBitBound_consBounds]
    have hId : MArgs ≤ lInM.eval M := Nat.le_trans lrn_mArgs_le_step (PolyBound.le_eval_comp lInP mArgsP M)
    have hOutIn : Wout ≤ lInM.eval M :=
      Nat.le_trans (Nat.max_le.mpr ⟨peval_fout_maxL base bound hMYs, peval_fout_maxR base bound hML⟩)
        (Nat.le_trans (PolyBound.le_eval_max_right PolyBound.id lOutP _) (PolyBound.le_eval_comp lInP mArgsP M))
    exact Nat.max_le.mpr ⟨Nat.le_trans hMx hId, Nat.max_le.mpr ⟨hOutIn, Nat.le_trans hMYs hId⟩⟩
  let hWRawLe : Nat.max Ws0 Ws1 ≤ lRawM.eval M := Nat.max_le.mpr
    ⟨peval_fout_compL step0 step1 hMStepL (Nat.le_refl _),
     peval_fout_compR step0 step1 hMStepL (Nat.le_refl _)⟩
  let hwSum : (2 + 1) * lOutM.eval M + lRawM.eval M + (6 + 1) ≤ wCap.eval M := by
    have hw := peval_add3 (a := (PolyBound.const 2).mul lOutM) (b := lRawM) (c := PolyBound.const 6) (M := M)
    dsimp only [wCap]; simp only [PolyBound.eval_mul, PolyBound.eval_const] at hw; omega
  let hWCap : Wout + Nat.max Ws0 Ws1 + Wbd ≤ wCap.eval M :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add hWoutLLe hWRawLe) hWbdLLe) (Nat.le_trans
      (by have := Nat.le_mul_of_pos_left (lOutM.eval M) (Nat.succ_pos 2)
          clear hwSum hWRawLe hWoutLLe hWbdLLe hWbaLLe; omega :
        lOutM.eval M + lRawM.eval M + lOutM.eval M ≤ (2 + 1) * lOutM.eval M + lRawM.eval M + (6 + 1)) hwSum)
  let hWtR : termWidth m tR ≤ wCap.eval M := by
    have hmU : termWidth m uTerm ≤ lRawM.eval M := by
      let wsU : Fin (k + 2) → Nat := fun i => termWidth m (Fin.cases x (Fin.cases tHalf ys) i)
      have hTH : termWidth m tHalf ≤ lOutP.eval MArgs := Nat.max_le.mpr
        ⟨peval_fout_maxL base bound hMYs, peval_fout_maxR base bound (lrn_mArgs_cases_le hMx hMYs)⟩
      have hMStepU : maxBitBound wsU ≤ lInM.eval M := by
        change maxBitBound (fun i => termWidth m (Fin.cases x (Fin.cases tHalf ys) i)) ≤ lInM.eval M
        rw [lrnRaw_hWsU x tHalf ys, maxBitBound_consBounds, maxBitBound_consBounds]
        have hId : MArgs ≤ lInM.eval M := Nat.le_trans lrn_mArgs_le_step (PolyBound.le_eval_comp lInP mArgsP M)
        have hTHIn : termWidth m tHalf ≤ lInM.eval M := Nat.le_trans hTH
          (Nat.le_trans (PolyBound.le_eval_max_right PolyBound.id lOutP _) (PolyBound.le_eval_comp lInP mArgsP M))
        exact Nat.max_le.mpr ⟨Nat.le_trans hMx hId, Nat.max_le.mpr ⟨hTHIn, Nat.le_trans hMYs hId⟩⟩
      dsimp only [uTerm, stepFn, termWidth]; cases par
      · exact peval_fout_compL step0 step1 hMStepU (Nat.le_refl _)
      · exact peval_fout_compR step0 step1 hMStepU (Nat.le_refl _)
    exact Nat.max_le.mpr ⟨Nat.le_trans hmU (by omega), Nat.le_trans hWbdLLe (by
      have := Nat.le_mul_of_pos_left (lOutM.eval M) (by decide : 0 < 2 + 1); omega)⟩
  let hmWout : Nat.max Wout (termWidth m tR) ≤ wCap.eval M :=
    Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hWCap), hWtR⟩
  let nzLit := QForm.neg (.fvar (bR + rZero.wire))
  let dNz := g0StarB_notIsZero_from_eqZero env hA M hM x rfl hCurEq0 eZero eXL
    hDefZ hDefR hLitZ (Δ := Δ')
  let r₂R := compileTerm (compileTerm QCircuit.empty m env tL).circuit m env tR
  let KW := Nat.max Wout (termWidth m tR)
  let dCont' :=
    (dB.castL (congrArg (fun u => bvEqList (circuitBitVec bR u) (circuitBitVec bR r₂R.wires) ++ Γ')
      (congrArg CWireVec.wires hLast))).weakenMidLPoly nzLit (K := KW) (Q := KW * 7)
      (Nat.le_of_eq (accumList_length _ _)) (lrn_qSize_bvBitEq_le bR bR rfl rfl)
  let hDR' {Γ''} (hS : ∀ φ ∈ nzLit :: Γ', φ ∈ Γ'') : ∀ φ ∈ circuitDefList cTotR bR, φ ∈ Γ'' :=
    fun φ hφ => hS φ (List.mem_cons_of_mem _ (hDefR φ hφ))
  let dIte := (g0StarB_chain_bvEq
    (bitVecAtom_circuitBitVec bR rNext.wires)
    (bitVecAtom_circuitBitVec bR rMin.wires)
    (bitVecAtom_circuitBitVec bR r₂R.wires)
    (fun {_} B1 hSub1 dB1 =>
      g0StarB_addBvIte_false (Nat.le_refl Wout) eNext B1 (hDR' hSub1) (hSub1 _ List.mem_cons_self) dB1)
    (fun {_} B2 hSub2 dB2 =>
      g0StarB_addBvMin_eq_minTerm (cStartR := (compileTerm QCircuit.empty m env tL).circuit)
        env hA M hM uTerm vTerm wCap
        (Nat.le_max_right Wba Wbd) hWCap eMin e₂R
        ((lrnRawUTermPoly par base step0 step1 bound x ys).eval M)
        ((lrnBoundVTermPoly bound x ys).eval M) B2 (hDR' hSub2)
        (fun _cU exU {_} BU hSubU dBU =>
          g0StarB_lrnRaw_eq_uTerm par env hA M hM base step0 step1 bound x ys
            hWx hdPrev h0Lt e₁R exU BU
            (fun φ hφ => hSubU φ (hSub2 φ (List.mem_cons_of_mem _ (hDefP φ hφ))))
            (hDR' (fun φ hφ => hSubU φ (hSub2 φ hφ)))
            (hSubU _ (hSub2 _ (List.mem_cons_of_mem _ hLitP))) dBU)
        (fun _cV exV {_} BV hSubV dBV =>
          g0StarB_lrnBound_eq_vTerm env hA M hM bound x ys
            hCurEq0 rfl
            (hcur := fun j => Nat.lt_of_lt_of_le (hcur1 j) h25S)
            (hrest := fun i j => Nat.lt_of_lt_of_le (rArgs.lt i.succ j)
              (rArgs.circuit.size_le_of_extends
                (rArgs.circuit.extends_of_logicExtends (rArgs.circuit.logicExtends_trans eZ eRawS))))
            eArgs eBd exV BV (hDR' (fun φ hφ => hSubV φ (hSub2 φ hφ))) dBV)
        dB2)
    dCont').mono
    ((Nat.add_assoc B' _ _).le.trans
      (Nat.add_le_add_left (polyCost_add_self (nzLit :: Γ') Δ') B'))
  let dCut := g0StarB_cut_single_cont nzLit 2 rfl (Nat.le_refl 2) dNz dIte
  let hWLe := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hWCap)
  let pMin := ((lrnRawUTermPoly par base step0 step1 bound x ys).add
    (lrnBoundVTermPoly bound x ys)).add (minTermBridgePoly uTerm vTerm wCap)
  let hp := peval_add3 (a := lrnRawUTermPoly par base step0 step1 bound x ys)
    (b := lrnBoundVTermPoly bound x ys) (c := minTermBridgePoly uTerm vTerm wCap) (M := M)
  let ha1 := PolyBound.le_eval_add (notIsZeroFromEqZeroPoly x) pMin M
  let ha2 := PolyBound.le_eval_add ((notIsZeroFromEqZeroPoly x).add pMin) ((PolyBound.const 30000).mul wCap) M
  let hOutGe := Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.add_le_add
    (Nat.le_trans (Nat.add_le_add_left hp _) ha1)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ 30000)) (peval_mul_const 30000 wCap M))) ha2)
    (Nat.le_succ 100000)) (peval_add_const _ 100000 M)
  dCut.mono (Nat.add_le_add_left (polyCost_mono (lrnStepBody_arith ((notIsZeroFromEqZeroPoly x).eval M)
    ((lrnRawUTermPoly par base step0 step1 bound x ys).eval M) ((lrnBoundVTermPoly bound x ys).eval M)
    ((minTermBridgePoly uTerm vTerm wCap).eval M) Wout KW (wCap.eval M)
    ((lrnStepBodyPoly par base step0 step1 bound x ys).eval M) hWLe hmWout hOutGe) Γ' Δ') B')

/-- Uniform parity-indexed `G_1^*` derivation of `PV1EqAx.lrnStepEven` (`par = false`) and
`PV1EqAx.lrnStepOdd` (`par = true`). -/
def g1StarB_pv1Eq_lrnStep (par : Bool) {ctx k : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (Γ Δ : List QForm) :
    let stepFn := if par then step1 else step0
    let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
    let tL := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)
    let tR := minTerm (.app stepFn (Fin.cases x (Fin.cases tHalf ys))) (.app bound (Fin.cases x ys))
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.conj (.neg (.eq x zeroTerm)) (parForm par x)) (.eq tL tR)) :: Δ)
      (polyCost
        ((impConjParEqPoly (lrnStepBodyPoly par base step0 step1 bound x ys) x tL tR).eval M)
        Γ Δ) := by
  intro stepFn tHalf tL tR
  dsimp only [stepFn, tHalf, tL, tR]
  exact g1StarB_proveImpConjNegEqParEqR par env hA hM x _ _
    (lrnStepBodyPoly par base step0 step1 bound x ys) Γ Δ
    (g1StarB_pv1Eq_lrnStep_body par env hA hM base step0 step1 bound x ys)

/-- `G_1^*` derivation of `PV1EqAx.lrnStepEven`. -/
def g1StarB_pv1Eq_lrnStepEven {ctx k : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (Γ Δ : List QForm) :
    let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
    let tL := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)
    let tR := minTerm (.app step0 (Fin.cases x (Fin.cases tHalf ys))) (.app bound (Fin.cases x ys))
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.conj (.neg (.eq x zeroTerm)) (.eq x (s0Term (halfTerm x)))) (.eq tL tR)) :: Δ)
      (polyCost
        ((impConjParEqPoly (lrnStepBodyPoly false base step0 step1 bound x ys) x tL tR).eval M)
        Γ Δ) :=
  g1StarB_pv1Eq_lrnStep false env hA hM base step0 step1 bound x ys Γ Δ

/-- `G_1^*` derivation of `PV1EqAx.lrnStepOdd`. -/
def g1StarB_pv1Eq_lrnStepOdd {ctx k : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx)
    (Γ Δ : List QForm) :
    let tHalf := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases (halfTerm x) ys)
    let tL := PV1Term.app (.lrn base step0 step1 bound) (Fin.cases x ys)
    let tR := minTerm (.app step1 (Fin.cases x (Fin.cases tHalf ys))) (.app bound (Fin.cases x ys))
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.impl (.conj (.neg (.eq x zeroTerm)) (.neg (.eq x (s0Term (halfTerm x)))))
          (.eq tL tR)) :: Δ)
      (polyCost
        ((impConjParEqPoly (lrnStepBodyPoly true base step0 step1 bound x ys) x tL tR).eval M)
        Γ Δ) :=
  g1StarB_pv1Eq_lrnStep true env hA hM base step0 step1 bound x ys Γ Δ

/-- Computational `Type` witness for the 14 pure `PV1EqAx false ctx` defining equations, enabling
choice-free structural compilation into `G_1^*`. -/
inductive PV1EqAxData (ctx : Nat) : PV1QFFormula false ctx → Type
  | zeroAx {k : Nat} (args : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx (.eq (.app (.zero k) args) zeroTerm)
  | projAx {k : Nat} (i : Fin k) (args : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx (.eq (.app (.proj i) args) (args i))
  | halfS0 (t : PV1Term false ctx) :
      PV1EqAxData ctx (.eq (halfTerm (s0Term t)) t)
  | halfS1 (t : PV1Term false ctx) :
      PV1EqAxData ctx (.eq (halfTerm (s1Term t)) t)
  | condZero (t e : PV1Term false ctx) :
      PV1EqAxData ctx (.eq (condTerm zeroTerm t e) e)
  | condNz (c t e : PV1Term false ctx) :
      PV1EqAxData ctx (.impl (.neg (.eq c zeroTerm)) (.eq (condTerm c t e) t))
  | eqBTrue (t₁ t₂ : PV1Term false ctx) :
      PV1EqAxData ctx (.impl (.eq t₁ t₂) (.eq (.app .eqB (vec2 t₁ t₂)) oneTerm))
  | eqBFalse (t₁ t₂ : PV1Term false ctx) :
      PV1EqAxData ctx (.impl (.neg (.eq t₁ t₂)) (.eq (.app .eqB (vec2 t₁ t₂)) zeroTerm))
  | leBTrue (t₁ t₂ : PV1Term false ctx) :
      PV1EqAxData ctx (.impl (.le t₁ t₂) (.eq (.app .leB (vec2 t₁ t₂)) oneTerm))
  | leBFalse (t₁ t₂ : PV1Term false ctx) :
      PV1EqAxData ctx (.impl (.neg (.le t₁ t₂)) (.eq (.app .leB (vec2 t₁ t₂)) zeroTerm))
  | compAx {k₀ k : Nat} (g : PV1Func false k₀) (hs : Fin k₀ → PV1Func false k)
      (args : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx (.eq (.app (.comp g hs) args) (.app g (fun j => .app (hs j) args)))
  | lrnBase {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
      (bound : PV1Func false (k + 1)) (ys : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx (.eq (.app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys)) (.app base ys))
  | lrnStepEven {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
      (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx
        (.impl (.conj (.neg (.eq x zeroTerm)) (.eq x (s0Term (halfTerm x))))
          (.eq (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
            (minTerm (.app step0 (Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound)
              (Fin.cases (halfTerm x) ys)) ys)))
              (.app bound (Fin.cases x ys)))))
  | lrnStepOdd {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
      (bound : PV1Func false (k + 1)) (x : PV1Term false ctx) (ys : Fin k → PV1Term false ctx) :
      PV1EqAxData ctx
        (.impl (.conj (.neg (.eq x zeroTerm)) (.neg (.eq x (s0Term (halfTerm x)))))
          (.eq (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
            (minTerm (.app step1 (Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound)
              (Fin.cases (halfTerm x) ys)) ys)))
              (.app bound (Fin.cases x ys)))))

/-- Choice-free `Prop → Nonempty Type` reification of `PV1EqAx false ctx φ`. -/
theorem pv1EqAx_to_nonempty_data {ctx : Nat} {φ : PV1QFFormula false ctx}
    (h : PV1EqAx false ctx φ) : Nonempty (PV1EqAxData ctx φ) := by
  cases h with
  | zeroAx args => exact ⟨.zeroAx args⟩
  | projAx i args => exact ⟨.projAx i args⟩
  | halfS0 t => exact ⟨.halfS0 t⟩
  | halfS1 t => exact ⟨.halfS1 t⟩
  | condZero t e => exact ⟨.condZero t e⟩
  | condNz c t e => exact ⟨.condNz c t e⟩
  | eqBTrue t₁ t₂ => exact ⟨.eqBTrue t₁ t₂⟩
  | eqBFalse t₁ t₂ => exact ⟨.eqBFalse t₁ t₂⟩
  | leBTrue t₁ t₂ => exact ⟨.leBTrue t₁ t₂⟩
  | leBFalse t₁ t₂ => exact ⟨.leBFalse t₁ t₂⟩
  | compAx g hs args => exact ⟨.compAx g hs args⟩
  | lrnBase base step0 step1 bound ys => exact ⟨.lrnBase base step0 step1 bound ys⟩
  | lrnStepEven base step0 step1 bound x ys => exact ⟨.lrnStepEven base step0 step1 bound x ys⟩
  | lrnStepOdd base step0 step1 bound x ys => exact ⟨.lrnStepOdd base step0 step1 bound x ys⟩
  | oracleFDom hb _ _ => nomatch hb
  | oracleGDom hb _ _ => nomatch hb

/-- Uniform `PolyBound` envelope for any `PV1EqAxData` defining equation. -/
def pv1EqAxPoly {ctx : Nat} {φ : PV1QFFormula false ctx} : PV1EqAxData ctx φ → PolyBound
  | .zeroAx args => proveEqPoly (PolyBound.const 0) (.app (.zero _) args) zeroTerm
  | .projAx i args => proveEqPoly (termCongrPoly (args i)) (.app (.proj i) args) (args i)
  | .halfS0 t => proveEqPoly (halfSuccBodyPoly t) (halfTerm (s0Term t)) t
  | .halfS1 t => proveEqPoly (halfSuccBodyPoly t) (halfTerm (s1Term t)) t
  | .condZero t e => proveEqPoly (condZeroBodyPoly t e) (condTerm zeroTerm t e) e
  | .condNz c t e => impAtomEqPoly (condNzBodyPoly c t e) c zeroTerm (condTerm c t e) t
  | .eqBTrue t₁ t₂ => impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .eqB (vec2 t₁ t₂)) oneTerm
  | .eqBFalse t₁ t₂ => impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .eqB (vec2 t₁ t₂)) zeroTerm
  | .leBTrue t₁ t₂ => impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .leB (vec2 t₁ t₂)) oneTerm
  | .leBFalse t₁ t₂ => impAtomEqPoly (binPredAxBodyPoly t₁ t₂) t₁ t₂ (.app .leB (vec2 t₁ t₂)) zeroTerm
  | .compAx g hs args => proveEqPoly (compAxBodyPoly g hs args) (.app (.comp g hs) args)
      (.app g (fun j => .app (hs j) args))
  | .lrnBase base step0 step1 bound ys => proveEqPoly (lrnBaseBodyPoly base step0 step1 bound ys)
      (.app (.lrn base step0 step1 bound) (Fin.cases zeroTerm ys)) (.app base ys)
  | .lrnStepEven base step0 step1 bound x ys =>
      impConjParEqPoly (lrnStepBodyPoly false base step0 step1 bound x ys) x
        (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
        (minTerm (.app step0 (Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound)
          (Fin.cases (halfTerm x) ys)) ys))) (.app bound (Fin.cases x ys)))
  | .lrnStepOdd base step0 step1 bound x ys =>
      impConjParEqPoly (lrnStepBodyPoly true base step0 step1 bound x ys) x
        (.app (.lrn base step0 step1 bound) (Fin.cases x ys))
        (minTerm (.app step1 (Fin.cases x (Fin.cases (.app (.lrn base step0 step1 bound)
          (Fin.cases (halfTerm x) ys)) ys))) (.app bound (Fin.cases x ys)))

/-- Constructive `G_1^*` compilation of every `PV1EqAxData` defining equation of Cobham `PV₁`. -/
def g1StarB_pv1EqAxData {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    {φ : PV1QFFormula false ctx} (d : PV1EqAxData ctx φ) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (ofPV1QF φ) :: Δ)
      (polyCost ((pv1EqAxPoly d).eval M) Γ Δ) :=
  match d with
  | .zeroAx args => g1StarB_pv1Eq_zeroAx env hA hM args Γ Δ
  | .projAx i args => g1StarB_pv1Eq_projAx env hA hM i args Γ Δ
  | .halfS0 t => g1StarB_pv1Eq_halfS0 env hA hM t Γ Δ
  | .halfS1 t => g1StarB_pv1Eq_halfS1 env hA hM t Γ Δ
  | .condZero t e => g1StarB_pv1Eq_condZero env hA hM t e Γ Δ
  | .condNz c t e => g1StarB_pv1Eq_condNz env hA hM c t e Γ Δ
  | .eqBTrue t₁ t₂ => g1StarB_pv1Eq_eqBTrue env hA hM t₁ t₂ Γ Δ
  | .eqBFalse t₁ t₂ => g1StarB_pv1Eq_eqBFalse env hA hM t₁ t₂ Γ Δ
  | .leBTrue t₁ t₂ => g1StarB_pv1Eq_leBTrue env hA hM t₁ t₂ Γ Δ
  | .leBFalse t₁ t₂ => g1StarB_pv1Eq_leBFalse env hA hM t₁ t₂ Γ Δ
  | .compAx g hs args => g1StarB_pv1Eq_compAx env hA hM g hs args Γ Δ
  | .lrnBase base step0 step1 bound ys =>
      g1StarB_pv1Eq_lrnBase env hA hM base step0 step1 bound ys Γ Δ
  | .lrnStepEven base step0 step1 bound x ys =>
      g1StarB_pv1Eq_lrnStepEven env hA hM base step0 step1 bound x ys Γ Δ
  | .lrnStepOdd base step0 step1 bound x ys =>
      g1StarB_pv1Eq_lrnStepOdd env hA hM base step0 step1 bound x ys Γ Δ
/-! ## Section 2: `G_1^*` Order/Disjunction Bridges, `addBvMin` Order Laws, & Core `BussBasicAx` -/

/-- Extended `LeChain` for `compileLeCircuit m env t₁ t₂` up to any `N ≥ max W₁ W₂`. -/
def leChain_compileLe {ctx : Nat} (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i))
    (t₁ t₂ : PV1Term false ctx) (N : Nat)
    (hN : Nat.max (termWidth m t₁) (termWidth m t₂) ≤ N) (b : Nat) (Γ : List QForm)
    (hDef : ∀ φ ∈ circuitDefList (compileLeCircuit m env t₁ t₂).1 b, φ ∈ Γ) :
    LeChain Γ
      (circuitBitVec b (compileTerm QCircuit.empty m env t₁).wires)
      (circuitBitVec b (compileTerm (compileTerm QCircuit.empty m env t₁).circuit m env t₂).wires)
      N 9000 :=
  let r₁ := compileTerm QCircuit.empty m env t₁
  let r₂ := compileTerm r₁.circuit m env t₂
  let hSz := r₁.circuit.size_le_of_extends r₂.ext
  let eLe : (addBvLeFlex r₂.circuit r₁.wires r₂.wires
      (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt).circuit.Extends
      (compileLeCircuit m env t₁ t₂).1 := ⟨[], rfl⟩
  ((leChain_addBvLeFlex r₁.wires r₂.wires (fun j => Nat.lt_of_lt_of_le (r₁.lt j) hSz) r₂.lt
    eLe b Γ hDef).extend (Nat.le_refl _) N hN).monoP (baLe rfl)

/-- The top wire of `leChain_compileLe` equals `.fvar (b + (compileLeCircuit m env t₁ t₂).2)`. -/
@[simp] theorem leChain_compileLe_wire_top {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (t₁ t₂ : PV1Term false ctx) (N : Nat)
    (hN : Nat.max (termWidth m t₁) (termWidth m t₂) ≤ N) (b : Nat) (Γ : List QForm)
    (hDef : ∀ φ ∈ circuitDefList (compileLeCircuit m env t₁ t₂).1 b, φ ∈ Γ) :
    (leChain_compileLe m env t₁ t₂ N hN b Γ hDef).wire N =
      .fvar (b + (compileLeCircuit m env t₁ t₂).2) := by
  have hm : N.min ((termWidth m t₁).max (termWidth m t₂)) =
      (termWidth m t₁).max (termWidth m t₂) := Nat.min_eq_right hN
  dsimp only [leChain_compileLe, LeChain.monoP, LeChain.extend]
  rw [hm]
  rfl

/-- Polynomial `polyCost` envelope for `g1StarB_proveLeR`. -/
def proveLePoly {ctx : Nat} (pBody : PolyBound) (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  (pBody.add ((PolyBound.const 16).mul (atomDualPoly t₁ t₂))).add (PolyBound.const 500)

/-- Pure `Nat` budget collapse helper for `g1StarB_proveLeR` (zero circuits in scope). -/
theorem proveLePoly_arith (cs ml P2 qd M : Nat) (pBody aD : PolyBound)
    (hSz : cs ≤ aD.eval M) (hLf : ml ≤ 1) (hQd : qd ≤ cs * (2 * ml + 9))
    (hP2 : P2 + 60 ≤ aD.eval M) (Γ Δ E : List QForm) (w : QForm)
    (hEL : E.length = cs) (hEQ : qListSize E ≤ qd) (hwSz : qSize w = 1) :
    polyCost (pBody.eval M) (E ++ Γ) (w :: Δ) + polyCost P2 Γ Δ ≤
      polyCost
        (((pBody.add ((PolyBound.const 16).mul aD)).add (PolyBound.const 500)).eval M) Γ Δ := by
  have hQdLe : qd ≤ 11 * aD.eval M := by
    have hm := Nat.mul_le_mul hSz (by omega : 2 * ml + 9 ≤ 11)
    rw [Nat.mul_comm (aD.eval M) 11] at hm
    exact Nat.le_trans hQd hm
  have hCol := polyCost_collapse_ext (pBody.eval M) P2
    (aD.eval M + 1) (11 * aD.eval M + 1) Γ Δ E [w]
    (by simp only [List.length_singleton, hEL]; omega)
    (by simp only [qListSize, hwSz]; omega)
  refine Nat.le_trans hCol (polyCost_mono ?_ Γ Δ)
  have ha1 := PolyBound.le_eval_add pBody ((PolyBound.const 16).mul aD) M
  have ha2 := PolyBound.le_eval_add (pBody.add ((PolyBound.const 16).mul aD))
    (PolyBound.const 500) M
  have hmD : 16 * aD.eval M ≤ ((PolyBound.const 16).mul aD).eval M := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
  simp only [PolyBound.eval_const] at ha2
  clear hCol hQdLe hQd hSz hEL hEQ hwSz
  omega

/-- High-level `G_1^*` inequality prover: packs `compileLeCircuit` via `g1StarB_packSigmaR_auto`
from a `G_0^*` wire proof of `.fvar (b + (compileLeCircuit m env t₁ t₂).2)`. -/
def g1StarB_proveLeR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBody : ∀ (b : Nat) {Γ' Δ' : List QForm},
      (∀ a ∈ Γ, a ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env t₁ t₂).1 b, φ ∈ Γ') →
      GStarBounded 0 Γ' (.fvar (b + (compileLeCircuit m env t₁ t₂).2) :: Δ')
        (polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.le t₁ t₂) :: Δ)
      (polyCost ((proveLePoly pBody t₁ t₂).eval M) Γ Δ) :=
  let c := compileLeCircuit m env t₁ t₂
  let hSpec := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  let b := freshBase c.1 Γ Δ
  let dG0 := (hBody b (fun _ ha => List.mem_append_right _ ha)
    (fun _ hφ => List.mem_append_left _ hφ)).mono (polyCost_mono_consR _ _ Δ _)
  let dPack := g1StarB_packSigmaR_auto c.1 c.2 Γ Δ _ hSpec.1 hSpec.2.2.1 (dG0.monoRank (Nat.zero_le 1))
  let hb := atomDualPoly_bounds c.1.size c.1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  dPack.mono (proveLePoly_arith c.1.size c.1.maxLeafSize (circuitPackBudget c.1)
    (qListSize (circuitDefList c.1 b)) M pBody (atomDualPoly t₁ t₂) hb.2.2.2
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    (qListSize_circuitDefListAux_le b c.1.gatesRev) hb.1 Γ Δ (circuitDefList c.1 b) (.fvar (b + c.2))
    (circuitDefListAux_length b c.1.gatesRev) (Nat.le_refl _) rfl)

private theorem orR_poly_size_le {r : Nat} {Γ Δ : List QForm} (A B : QForm) {P ASz BSz : Nat}
    {pf : GStarProof r Γ (A :: B :: Δ)}
    (hA : qSize A ≤ ASz) (hB : qSize B ≤ BSz) (hd : gStarSize pf ≤ polyCost P Γ (A :: B :: Δ)) :
    gStarSize (.orR A B pf) ≤ polyCost (P + 2 * ASz + 2 * BSz + 12) Γ Δ := by
  let P' := P + 2 * ASz + 2 * BSz + 12
  have hSeq : seqSize Γ (.or A B :: Δ) ≤ polyCost (ASz + BSz + 4) Γ Δ := by
    have hs := seqSize_le_polyCost Γ (.or A B :: Δ)
    have he := polyCost_ext (P₁ := 1) (P₂ := ASz + BSz + 4) (K := 1) (Q := ASz + BSz + 1)
      Γ Δ [] [.or A B]
      (by simp) (by simp only [qListSize, qSize]; omega) (by omega) (by omega)
    simp only [List.nil_append, List.cons_append] at he
    exact Nat.le_trans hs (Nat.le_trans he (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  have hSub := polyCost_add_ext (P₁ := ASz + BSz + 4) (P₂ := P) (P := P')
    (K₁ := 0) (Q₁ := 0) (K₂ := 2) (Q₂ := ASz + BSz) Γ Δ [] [] [] [A, B]
    (by simp) (by simp [qListSize])
    (by simp) (by simp only [qListSize]; omega)
    (by dsimp only [P']; omega) (by dsimp only [P']; omega)
    (by dsimp only [P']; omega) (by dsimp only [P']; omega) (by dsimp only [P']; omega)
  simp only [List.nil_append, List.cons_append] at hSub
  dsimp only [gStarSize]
  exact Nat.le_trans (Nat.add_le_add hSeq hd) hSub

/-- Right disjunction introduction `.orR` in `G_r^*` with `polyCost` accounting. -/
def gStarB_orR_poly {r : Nat} {Γ Δ : List QForm} (A B : QForm) {P : Nat} (ASz BSz : Nat)
    (hA : qSize A ≤ ASz) (hB : qSize B ≤ BSz)
    (d : GStarBounded r Γ (A :: B :: Δ) (polyCost P Γ (A :: B :: Δ))) :
    GStarBounded r Γ (.or A B :: Δ) (polyCost (P + 2 * ASz + 2 * BSz + 12) Γ Δ) :=
  ⟨.orR A B d.proof, orR_poly_size_le A B hA hB d.size_le⟩

private theorem g1StarB_circuit_poly_wrap (c : QCircuit) (A B : QForm) (Γ Δ : List QForm)
    (C K P : Nat) {pf : GStarProof 1 (A :: Γ) (B :: Δ)}
    (h0 : gStarSize pf ≤ C * (c.size + Γ.length + Δ.length + 12) ^ 2 *
      (seqSize Γ Δ + K))
    (hcs : c.size ≤ K) (hKP : K ≤ P) (hCP : C ≤ P)
    (_h12 : 12 ≤ 20) :
    gStarSize pf ≤ polyCost P (A :: Γ) (B :: Δ) := by
  have hLen : (c.size + Γ.length + Δ.length + 12) ^ 2 ≤
      ((A :: Γ).length + (B :: Δ).length + P + 20) ^ 2 :=
    Nat.pow_le_pow_left (by simp only [List.length_cons]; have := Nat.le_trans hcs hKP; omega) 2
  have hSeq : seqSize Γ Δ + K ≤ seqSize (A :: Γ) (B :: Δ) + P + 20 := by
    simp only [seqSize, qListSize]; omega
  refine Nat.le_trans h0 ?_
  dsimp only [polyCost]
  exact Nat.le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left C hLen) hSeq)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCP))

/-- Wrap `g1Star_circuitPi_to_circuitSigma` in `GStarBounded 1` with `polyCost` envelope. -/
private theorem circuit_to_poly_wrap (c : QCircuit) (A B : QForm) (Γ Δ : List QForm)
    (a d e : Nat) {pf : GStarProof 1 (A :: Γ) (B :: Δ)}
    (h0 : gStarSize pf ≤ a * (c.size + Γ.length + Δ.length + 12) ^ 2 *
      (seqSize Γ Δ + (c.size + 1) * d))
    (ha : 100 ≤ a) (he : a ≤ e) (hd : 1 ≤ d) :
    gStarSize pf ≤ polyCost (a * (c.size + 1) * d + e) (A :: Γ) (B :: Δ) := by
  let K := (c.size + 1) * d; let P := a * (c.size + 1) * d + e
  have hcs : c.size ≤ K := Nat.le_trans (Nat.le_succ c.size) (Nat.le_mul_of_pos_right _ hd)
  have hKP : K ≤ P := Nat.le_trans (Nat.le_mul_of_pos_left K (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) ha))
    (by rw [show a * K = a * (c.size + 1) * d from by dsimp only [K]; ac_rfl]; exact Nat.le_add_right _ e)
  exact g1StarB_circuit_poly_wrap c A B Γ Δ a K P h0 hcs hKP (Nat.le_trans he (Nat.le_add_left _ _)) (baLe rfl)

/-- Wrap `g1Star_circuitPi_to_circuitSigma` in `GStarBounded 1` with `polyCost` envelope. -/
def g1StarB_circuitPi_to_Sigma_poly (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) :
    GStarBounded 1 (circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ)
      (polyCost (100 * (c.size + 1) * (2 * c.maxLeafSize + 20) + 200)
        (circuitPi c outWire :: Γ) (circuitSigma c outWire :: Δ)) :=
  ⟨g1Star_circuitPi_to_circuitSigma c outWire Γ Δ hout hqf,
    circuit_to_poly_wrap c _ _ Γ Δ 100 (2 * c.maxLeafSize + 20) 200
      (g1Star_circuitPi_to_circuitSigma_size c outWire Γ Δ hout hqf) (baLe rfl) (baLe rfl) (Nat.succ_pos _)⟩

/-- Wrap `g1Star_circuitSigma_to_circuitPi` in `GStarBounded 1` with `polyCost` envelope. -/
def g1StarB_circuitSigma_to_Pi_poly (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) :
    GStarBounded 1 (circuitSigma c outWire :: Γ) (circuitPi c outWire :: Δ)
      (polyCost (5200 * (c.size + 1) * (120 * c.maxLeafSize + 75) + 5200)
        (circuitSigma c outWire :: Γ) (circuitPi c outWire :: Δ)) :=
  ⟨g1Star_circuitSigma_to_circuitPi c outWire Γ Δ hout hqf,
    circuit_to_poly_wrap c _ _ Γ Δ 5200 (120 * c.maxLeafSize + 75) 5200
      (g1Star_circuitSigma_to_circuitPi_size c outWire Γ Δ hout hqf) (baLe rfl) (Nat.le_refl _) (Nat.succ_pos _)⟩

private theorem g1StarB_circuit_lem_d1_arith (cSz cLeaf DSz : Nat) (hLeaf : cLeaf ≤ 1) (hCs : cSz ≤ DSz) :
    100 * (cSz + 1) * (2 * cLeaf + 20) + 200 + DSz + 2 ≤ 2500 * (DSz + 1) + 300 := by
  have hm := Nat.mul_le_mul (Nat.add_le_add_right hCs 1) (by omega : 2 * cLeaf + 20 ≤ 22)
  have hL : 100 * (cSz + 1) * (2 * cLeaf + 20) ≤ 2400 * (DSz + 1) := by
    rw [Nat.mul_assoc 100]; refine Nat.le_trans (Nat.mul_le_mul_left 100 hm) ?_
    rw [← Nat.mul_assoc, Nat.mul_comm 100, Nat.mul_assoc, Nat.mul_comm 2400]
    exact Nat.mul_le_mul_left (DSz + 1) (baLe rfl)
  have hSub : DSz ≤ 100 * (DSz + 1) :=
    Nat.le_trans (Nat.le_succ DSz) (Nat.le_mul_of_pos_left (DSz + 1) (by decide))
  have hs : 2400 * (DSz + 1) + 100 * (DSz + 1) = 2500 * (DSz + 1) := (Nat.add_mul 2400 100 (DSz + 1)).symm
  have h1 : 100 * (cSz + 1) * (2 * cLeaf + 20) + DSz ≤ 2500 * (DSz + 1) :=
    Nat.le_trans (Nat.add_le_add hL hSub) (Nat.le_of_eq hs)
  exact (fun (A B : Nat) (_ : A + DSz ≤ B) => (by omega : A + 200 + DSz + 2 ≤ B + 300)) _ _ h1

private theorem g1StarB_circuit_lem_d2_size (Γ Δ : List QForm) (S P : QForm) (DSz : Nat)
    {pf : GStarProof 1 (P :: Γ) (S :: Δ)} (hPSz : qSize P ≤ DSz)
    (hd1 : gStarSize pf ≤ polyCost (2500 * (DSz + 1) + 300) (P :: Γ) Δ) :
    gStarSize (.exchangeR (Δ₁ := []) (.neg P) S (.negR P pf)) ≤
      polyCost (2500 * (DSz + 1) + 4 * DSz + 600) Γ (S :: .neg P :: Δ) := by
  let PB := 2500 * (DSz + 1) + 300; let PT := 2500 * (DSz + 1) + 4 * DSz + 600
  let s0 := seqSize Γ (S :: .neg P :: Δ); let q := s0 + 4 + 20
  have hS1 : s0 + seqSize Γ (.neg P :: S :: Δ) ≤ polyCost 4 Γ (S :: .neg P :: Δ) := by
    have hEq : seqSize Γ (.neg P :: S :: Δ) = s0 := by simp only [s0, seqSize, qListSize]; omega
    rw [hEq]; dsimp only [polyCost]
    have hA : 1 ≤ (Γ.length + (S :: .neg P :: Δ).length + 4 + 20) ^ 2 := one_le_sq_add20 _
    have h2 : s0 + s0 ≤ 4 * q := by dsimp only [q]; omega
    exact Nat.le_trans h2 (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left q hA))
      (Nat.mul_assoc 4 _ q).symm.le)
  have h4PT : 4 + 0 ≤ PT := Nat.le_trans (baLe rfl : 4 + 0 ≤ 600) (Nat.le_add_left 600 _)
  have hL : ∀ Z, (Z + 300 + 1 ≤ Z + 4 * DSz + 600) ∧ (Z + 300 + DSz ≤ Z + 4 * DSz + 600) ∧
      (4 + (Z + 300) ≤ Z + 4 * DSz + 600) := fun Z => ⟨by omega, by omega, by omega⟩
  have hSub := polyCost_add_ext (P₁ := 4) (P₂ := PB) (P := PT) (K₁ := 0) (Q₁ := 0) (K₂ := 1) (Q₂ := DSz)
    Γ (S :: .neg P :: Δ) [] [] [P] [] (by simp) (by simp [qListSize]) (by simp)
    (by simp only [qListSize]; omega) h4PT h4PT (hL _).1 (hL _).2.1 (hL _).2.2
  simp only [List.nil_append, List.cons_append] at hSub
  have hd1R := (polyCost_mono_consR PB (P :: Γ) Δ (.neg P)).trans
    (polyCost_mono_consR PB (P :: Γ) (.neg P :: Δ) S)
  dsimp only [gStarSize]; rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add hS1 (Nat.le_trans hd1 hd1R)) hSub

private theorem g1StarB_circuit_lem_fin_le (DSz : Nat) :
    (2500 * (DSz + 1) + 4 * DSz + 600) + 2 * DSz + 2 * (DSz + 1) + 12 ≤ 3000 * DSz + 5000 := by
  omega

private theorem g1StarB_circuit_lem_neg_sz (P : QForm) {DSz : Nat} (h : qSize P ≤ DSz) :
    qSize (.neg P) ≤ DSz + 1 := by
  simp only [qSize]; omega

/-- Excluded middle `⊢ circuitSigma c w ∨ ¬(circuitPi c w)` in `G_1^*` for any quantifier-free
Boolean circuit `c`. -/
def g1StarB_circuit_lem (c : QCircuit) (outWire : Nat) (Γ Δ : List QForm)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) (DSz : Nat)
    (hSigSz : qSize (circuitSigma c outWire) ≤ DSz)
    (hPiSz : qSize (circuitPi c outWire) ≤ DSz)
    (hLeaf : c.maxLeafSize ≤ 1) (hCs : c.size ≤ DSz) :
    GStarBounded 1 Γ (.or (circuitSigma c outWire) (.neg (circuitPi c outWire)) :: Δ)
      (polyCost (3000 * DSz + 5000) Γ Δ) :=
  let S := circuitSigma c outWire
  let P := circuitPi c outWire
  let d0 := g1StarB_circuitPi_to_Sigma_poly c outWire Γ Δ hout hqf
  let d1 : GStarBounded 1 (P :: Γ) (S :: Δ) (polyCost (2500 * (DSz + 1) + 300) (P :: Γ) Δ) :=
    (d0.dropRPoly hSigSz).mono
      (polyCost_mono (g1StarB_circuit_lem_d1_arith c.size c.maxLeafSize DSz hLeaf hCs) (P :: Γ) Δ)
  let dNR : GStarProof 1 Γ (S :: .neg P :: Δ) :=
    .exchangeR (Δ₁ := []) (.neg P) S (.negR P d1.proof)
  let d2 : GStarBounded 1 Γ (S :: .neg P :: Δ)
      (polyCost (2500 * (DSz + 1) + 4 * DSz + 600) Γ (S :: .neg P :: Δ)) :=
    ⟨dNR, g1StarB_circuit_lem_d2_size Γ Δ S P DSz hPiSz d1.size_le⟩
  (gStarB_orR_poly S (.neg P) DSz (DSz + 1) hSigSz
    (g1StarB_circuit_lem_neg_sz P hPiSz) d2).mono
    (polyCost_mono (g1StarB_circuit_lem_fin_le DSz) Γ Δ)

/-- Polynomial `polyCost` envelope for conditional atomic inequality `(l₁ ≤ l₂) → (r₁ ≤ r₂)`. -/
def impAtomLePoly {ctx : Nat} (pBody : PolyBound) (l₁ l₂ r₁ r₂ : PV1Term false ctx) : PolyBound :=
  ((unpackAtomPoly (proveLePoly pBody r₁ r₂) l₁ l₂).add
    ((atomDualPoly l₁ l₂).add ((PolyBound.const 2).mul (atomDualPoly r₁ r₂)))).add
    (PolyBound.const 20)

/-- High-level `G_1^*` combinator for `(l₁ ≤ l₂) → (r₁ ≤ r₂)`. -/
def g1StarB_proveImpLeLeR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (l₁ l₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBody : ∀ (bL bR : Nat) {Γ' Δ' : List QForm},
      .fvar (bL + (compileLeCircuit m env l₁ l₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env l₁ l₂).1 bL, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 0 Γ' (.fvar (bR + (compileLeCircuit m env r₁ r₂).2) :: Δ')
        (polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.le l₁ l₂) (.le r₁ r₂)) :: Δ)
      (polyCost ((impAtomLePoly pBody l₁ l₂ r₁ r₂).eval M) Γ Δ) :=
  let cL := compileLeCircuit m env l₁ l₂; let goal := translateBussFormPol true m env (.le r₁ r₂)
  let bL := freshBase cL.1 Γ (goal :: Δ)
  let dLe := (g1StarB_proveLeR env hA hM r₁ r₂ pBody
    (.fvar (bL + cL.2) :: (circuitDefList cL.1 bL ++ Γ)) Δ
    (fun bR {_ _} hSubL hDefR =>
      hBody _ bR (hSubL _ List.mem_cons_self)
        (fun _ hφ => hSubL _ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))
        hDefR)).mono (polyCost_mono_consR _ _ Δ goal)
  let dUn := g1StarB_unpackLeFalseL env hA hM l₁ l₂ (proveLePoly pBody r₁ r₂) Γ (goal :: Δ) dLe
  (gStarB_impR_polyR (translateBussFormPol false m env (.le l₁ l₂)) goal
    ((atomDualPoly l₁ l₂).eval M + 1) ((atomDualPoly r₁ r₂).eval M)
    (Nat.le_trans (qSize_atomPol_le_dualPoly hA hM false l₁ l₂).2 (Nat.le_succ _))
    (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).2 dUn).mono
    (impAtomEqPoly_arith M _ _ (unpackAtomPoly (proveLePoly pBody r₁ r₂) l₁ l₂)
      (atomDualPoly l₁ l₂) (atomDualPoly r₁ r₂) (Nat.le_refl _) (Nat.le_refl _))

/-- Polynomial `polyCost` envelope for `((a₁ ≤ a₂) ∧ (b₁ ≤ b₂)) → C` with RHS envelope `pR`. -/
def impConjLeWrapperPoly {ctx : Nat} (pR : PolyBound) (a₁ a₂ b₁ b₂ r₁ r₂ : PV1Term false ctx) :
    PolyBound :=
  let pU2 := unpackAtomPoly pR b₁ b₂
  let pU1 := unpackAtomPoly (pU2.add (PolyBound.const 40)) a₁ a₂
  ((pU1.add (((PolyBound.const 2).mul (atomDualPoly a₁ a₂)).add
    ((PolyBound.const 2).mul (atomDualPoly b₁ b₂)))).add
    ((PolyBound.const 2).mul (atomDualPoly r₁ r₂))).add (PolyBound.const 100)

/-- Pure `Nat` budget collapse for `impConjLeWrapperPoly`. -/
theorem impConjLeWrapper_arith (M ASz BSz RSz : Nat) (pU1 aA aB aR : PolyBound)
    (hA : ASz ≤ aA.eval M + 1) (hB : BSz ≤ aB.eval M + 1) (hR : RSz ≤ aR.eval M)
    {Γ Δ : List QForm} :
    polyCost ((pU1.eval M + ASz + BSz + 10) + (ASz + BSz + 1) + 2 * RSz + 12) Γ Δ ≤
      polyCost
        ((((pU1.add (((PolyBound.const 2).mul aA).add ((PolyBound.const 2).mul aB))).add
          ((PolyBound.const 2).mul aR)).add (PolyBound.const 100)).eval M) Γ Δ := by
  apply polyCost_mono
  have hmA : 2 * aA.eval M ≤ ((PolyBound.const 2).mul aA).eval M := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
  have hmB : 2 * aB.eval M ≤ ((PolyBound.const 2).mul aB).eval M := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
  have hmR : 2 * aR.eval M ≤ ((PolyBound.const 2).mul aR).eval M := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; omega
  have ha0 := PolyBound.le_eval_add ((PolyBound.const 2).mul aA) ((PolyBound.const 2).mul aB) M
  have ha1 := PolyBound.le_eval_add pU1
    (((PolyBound.const 2).mul aA).add ((PolyBound.const 2).mul aB)) M
  have ha2 := PolyBound.le_eval_add
    (pU1.add (((PolyBound.const 2).mul aA).add ((PolyBound.const 2).mul aB)))
    ((PolyBound.const 2).mul aR) M
  have ha3 := PolyBound.le_eval_add
    ((pU1.add (((PolyBound.const 2).mul aA).add ((PolyBound.const 2).mul aB))).add
      ((PolyBound.const 2).mul aR)) (PolyBound.const 100) M
  simp only [PolyBound.eval_const] at ha3
  omega

/-- Pure `PolyBound` helper `p.eval M + 33 ≤ (p.add (.const 40)).eval M` with zero `let` unfolding. -/
theorem poly_add_40_ge (p : PolyBound) (M : Nat) :
    p.eval M + 33 ≤ (p.add (PolyBound.const 40)).eval M := by
  have h := PolyBound.le_eval_add p (PolyBound.const 40) M
  simp only [PolyBound.eval_const] at h
  omega

/-- Pure `qSize (.and A₁ A₂)` helper with opaque `A₁, A₂, b₁, b₂` (zero circuit `whnf`). -/
theorem qSize_and_le_of_bounds (A₁ A₂ : QForm) (b₁ b₂ : Nat)
    (h1 : qSize A₁ ≤ b₁) (h2 : qSize A₂ ≤ b₂) :
    qSize (.and A₁ A₂) ≤ b₁ + b₂ + 1 := by
  simp only [qSize]; omega

private def proveImpConjLeAux {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (a₁ a₂ b₁ b₂ r₁ r₂ : PV1Term false ctx) (pR : PolyBound) (Γ Δ : List QForm)
    (Goal : QForm) (hSzR : qSize Goal ≤ (atomDualPoly r₁ r₂).eval M)
    (dIn : ∀ (bA bB : Nat) {Γ' : List QForm},
      .fvar (bA + (compileLeCircuit m env a₁ a₂).2) ∈ Γ' →
      .fvar (bB + (compileLeCircuit m env b₁ b₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env a₁ a₂).1 bA, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env b₁ b₂).1 bB, φ ∈ Γ') →
      GStarBounded 1 Γ' (Goal :: Δ) (polyCost (pR.eval M) Γ' (Goal :: Δ))) :
    GStarBounded 1 Γ
      (.imp (.and (translateBussFormPol false m env (.le a₁ a₂))
        (translateBussFormPol false m env (.le b₁ b₂))) Goal :: Δ)
      (polyCost ((impConjLeWrapperPoly pR a₁ a₂ b₁ b₂ r₁ r₂).eval M) Γ Δ) :=
  let A₁ := translateBussFormPol false m env (.le a₁ a₂)
  let A₂ := translateBussFormPol false m env (.le b₁ b₂)
  let cA := (compileLeCircuit m env a₁ a₂).1; let wA := (compileLeCircuit m env a₁ a₂).2
  let cB := (compileLeCircuit m env b₁ b₂).1
  let bA := freshBase cA (A₂ :: Γ) (Goal :: Δ)
  let ΓA := QForm.fvar (bA + wA) :: (circuitDefList cA bA ++ (A₂ :: Γ))
  let bB := freshBase cB (QForm.fvar (bA + wA) :: circuitDefList cA bA ++ Γ) (Goal :: Δ)
  let pU2 := unpackAtomPoly pR b₁ b₂
  let dUnB := g1StarB_unpackLeFalseL env hA hM b₁ b₂ pR
    (QForm.fvar (bA + wA) :: circuitDefList cA bA ++ Γ) (Goal :: Δ)
    (dIn bA bB
      (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      List.mem_cons_self
      (fun _ hφ => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_left _ hφ))))
      (fun _ hφ => List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))
  let dPulled := (dUnB.pullMidLPoly (QForm.fvar (bA + wA) :: circuitDefList cA bA) A₂).mono
    (polyCost_mono (poly_add_40_ge pU2 M) ΓA (Goal :: Δ))
  let dUnA := g1StarB_unpackLeFalseL env hA hM a₁ a₂ (pU2.add (PolyBound.const 40))
    (A₂ :: Γ) (Goal :: Δ) dPulled
  let hSz1 := Nat.le_trans (qSize_atomPol_le_dualPoly hA hM false a₁ a₂).2 (Nat.le_succ _)
  let hSz2 := Nat.le_trans (qSize_atomPol_le_dualPoly hA hM false b₁ b₂).2 (Nat.le_succ _)
  let dAnd := gStarB_andL_poly A₁ A₂ _ _ hSz1 hSz2 dUnA
  (gStarB_impR_polyR (.and A₁ A₂) Goal _ _
    (qSize_and_le_of_bounds A₁ A₂ _ _ hSz1 hSz2) hSzR dAnd).mono
    (impConjLeWrapper_arith M _ _ _
      (unpackAtomPoly (pU2.add (PolyBound.const 40)) a₁ a₂)
      (atomDualPoly a₁ a₂) (atomDualPoly b₁ b₂) (atomDualPoly r₁ r₂)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))

/-- High-level `G_1^*` combinator for `((a₁ ≤ a₂) ∧ (b₁ ≤ b₂)) → (r₁ ≤ r₂)`. -/
def g1StarB_proveImpConjLeLeR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (a₁ a₂ b₁ b₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBody : ∀ (bA bB bR : Nat) {Γ' Δ' : List QForm},
      .fvar (bA + (compileLeCircuit m env a₁ a₂).2) ∈ Γ' →
      .fvar (bB + (compileLeCircuit m env b₁ b₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env a₁ a₂).1 bA, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env b₁ b₂).1 bB, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 0 Γ' (.fvar (bR + (compileLeCircuit m env r₁ r₂).2) :: Δ')
        (polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.conj (.le a₁ a₂) (.le b₁ b₂)) (.le r₁ r₂)) :: Δ)
      (polyCost
        ((impConjLeWrapperPoly (proveLePoly pBody r₁ r₂) a₁ a₂ b₁ b₂ r₁ r₂).eval M) Γ Δ) :=
  proveImpConjLeAux env hA hM a₁ a₂ b₁ b₂ r₁ r₂ (proveLePoly pBody r₁ r₂) Γ Δ _
    (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).2
    (fun bA bB {_} hA' hB' hDA hDB =>
      (g1StarB_proveLeR env hA hM r₁ r₂ pBody _ Δ (fun bR {_ _} hS hDR =>
        hBody bA bB bR (hS _ hA') (hS _ hB') (fun _ h => hS _ (hDA _ h))
          (fun _ h => hS _ (hDB _ h)) hDR)).mono (polyCost_mono_consR _ _ Δ _))

/-- High-level `G_1^*` combinator for `((a₁ ≤ a₂) ∧ (b₁ ≤ b₂)) → (r₁ = r₂)`. -/
def g1StarB_proveImpConjLeEqR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (a₁ a₂ b₁ b₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBv : ∀ (bA bB bR : Nat) {Γ' Δ' : List QForm} (B' : Nat),
      .fvar (bA + (compileLeCircuit m env a₁ a₂).2) ∈ Γ' →
      .fvar (bB + (compileLeCircuit m env b₁ b₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env a₁ a₂).1 bA, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env b₁ b₂).1 bB, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileEqCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec bR (compileTerm QCircuit.empty m env r₁).wires)
          (circuitBitVec bR
            (compileTerm (compileTerm QCircuit.empty m env r₁).circuit m env r₂).wires) ++ Γ')
        Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.conj (.le a₁ a₂) (.le b₁ b₂)) (.eq r₁ r₂)) :: Δ)
      (polyCost
        ((impConjLeWrapperPoly (proveEqPoly pBody r₁ r₂) a₁ a₂ b₁ b₂ r₁ r₂).eval M) Γ Δ) :=
  proveImpConjLeAux env hA hM a₁ a₂ b₁ b₂ r₁ r₂ (proveEqPoly pBody r₁ r₂) Γ Δ _
    (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).1
    (fun bA bB {_} hA' hB' hDA hDB =>
      (g1StarB_proveEqR env hA hM r₁ r₂ pBody _ Δ (fun bR {_ _} B' hS hDR dB =>
        hBv bA bB bR B' (hS _ hA') (hS _ hB') (fun _ h => hS _ (hDA _ h))
          (fun _ h => hS _ (hDB _ h)) hDR dB)).mono (polyCost_mono_consR _ _ Δ _))

/-! ### `addBvMin` Propositional Order Laws (`min_le_left`, `min_le_right`, `min_mono`) -/

private theorem baImpOrQF {A B C : QForm}
    (hA : IsQFree A = true) (hB : IsQFree B = true) (hC : IsQFree C = true) :
    IsQFree (.imp A (.or B C)) = true := by
  simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hA hB hC ⊢
  exact ⟨⟨hA.1, ⟨hB.1, hC.1⟩⟩, ⟨hA.2, ⟨hB.2, hC.2⟩⟩⟩

private theorem baImpOrSz5 {A B C : QForm}
    (hA : qSize A = 1) (hB : qSize B = 1) (hC : qSize C = 1) :
    qSize (.imp A (.or B C)) ≤ 5 := by
  simp only [qSize, hA, hB, hC]; exact Nat.le_refl 5

private theorem baImpOrSz40 {A B C : QForm}
    (hA : qSize A = 11) (hB : qSize B = 11) (hC : qSize C = 11) :
    qSize (.imp A (.or B C)) ≤ 40 := by
  simp only [qSize, hA, hB, hC]; exact baLe rfl

private theorem split_mid_mem_step {F : Nat → QForm} {m : Nat} {u v w a b c : QForm}
    (h : F m = .imp a (.or b c)) :
    BoolForm.inst ![u, v, w, a, b, c] (.imp (.var 3) (.or (.var 4) (.var 5))) ∈
      accumList F (m + 1) := by
  change a.imp (b.or c) ∈ accumList F (m + 1)
  rw [← h]
  exact mem_accumList_of_lt F (Nat.lt_succ_self m)

private theorem split_mid_base_mono (P₁ P₂ P₃ : Nat) (Γ Δ' : List QForm) :
    polyCost (P₂ + (400 * 1 + 1000) + 12) Γ Δ' ≤ polyCost (P₁ + P₂ + P₃ + 7050) Γ Δ' := by
  refine polyCost_mono ?_ Γ Δ'
  exact (fun (C : Nat) (hC : C ≤ 7050) => (by omega : P₂ + C ≤ P₁ + P₂ + P₃ + 7050))
    ((400 * 1 + 1000) + 12) (baLe rfl)

private theorem split_mid_step_mono (P₁ P₂ P₃ : Nat) (Γ Δ' : List QForm) :
    polyCost (P₁ + (P₂ + (P₃ + ((400 * 1 + 1000) + (400 * 11 + 1000) + 40 + 5) + 35) + 35) + 35) Γ Δ' ≤
      polyCost (P₁ + P₂ + P₃ + 7050) Γ Δ' := by
  refine polyCost_mono ?_ Γ Δ'
  have hc : (400 * 1 + 1000) + (400 * 11 + 1000) + 40 + 5 + 35 + 35 + 35 ≤ 7050 := baLe rfl
  have hEq : P₁ + (P₂ + (P₃ + ((400 * 1 + 1000) + (400 * 11 + 1000) + 40 + 5) + 35) + 35) + 35 =
      (P₁ + P₂ + P₃) + ((400 * 1 + 1000) + (400 * 11 + 1000) + 40 + 5 + 35 + 35 + 35) := by ac_rfl
  rw [hEq]
  exact Nat.add_le_add_left hc _

private theorem split_mid_loop_mono (N P₁ P₂ P₃ : Nat) (Γ Δ : List QForm) :
    polyCost ((N + 1) * (P₁ + P₂ + P₃ + 7050 + 3 * 5 + 10) + (P₁ + P₂ + P₃ + 7050) + 3 * 5 + 10) Γ Δ ≤
      polyCost ((N + 1) * (P₁ + P₂ + P₃ + 7100) + P₁ + P₂ + P₃ + 7100) Γ Δ := by
  refine polyCost_mono (chainLoop_coeff_le3 N (P₁ + P₂ + P₃ + 7050) 5 P₁ P₂ P₃ 7100 ?_) Γ Δ
  have hc : 7050 + 3 * 5 + 10 ≤ 7100 := baLe rfl
  have hEq : P₁ + P₂ + P₃ + 7050 + 3 * 5 + 10 = (P₁ + P₂ + P₃) + (7050 + 3 * 5 + 10) := by ac_rfl
  rw [hEq]
  exact Nat.add_le_add_left hc _

/-- Midpoint order dichotomy `u ≤ w → (u ≤ v ∨ v ≤ w)` on three `LeChain`s of equal length `N`. -/
def g0StarB_le_split_mid {W₁ W₂ W₃ N P₁ P₂ P₃ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {w : BitVecQ W₃}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hw : BitVecAtom w) {Γ Δ : List QForm}
    (chUW : LeChain Γ u w N P₁) (chUV : LeChain Γ u v N P₂) (chVW : LeChain Γ v w N P₃) :
    GStarBounded 0 Γ (.imp (chUW.wire N) (.or (chUV.wire N) (chVW.wire N)) :: Δ)
      (polyCost ((N + 1) * (P₁ + P₂ + P₃ + 7100) + P₁ + P₂ + P₃ + 7100) Γ Δ) :=
  let fW (k : Nat) := QForm.imp (chUW.wire k) (.or (chUV.wire k) (chVW.wire k))
  let F : Nat → QForm := fun k => fW (Nat.min k N)
  have ha (k : Nat) := chUW.wire_atom _ (Nat.min_le_right k N)
  have hb (k : Nat) := chUV.wire_atom _ (Nat.min_le_right k N)
  have hc (k : Nat) := chVW.wire_atom _ (Nat.min_le_right k N)
  have hQF : ∀ k, IsQFree (F k) = true := fun k => baImpOrQF (ha k).1 (hb k).1 (hc k).1
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 5 := fun k _ => baImpOrSz5 (ha k).2 (hb k).2 (hc k).2
  (g0StarB_chainLoop F hQF (P₁ + P₂ + P₃ + 7050) 5 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = fW 0 := congrArg fW (Nat.zero_min N)
      have a0 := chUW.wire_atom 0 (Nat.zero_le _); have b0 := chUV.wire_atom 0 (Nat.zero_le _)
      have c0 := chVW.wire_atom 0 (Nat.zero_le _)
      (chUV.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 3) ![chUW.wire 0, chUV.wire 0, chVW.wire 0] (baFin3 a0.1 b0.1 c0.1)
          [BoolForm.iff (.var 1) .top] (.imp (.var 0) (.or (.var 1) (.var 2)))
          (qIff (chUV.wire 0) .top :: Γ) Δ' rfl (baIn1 List.mem_cons_self) 1 (Nat.le_refl 1)
          (baFin3 a0.2.le b0.2.le c0.2.le) (baLe rfl) (baLe rfl) (baRuleM rfl rfl)).castRPoly
          (congrArg (· :: Δ') hF0.symm))).mono (split_mid_base_mono P₁ P₂ P₃ Γ (F 0 :: Δ')))
    (fun m hm Δ' =>
      have hmL := Nat.le_of_lt hm; have hmS := Nat.succ_le_of_lt hm
      have hFm : F m = fW m := congrArg fW (Nat.min_eq_left hmL)
      have hFm1 : F (m + 1) = fW (m + 1) := congrArg fW (Nat.min_eq_left hmS)
      let bu := bitAt u m; let bv := bitAt v m; let bw := bitAt w m
      let qU := isQFree_bitAt hu m; let qV := isQFree_bitAt hv m; let qW := isQFree_bitAt hw m
      let sU := (qSize_bitAt hu m).le; let sV := (qSize_bitAt hv m).le; let sW := (qSize_bitAt hw m).le
      let sUW := bvLeStepForm bu bw (chUW.wire m); let sUV := bvLeStepForm bu bv (chUV.wire m)
      let sVW := bvLeStepForm bv bw (chVW.wire m)
      let qUW := qIff (chUW.wire (m + 1)) sUW; let qUV := qIff (chUV.wire (m + 1)) sUV
      let qVW := qIff (chVW.wire (m + 1)) sVW
      have am := chUW.wire_atom m hmL; have bm := chUV.wire_atom m hmL; have cm := chVW.wire_atom m hmL
      have a1 := chUW.wire_atom (m + 1) hmS; have b1 := chUV.wire_atom (m + 1) hmS
      have c1 := chVW.wire_atom (m + 1) hmS
      have hsUW_qf := isQFree_bvLeStepForm qU qW am.1
      have hsUV_qf := isQFree_bvLeStepForm qU qV bm.1
      have hsVW_qf := isQFree_bvLeStepForm qV qW cm.1
      have hsUW_sz := qSize_bvLeStepForm (qSize_bitAt hu m) (qSize_bitAt hw m) am.2
      have hsUV_sz := qSize_bvLeStepForm (qSize_bitAt hu m) (qSize_bitAt hv m) bm.2
      have hsVW_sz := qSize_bvLeStepForm (qSize_bitAt hv m) (qSize_bitAt hw m) cm.2
      let midF := QForm.imp sUW (.or sUV sVW); let tailG := accumList F (m + 1) ++ Γ
      (chUW.cutStep hu hw m hm (fun _ h => List.mem_append_right _ h)
        (chUV.cutStep hu hv m hm (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (chVW.cutStep hv hw m hm
            (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
            (g0StarBCutPolyGen 40 (baImpOrQF hsUW_qf hsUV_qf hsVW_qf) (baImpOrSz40 hsUW_sz hsUV_sz hsVW_sz)
              ((g0StarBRule (k := 6) ![bu, bv, bw, chUW.wire m, chUV.wire m, chVW.wire m]
                (baFin6 qU qV qW am.1 bm.1 cm.1) [.imp (.var 3) (.or (.var 4) (.var 5))]
                (.imp (bvLeStepBF (.var 0) (.var 2) (.var 3))
                  (.or (bvLeStepBF (.var 0) (.var 1) (.var 4)) (bvLeStepBF (.var 1) (.var 2) (.var 5))))
                (qVW :: qUV :: qUW :: tailG) (F (m + 1) :: Δ') rfl
                (baIn1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ (split_mid_mem_step hFm))))))
                1 (Nat.le_refl 1) (baFin6 sU sV sW am.2.le bm.2.le cm.2.le)
                (baLe rfl) (baLe rfl) (baRuleM rfl rfl)).castR rfl)
              ((g0StarBRuleR (k := 6)
                ![chUW.wire (m + 1), chUV.wire (m + 1), chVW.wire (m + 1), sUW, sUV, sVW]
                (baFin6 a1.1 b1.1 c1.1 hsUW_qf hsUV_qf hsVW_qf)
                [BoolForm.iff (.var 0) (.var 3), BoolForm.iff (.var 1) (.var 4),
                 BoolForm.iff (.var 2) (.var 5), .imp (.var 3) (.or (.var 4) (.var 5))]
                (.imp (.var 0) (.or (.var 1) (.var 2)))
                (midF :: qVW :: qUV :: qUW :: tailG) Δ' rfl
                (baIn4
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
                11 (baLe rfl)
                (baFin6 (Nat.le_trans a1.2.le (baLe rfl)) (Nat.le_trans b1.2.le (baLe rfl))
                  (Nat.le_trans c1.2.le (baLe rfl)) hsUW_sz.le hsUV_sz.le hsVW_sz.le)
                (baLe rfl) (baLe rfl) (baRuleM rfl rfl)).castRPoly
                (congrArg (· :: Δ') hFm1.symm)))))).mono
        (split_mid_step_mono P₁ P₂ P₃ tailG (F (m + 1) :: Δ')))).castR
    (congrArg (fun k => fW k :: Δ) (Nat.min_self N))
    |>.mono (split_mid_loop_mono N P₁ P₂ P₃ Γ Δ)

private theorem leRefl_of_bvEq_arith1 (N PStep : Nat) :
    (N + 1) * (PStep + 1460) + N + N * 7 + N * 1409 ≤ (N + 1) * (PStep + 3000) := by
  have h1 : N + N * 7 + N * 1409 = N * 1417 := by omega
  have h2 := Nat.mul_le_mul_right 1417 (Nat.le_succ N)
  have h3 : (N + 1) * 1460 + (N + 1) * 1417 ≤ (N + 1) * 3000 :=
    Nat.le_trans (Nat.mul_add (N + 1) 1460 1417).symm.le (Nat.mul_le_mul_left (N + 1) (baLe rfl))
  rw [Nat.mul_add (N + 1) PStep 1460, Nat.mul_add (N + 1) PStep 3000]; omega

private theorem leRefl_of_bvEq_arith2 (N PStep : Nat) (Γ Δ : List QForm) :
    polyCost (((N + 1) * (PStep + 1460) + PStep + 1460) + N + N * 7 + (N * 1409 + 1401) + 1 + 2) Γ Δ ≤
      polyCost ((N + 1) * (PStep + 3500) + PStep + 3500) Γ Δ := by
  have h1 := leRefl_of_bvEq_arith1 N PStep
  have hm1 : (N + 1) * (PStep + 3000) ≤ (N + 1) * (PStep + 3500) :=
    Nat.mul_le_mul_left (N + 1) (Nat.add_le_add_left (baLe rfl) PStep)
  exact polyCost_mono (by omega) Γ Δ

/-- From `bvEqList u v` in `Γ`, derive `ch.wire N` on any `LeChain Γ u v N PStep` (`leRefl` wrapper). -/
def g0StarB_leRefl_of_bvEq {W₁ W₂ N PStep : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm}
    (ch : LeChain Γ u v N PStep) (hEq : ∀ k < Nat.max W₁ W₂, bvBitEq u v k ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 3500) + PStep + 3500) Γ Δ) :=
  let dBody : GStarBounded 0 (bvEqListN u v N ++ Γ) (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 1460) + PStep + 1460) (bvEqListN u v N ++ Γ) (ch.wire N :: Δ)) :=
    (g0StarB_leRefl hu hv
      (ch.weaken (Γ' := bvEqListN u v N ++ Γ) (fun _ h => List.mem_append_right _ h))
      (fun _ hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))).mono
      (polyCost_mono_consR _ _ Δ (ch.wire N))
  let dDrop := dBody.dropAppendLPoly (K := N) (Q := N * 7)
    (Nat.le_of_eq (accumList_length _ N))
    (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hv k)))
  let dExt := (g0StarB_bvEq_extend hu hv N _ hEq dDrop).mono
    ((polyCost_add_self Γ (ch.wire N :: Δ)).trans (Nat.le_refl _))
  (dExt.dropRPoly (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)).mono
    (leRefl_of_bvEq_arith2 N PStep Γ Δ)

private theorem leCongr_mp_qSz_qIff {a b : QForm} (ha : qSize a = 1) (hb : qSize b = 1) :
    qSize (qIff a b) ≤ 7 := by
  simp only [qIff, qSize, ha, hb]; exact baLe rfl

private theorem leCongr_mp_arith (N P₁ P₂ : Nat) :
    ((N + 1) * (P₁ + P₂ + 7000) + P₁ + P₂ + 7000 + (400 * 1 + 1000) + 7 + 5) +
      N + N * 7 + (N * 1409 + 1401) + N + N * 7 + (N * 1409 + 1401) + 1 + 2 ≤
    (N + 1) * (P₁ + P₂ + 12000) + P₁ + P₂ + 12000 := by
  have hS : (N + 1) * 7000 + N * 2834 ≤ (N + 1) * 12000 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 2834 (Nat.le_succ N)) _)
      (Nat.le_trans (Nat.mul_add (N + 1) 7000 2834).symm.le (Nat.mul_le_mul_left (N + 1) (baLe rfl)))
  rw [Nat.mul_add (N + 1) (P₁ + P₂) 7000, Nat.mul_add (N + 1) (P₁ + P₂) 12000]
  exact (fun NP N7 N12 N7b N14 (_ : N7 + N * 2834 ≤ N12) (_ : N + N7b + N14 + N + N7b + N14 = N * 2834) =>
    (by clear hS; omega : ((NP + N7 + P₁ + P₂ + 7000 + (400 * 1 + 1000) + 7 + 5) + N + N7b +
      (N14 + 1401) + N + N7b + (N14 + 1401) + 1 + 2 ≤ NP + N12 + P₁ + P₂ + 12000)))
    ((N + 1) * (P₁ + P₂)) ((N + 1) * 7000) ((N + 1) * 12000) (N * 7) (N * 1409) hS (by clear hS; omega)

/-- Transfer `ch₁.wire N ∈ Γ` to `ch₂.wire N` via `g0StarB_leCongr` when `u₁ = u₂` and `v₁ = v₂`. -/
def g0StarB_leCongr_mp {W₁ W₂ W₃ W₄ N P₁ P₂ : Nat}
    {u₁ : BitVecQ W₁} {v₁ : BitVecQ W₂} {u₂ : BitVecQ W₃} {v₂ : BitVecQ W₄}
    (hu₁ : BitVecAtom u₁) (hv₁ : BitVecAtom v₁) (hu₂ : BitVecAtom u₂) (hv₂ : BitVecAtom v₂)
    {Γ Δ : List QForm}
    (ch₁ : LeChain Γ u₁ v₁ N P₁) (ch₂ : LeChain Γ u₂ v₂ N P₂)
    (h1 : ch₁.wire N ∈ Γ)
    (hU : ∀ k < Nat.max W₁ W₃, bvBitEq u₁ u₂ k ∈ Γ)
    (hV : ∀ k < Nat.max W₂ W₄, bvBitEq v₁ v₂ k ∈ Γ) :
    GStarBounded 0 Γ (ch₂.wire N :: Δ)
      (polyCost ((N + 1) * (P₁ + P₂ + 12000) + P₁ + P₂ + 12000) Γ Δ) :=
  let ΓU := bvEqListN u₁ u₂ N ++ Γ
  let ΓUV := bvEqListN v₁ v₂ N ++ ΓU
  let qI := qIff (ch₁.wire N) (ch₂.wire N)
  let wa1 := ch₁.wire_atom N (Nat.le_refl N); let wa2 := ch₂.wire_atom N (Nat.le_refl N)
  have h1QF := wa1.1; have h2QF := wa2.1; have h1Sz := wa1.2; have h2Sz := wa2.2
  let dC := g0StarB_leCongr hu₁ hv₁ hu₂ hv₂
    (ch₁.weaken (Γ' := ΓUV) (fun _ h => List.mem_append_right _ (List.mem_append_right _ h)))
    (ch₂.weaken (Γ' := ΓUV) (fun _ h => List.mem_append_right _ (List.mem_append_right _ h)))
    (fun _ hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    (fun _ hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
    (Δ := ch₂.wire N :: Δ)
  let dMP := g0StarBRuleR (k := 2) ![ch₁.wire N, ch₂.wire N]
    (baFin2 h1QF h2QF)
    [BoolForm.iff (.var 0) (.var 1), .var 0] (.var 1) (qI :: ΓUV) Δ rfl
    (baIn2 List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h1))))
    1 (Nat.le_refl 1)
    (baFin2 (Nat.le_of_eq h1Sz) (Nat.le_of_eq h2Sz))
    (baLe rfl) (baLe rfl) (baRuleM rfl rfl)
  let dIn := (g0StarBCutPolyGen 7 (isQFree_qIff h1QF h2QF)
    (leCongr_mp_qSz_qIff h1Sz h2Sz)
    dC (dMP.castRPoly rfl)).dropAppendLPoly (K := N) (Q := N * 7)
    (Nat.le_of_eq (accumList_length _ N))
    (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hv₁ hv₂ k)))
  let dV := ((g0StarB_bvEq_extend hv₁ hv₂ N _
    (fun k hk => List.mem_append_right _ (hV k hk)) dIn).mono
    (polyCost_add_self ΓU _)).dropAppendLPoly (K := N) (Q := N * 7)
    (Nat.le_of_eq (accumList_length _ N))
    (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu₁ hu₂ k)))
  let dU := ((g0StarB_bvEq_extend hu₁ hu₂ N _ hU dV).mono
    (polyCost_add_self Γ _)).dropRPoly (Nat.le_of_eq h2Sz)
  dU.mono (polyCost_mono (leCongr_mp_arith N P₁ P₂) Γ Δ)

/-- Linear combination helper for `addBvMin_le_left_arith_aux` with opaque summands. -/
private theorem addBvMin_comb_helper (N : Nat)
    {TMinA TMinB1 c26 TP1 TP2 g1 g2 g3 g4 c10 c14 d1 d2 d3 d4 SP S7 S26 R7 R3 R1 RP R2 ROut : Nat}
    (uMinA : TMinA ≤ R7) (uMinB : TMinB1 + c26 ≤ R3) (uMinS : R7 + R3 = R1)
    (uP1 : TP1 ≤ SP + SP + S7)
    (uP2 : TP2 ≤ SP + SP + S26)
    (uP4 : SP + SP + SP + SP ≤ RP)
    (k1 : g1 + (N + N * 7 + N + N * 7) + g2 ≤ d1)
    (k2 : g3 ≤ d2) (k3 : g4 + g4 ≤ d3)
    (k4 : c10 + c14 + c14 + 1 + 10 + 1 + 2 ≤ d4)
    (kT : d1 + d2 + d3 + d4 + S7 + S26 ≤ R2)
    (uEq : ROut = RP + R1 + R2) :
    ((((TMinA + TMinB1 + c26) + TP1 + g1) +
        ((g3 + c10) + (TP2 + N + N * 7 + (g4 + c14) + N + N * 7 + (g4 + c14)) + g2) +
        1 + 10) + 1 + 2) ≤ ROut := by
  omega

/-- Constant cut overhead bound `Base + (400 * 1 + 1000) + 3 + 5 ≤ Base + 2000`. -/
private theorem cut_or_budget_le (Base : Nat) :
    Base + (400 * 1 + 1000) + 3 + 5 ≤ Base + 2000 := by
  rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left (baLe rfl) Base

private theorem addBvMin_p1_lin {x y z w PStep : Nat} (h1 : x ≤ y) (h2 : PStep ≤ y) (h3 : z + 3500 ≤ w) :
    x + z + PStep + 3500 ≤ y + y + w := by omega

private theorem addBvMin_p2_lin {x y z w PStep : Nat} (h1 : x ≤ y) (h2 : PStep ≤ y) (h3 : z + 14000 ≤ w) :
    x + z + 9000 + (PStep + 1500) + 1500 + 2000 ≤ y + y + w :=
  Nat.le_trans
    (Nat.le_of_eq (by ac_rfl : x + z + 9000 + (PStep + 1500) + 1500 + 2000 =
      x + PStep + (z + (9000 + 1500 + 1500 + 2000))))
    (Nat.add_le_add (Nat.add_le_add h1 h2) h3)

/-- Auxiliary `Nat` budget bound for `g0StarB_addBvMin_le_left` with opaque `S`. -/
theorem addBvMin_le_left_arith_aux (W W₁ W₂ N PStep S : Nat)
    (hSEq : W + W₁ + W₂ + N + 4 = S) :
    ((((Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) +
        (W₁ + W₂ + 1) * 24500 + 26500) +
      ((N + 1) * (PStep + 3500) + PStep + 3500) + 8 * Nat.max W W₁) +
    (((W + 1) * 10500 + 10500) +
      (((N + 1) * (9000 + (PStep + 1500) + 1500) +
          9000 + (PStep + 1500) + 1500 + 2000) +
        N + N * 7 + (N * 1409 + 1401) + N + N * 7 + (N * 1409 + 1401)) +
      8 * Nat.max W W₂) + 1 + 10) + 1 + 2 ≤
    S * S * (PStep + 300000) := by
  have hS4 : 4 ≤ S := by omega
  have h1S : 1 ≤ S := by omega
  have hm1 : Nat.max W W₁ ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max W W₂ ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hN1 : N + 1 ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hW12 : W₁ + W₂ + 1 ≤ S := by omega
  have hMW1 : Nat.max W W₁ + 1 ≤ 2 * S := by omega
  have hW1 : W + 1 ≤ S := by omega
  have h4SS : 4 * S ≤ S * S := Nat.mul_le_mul_right S hS4
  have h1Mul (n : Nat) : n ≤ S * n := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right n h1S
  have hp : (W₁ + W₂ + 1) * 24500 + 26500 ≤ S * 35000 :=
    Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right 24500 hW12)
      (Nat.le_trans (baLe rfl) (Nat.mul_le_mul_right 10500 hS4))) (Nat.mul_add S 24500 10500).symm.le
  have hm' : (Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) ≤ S * S * 70000 := by
    refine Nat.le_trans (Nat.mul_le_mul hMW1 hp) ?_
    rw [Nat.mul_comm 2 S, Nat.mul_assoc, ← Nat.mul_assoc 2 S 35000, Nat.mul_comm 2 S,
      Nat.mul_assoc S 2 35000, ← Nat.mul_assoc S S (2 * 35000)]
  have hp3 : (W₁ + W₂ + 1) * 24500 + 26500 ≤ S * S * 30000 := by
    refine Nat.le_trans hp (Nat.le_trans ?_ (Nat.mul_le_mul h4SS (baLe rfl : 10000 ≤ 30000)))
    rw [Nat.mul_comm 4 S, Nat.mul_assoc]; exact Nat.mul_le_mul_left S (baLe rfl)
  have hSumMin : S * S * 70000 + S * S * 30000 = S * S * 100000 :=
    (Nat.mul_add (S * S) 70000 30000).symm
  have hP1 : (N + 1) * (PStep + 3500) + PStep + 3500 ≤ S * PStep + S * PStep + S * 7000 := by
    rw [Nat.mul_add (N + 1) PStep 3500]
    exact addBvMin_p1_lin (Nat.mul_le_mul_right PStep hN1) (h1Mul PStep)
      (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right 3500 hN1) (h1Mul 3500))
        (Nat.mul_add S 3500 3500).symm.le)
  have hP2 : (N + 1) * (9000 + (PStep + 1500) + 1500) + 9000 + (PStep + 1500) + 1500 + 2000 ≤
      S * PStep + S * PStep + S * 26000 := by
    have hrw : 9000 + (PStep + 1500) + 1500 = PStep + 12000 := by
      clear h1Mul hP1 hSumMin hp3 hm' hp hSEq h4SS hW1 hMW1 hW12 hNS hN1 hm2 hm1 h1S hS4; omega
    rw [hrw, Nat.mul_add (N + 1) PStep 12000]
    exact addBvMin_p2_lin (Nat.mul_le_mul_right PStep hN1) (h1Mul PStep)
      (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right 12000 hN1) (h1Mul 14000))
        (Nat.mul_add S 12000 14000).symm.le)
  have hP4 : S * PStep + S * PStep + S * PStep + S * PStep ≤ S * S * PStep := by
    have h4 : S * PStep + S * PStep + S * PStep + S * PStep = (4 * S) * PStep := by
      have hs : S + S + S + S = 4 * S := Nat.mul_comm S 4 ▸ (by omega : S + S + S + S = S * 4)
      simp only [← Nat.add_mul, hs]
    rw [h4]; exact Nat.mul_le_mul_right PStep h4SS
  have hs1 : 8 * Nat.max W W₁ + (N + N * 7 + N + N * 7) + 8 * Nat.max W W₂ ≤ S * 32 := by
    clear h1Mul hP4 hP2 hP1 hSumMin hp3 hm' hp h4SS hW1 hMW1 hW12 hN1 h1S hS4; omega
  have hs2 : (W + 1) * 10500 ≤ S * 10500 := Nat.mul_le_mul_right 10500 hW1
  have hs3 : N * 1409 + N * 1409 ≤ S * 2818 :=
    Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right 1409 hNS) (Nat.mul_le_mul_right 1409 hNS))
      (Nat.mul_add S 1409 1409).symm.le
  have hs4 : 10500 + 1401 + 1401 + 1 + 10 + 1 + 2 ≤ S * 15000 :=
    Nat.le_trans (baLe rfl : 10500 + 1401 + 1401 + 1 + 10 + 1 + 2 ≤ 15000) (h1Mul 15000)
  have hTot : S * 32 + S * 10500 + S * 2818 + S * 15000 + S * 7000 + S * 26000 ≤
      S * S * 200000 := by
    refine Nat.le_trans (Nat.le_trans ?_ (Nat.mul_le_mul_left S (baLe rfl : 61350 ≤ 200000)))
      (Nat.mul_le_mul_right 200000 (Nat.le_mul_of_pos_left S h1S))
    simp only [← Nat.mul_add]; exact Nat.le_refl _
  have hSplitRHS : S * S * (PStep + 300000) = S * S * PStep + S * S * 100000 + S * S * 200000 := by
    rw [Nat.mul_add (S * S) PStep (100000 + 200000), Nat.mul_add (S * S) 100000 200000, Nat.add_assoc]
  exact addBvMin_comb_helper N hm' hp3 hSumMin hP1 hP2 hP4 hs1 hs2 hs3 hs4 hTot hSplitRHS

/-- Pure `Nat` budget helper for `g0StarB_addBvMin_le_left`. -/
theorem addBvMin_le_left_arith (W W₁ W₂ N PStep : Nat) :
    ((((Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) +
        (W₁ + W₂ + 1) * 24500 + 26500) +
      ((N + 1) * (PStep + 3500) + PStep + 3500) + 8 * Nat.max W W₁) +
    (((W + 1) * 10500 + 10500) +
      (((N + 1) * (9000 + (PStep + 1500) + 1500) +
          9000 + (PStep + 1500) + 1500 + 2000) +
        N + N * 7 + (N * 1409 + 1401) + N + N * 7 + (N * 1409 + 1401)) +
      8 * Nat.max W W₂) + 1 + 10) + 1 + 2 ≤
    (W + W₁ + W₂ + N + 4) * (W + W₁ + W₂ + N + 4) * (PStep + 300000) :=
  addBvMin_le_left_arith_aux W W₁ W₂ N PStep (W + W₁ + W₂ + N + 4) rfl

/-- Accumulate `N` reflexive bit-equalities `bvEqListN u u N` in `G_0^*` (continuation style). -/
def g0StarB_bvEq_reflN {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u) (N BCont : Nat)
    {Γ Δ : List QForm} (dCont : GStarBounded 0 (bvEqListN u u N ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (N * 1409 + 1401) Γ Δ) :=
  g0StarBAccumCuts (bvBitEq u u) (isQFree_bvBitEq hu hu) 1400 7 BCont N
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hu k))
    (fun k _ =>
      (g0StarBRule (k := 1) ![bitAt u k] (baFin1 (isQFree_bitAt hu k))
        [] (BoolForm.iff (.var 0) (.var 0)) _ _ rfl (fun _ h => nomatch h)
        1 (Nat.le_refl 1) (baFin1 (Nat.le_of_eq (qSize_bitAt hu k)))
        (baLe rfl) (baLe rfl) (baRuleM rfl rfl)).castR rfl)
    dCont

private theorem addBvMin_le_left_eLe {W W₁ W₂ : Nat} {c cTot : QCircuit}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat} {hu : ∀ j, u j < c.size} {hv : ∀ j, v j < c.size}
    (hExt : (addBvMin c W u v hu hv).circuit.Extends cTot) :
    (addBvLeFlex c u v hu hv).circuit.Extends cTot := by
  let rLe := addBvLeFlex c u v hu hv
  dsimp only [addBvMin] at hExt
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rLe.ext)
  let rIte := addBvIte rLe.circuit W rLe.wire u v rLe.lt
    (fun j => Nat.lt_of_lt_of_le (hu j) h1) (fun j => Nat.lt_of_lt_of_le (hv j) h1)
  exact rLe.circuit.extends_trans (rLe.circuit.extends_of_logicExtends rIte.ext) hExt

private theorem addBvMin_le_left_orQF {n : Nat} {a c : QForm} (hEq : a = .fvar n)
    (hc : IsQFree c = true) : IsQFree (.or a c) = true := by
  subst hEq
  simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨trivial, hc.1⟩, ⟨trivial, hc.2⟩⟩

private theorem addBvMin_le_left_orSz {n : Nat} {a c : QForm} (hEq : a = .fvar n)
    (hc : qSize c = 1) : qSize (.or a c) ≤ 3 := by
  subst hEq
  simp only [qSize, hc]; exact Nat.le_refl 3

private theorem addBvMin_hwUV {W₁ W₂ N : Nat} {c cTot : QCircuit}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat} {hu : ∀ j, u j < c.size} {hv : ∀ j, v j < c.size}
    {eLe : (addBvLeFlex c u v hu hv).circuit.Extends cTot} (b : Nat) (Γ : List QForm)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) (hN : Nat.max W₁ W₂ ≤ N) :
    (((leChain_addBvLeFlex u v hu hv eLe b Γ hDef).extend (Nat.le_refl _) N hN).monoP
      (P₂ := 9000) (baLe rfl)).wire N = .fvar (b + (addBvLeFlex c u v hu hv).wire) := by
  have hm : N.min (W₁.max W₂) = W₁.max W₂ := Nat.min_eq_right hN
  dsimp only [LeChain.monoP, LeChain.extend]
  rw [hm]
  rfl

/-- `min(u, v) ≤ u` in `G_0^*` on any `LeChain` of length `N ≥ max W₁ W₂` when `W₂ ≤ W`. -/
def g0StarB_addBvMin_le_left {W W₁ W₂ N PStep : Nat} {c cTot : QCircuit}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat} {hu : ∀ j, u j < c.size} {hv : ∀ j, v j < c.size}
    (hW₂ : W₂ ≤ W) (hN : Nat.max W₁ W₂ ≤ N)
    (hExt : (addBvMin c W u v hu hv).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (ch : LeChain Γ (circuitBitVec b (addBvMin c W u v hu hv).wires) (circuitBitVec b u) N PStep) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((W + W₁ + W₂ + N + 4) * (W + W₁ + W₂ + N + 4) * (PStep + 300000)) Γ Δ) :=
  let rLe := addBvLeFlex c u v hu hv
  have eLe : rLe.circuit.Extends cTot := addBvMin_le_left_eLe hExt
  let minV := circuitBitVec b (addBvMin c W u v hu hv).wires
  let uV := circuitBitVec b u
  let vV := circuitBitVec b v
  have hMin := bitVecAtom_circuitBitVec b (addBvMin c W u v hu hv).wires
  have hU := bitVecAtom_circuitBitVec b u
  have hV := bitVecAtom_circuitBitVec b v
  let condF := QForm.fvar (b + rLe.wire)
  let ΓT := condF :: Γ
  let dTLeaf : GStarBounded 0 (bvEqList minV uV ++ ΓT) (ch.wire N :: Δ)
      (0 + polyCost ((N + 1) * (PStep + 3500) + PStep + 3500)
        (bvEqList minV uV ++ ΓT) (ch.wire N :: Δ)) :=
    (g0StarB_leRefl_of_bvEq hMin hU
      (ch.weaken (Γ' := bvEqList minV uV ++ ΓT)
        (fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      (Δ := Δ) (fun _ hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))).mono
      ((Nat.zero_add _).symm ▸ polyCost_mono_consR _ _ Δ (ch.wire N))
  let dTrue := (g0StarB_seq_bvEq hMin hU
    (fun B1 dB1 => g0StarB_addBvMin_true hW₂ hExt (Γ := ΓT) (Δ := ch.wire N :: Δ) B1
      (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ)) List.mem_cons_self dB1)
    dTLeaf).mono (Nat.zero_add _).le
  let ΓF := QForm.neg condF :: Γ
  let Γ0 := bvEqList minV vV ++ ΓF; let Γ1 := bvEqListN minV vV N ++ Γ0; let Γ2 := bvEqListN uV uV N ++ Γ1
  let hMem2 {φ} (h : φ ∈ ΓF) : φ ∈ Γ2 :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))
  let hDef2 : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ2 := fun _ h => hMem2 (List.mem_cons_of_mem _ (hDef _ h))
  let chUV := ((leChain_addBvLeFlex u v hu hv eLe b Γ2 hDef2).extend (Nat.le_refl _) N hN).monoP
    (P₂ := 9000) (baLe rfl)
  have hwUV : chUV.wire N = condF := addBvMin_hwUV b Γ2 hDef2 hN
  let chVU := (ch.weaken (Γ' := Γ2) (fun _ h => hMem2 (List.mem_cons_of_mem _ h))).congr hMin hU hV hU
    (fun _ hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    (fun _ hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
  let dTot := g0StarB_leTotal hU hV chUV chVU (Δ := ch.wire N :: Δ)
  let orF := QForm.or (chUV.wire N) (ch.wire N); let hwA := ch.wire_atom N (Nat.le_refl N)
  let dOrElim := g0StarBRuleR (k := 2) ![condF, ch.wire N] (baFin2 rfl hwA.1)
    [.or (.var 0) (.var 1), .neg (.var 0)] (.var 1) (orF :: Γ2) Δ rfl
    (baIn2 (hwUV ▸ List.mem_cons_self) (List.mem_cons_of_mem _ (hMem2 List.mem_cons_self)))
    1 (Nat.le_refl 1) (baFin2 (Nat.le_refl 1) hwA.2.le) (baLe rfl) (baLe rfl) (baRuleM rfl rfl)
  let dC0 := ((g0StarBCutPolyGen 3 (addBvMin_le_left_orQF hwUV hwA.1)
    (addBvMin_le_left_orSz hwUV hwA.2) dTot (dOrElim.castRPoly rfl)).mono
    (polyCost_mono (cut_or_budget_le ((N + 1) * (9000 + (PStep + 1500) + 1500) + 9000 + (PStep + 1500) + 1500))
      Γ2 (ch.wire N :: Δ))).dropAppendLPoly (K := N) (Q := N * 7)
    (Nat.le_of_eq (accumList_length _ N))
    (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hU hU k)))
  let dC1 := ((g0StarB_bvEq_reflN hU N _ dC0).mono
    (polyCost_add_self Γ1 (ch.wire N :: Δ))).dropAppendLPoly (K := N) (Q := N * 7)
    (Nat.le_of_eq (accumList_length _ N))
    (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hMin hV k)))
  let dFIn := ((g0StarB_bvEq_extend hMin hV N _
    (fun _ hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dC1).mono
    ((Nat.zero_add _).symm ▸ polyCost_add_self Γ0 (ch.wire N :: Δ)))
  let dFalse := (g0StarB_seq_bvEq hMin hV
    (fun B1 dB1 => g0StarB_addBvMin_false hW₂ hExt (Γ := ΓF) (Δ := ch.wire N :: Δ) B1
      (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ)) List.mem_cons_self dB1)
    dFIn).mono (Nat.zero_add _).le
  let dSplit := (g0StarB_caseSplit condF 1 rfl (Nat.le_refl 1) dTrue dFalse).dropRPoly hwA.2.le
  dSplit.mono (polyCost_mono (addBvMin_le_left_arith W W₁ W₂ N PStep) Γ Δ)

end PNP.S12ToG1Star
