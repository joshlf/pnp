import PNP.S12ToG1StarBussAxioms

/-!
# Propositional `addBvMin` Monotonicity, `G_1^*` Combinators, & `succFunc` Specification

This module provides the propositional `G_0^*` / `G_1^*` order, circuit-packing, and successor
machinery used to compile Buss's `BASIC` and `T¹₂` axioms (Krajíček and Pudlák 1990; Krajíček 1995):

1. **Section 1 — `addBvMin` Right Bound, Monotonicity, & `G_1^*` Combinators:**
   - Right bound `min(u, v) ≤ v` (`g0StarB_addBvMin_le_right`) and coordinatewise monotonicity
     `g0StarB_addBvMin_mono`.
   - Fresh `G_1^*` circuit allocation (`g1StarB_elimCircuitDef_auto`, `g1StarB_withLeChain`) and
     dual-`circuitSigma` disjunction packing (`g1StarB_proveDisjSigmaR`).
2. **Section 2 — Propositional `succFunc` Specification (`g0StarB_compileSucc_spec`):**
   - Top-down `compileLRNLoop` induction proving the full bitwise `bvSuccBit` specification of
     `BussS12Witnessing.succFunc` in polynomial-size `G_0^*`.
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

/-! ## Section 1: `addBvMin` Right Bound, Monotonicity, & `G_1^*` Combinators -/

/-- Linear combination helper for `addBvMin_le_right_arith_aux` with opaque summands. -/
private theorem addBvMin_right_comb_helper
    (W₂ K1a K1b TMinA TMinB1 c26 TP1 TP2 g1 g2 g3 c10 c14a c14b
     d1 d2 d3 d4 SP S18 S7 R7 R3 R1 RP R2 ROut : Nat)
    (uMinA : TMinA ≤ R7) (uMinB : TMinB1 + c26 ≤ R3) (uMinS : R7 + R3 = R1)
    (uP1 : TP1 ≤ SP + SP + S18)
    (uP2 : TP2 ≤ SP + SP + S7)
    (uP4 : SP + SP + SP + SP ≤ RP)
    (k1 : (W₂ + W₂ * 7 + K1a + K1a * 7) + g1 + g2 ≤ d1)
    (k2 : g3 ≤ d2)
    (k3 : c14a + c14b ≤ d3)
    (k4 : c10 + 1401 + 1401 + 1 + 10 + 1 + 2 ≤ d4)
    (kT : d1 + d2 + d3 + d4 + S18 + S7 ≤ R2)
    (uEq : ROut = RP + R1 + R2) :
    ((((TMinA + TMinB1 + c26) +
        (TP1 + W₂ + W₂ * 7 + (c14a + 1401) + K1a + K1a * 7 + (c14b + 1401)) + g1) +
      ((g3 + c10) + TP2 + g2) + 1 + 10) + 1 + 2) ≤ ROut := by
  have hSub : K1b = K1b := rfl
  clear hSub
  omega

/-- Auxiliary `Nat` budget bound for `g0StarB_addBvMin_le_right` with opaque `S`. -/
theorem addBvMin_le_right_arith_aux (W W₁ W₂ N PStep S : Nat)
    (hSEq : W + W₁ + W₂ + N + 4 = S) :
    (((((Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) +
          (W₁ + W₂ + 1) * 24500 + 26500) +
        ((((N + 1) * (9000 + PStep + 12000) + 9000 + PStep + 12000) +
          W₂ + W₂ * 7 + (W₂ * 1409 + 1401)) +
          Nat.max W₁ W + Nat.max W₁ W * 7 + (Nat.max W W₁ * 1409 + 1401)) +
        8 * Nat.max W W₁) +
      (((W + 1) * 10500 + 10500) +
        ((N + 1) * (PStep + 3500) + PStep + 3500) +
        8 * Nat.max W W₂) + 1 + 10) + 1 + 2) ≤
    S * S * (PStep + 300000) := by
  have hS4 : 4 ≤ S := by omega
  have h1S : 1 ≤ S := by omega
  have hm1 : Nat.max W W₁ ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm1s : Nat.max W₁ W ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max W W₂ ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hN1 : N + 1 ≤ S := by omega
  have hW2S : W₂ ≤ S := by omega
  have hW12 : W₁ + W₂ + 1 ≤ S := by omega
  have hMW1 : Nat.max W W₁ + 1 ≤ 2 * S := by omega
  have hW1 : W + 1 ≤ S := by omega
  have h4SS : 4 * S ≤ S * S := Nat.mul_le_mul_right S hS4
  have hp : (W₁ + W₂ + 1) * 24500 + 26500 ≤ S * 35000 := by
    have h26 : 26500 ≤ S * 10500 := by
      rw [Nat.mul_comm S 10500]
      exact Nat.le_trans (Nat.le_of_ble_eq_true rfl : 26500 ≤ 42000)
        (by
          have hc0 : (10500 : Nat) * 4 = 42000 := rfl
          rw [← hc0]
          exact Nat.mul_le_mul_left 10500 hS4)
    have h24 := Nat.mul_le_mul_right 24500 hW12
    have hs : S * 24500 + S * 10500 = S * 35000 := by
      have hc0 : (24500 : Nat) + 10500 = 35000 := rfl
      rw [← Nat.mul_add, hc0]
    exact Nat.le_trans (Nat.add_le_add h24 h26) (Nat.le_of_eq hs)
  have hm' : (Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) ≤ S * S * 70000 := by
    have hm : (Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) ≤ (2 * S) * (S * 35000) :=
      Nat.mul_le_mul hMW1 hp
    have hmEq : (2 * S) * (S * 35000) = S * S * 70000 := by
      have hc0 : (2 : Nat) * 35000 = 70000 := rfl
      calc (2 * S) * (S * 35000)
          = S * (2 * (S * 35000)) := by rw [Nat.mul_comm 2 S, Nat.mul_assoc]
        _ = S * (S * (2 * 35000)) := by
              rw [← Nat.mul_assoc 2 S 35000, Nat.mul_comm 2 S, Nat.mul_assoc S 2 35000]
        _ = S * S * 70000 := by rw [hc0, ← Nat.mul_assoc S S 70000]
    exact Nat.le_trans hm (Nat.le_of_eq hmEq)
  have hp3 : (W₁ + W₂ + 1) * 24500 + 26500 ≤ S * S * 30000 := by
    have h1 : S * 35000 ≤ (4 * S) * 10000 := by
      have hc0 : (4 : Nat) * 10000 = 40000 := rfl
      rw [Nat.mul_comm 4 S, Nat.mul_assoc, hc0]
      exact Nat.mul_le_mul_left S (Nat.le_of_ble_eq_true rfl)
    exact Nat.le_trans hp (Nat.le_trans h1 (Nat.mul_le_mul h4SS (Nat.le_of_ble_eq_true rfl)))
  have hSumMin : S * S * 70000 + S * S * 30000 = S * S * 100000 := by
    have hc0 : (70000 : Nat) + 30000 = 100000 := rfl
    rw [← Nat.mul_add, hc0]
  have hP1 : (N + 1) * (9000 + PStep + 12000) + 9000 + PStep + 12000 ≤
      S * PStep + S * PStep + S * 42000 := by
    have hrw : 9000 + PStep + 12000 = PStep + 21000 :=
      (fun (c9 c12 c21 : Nat) (h : c9 + c12 = c21) =>
        (by clear hSumMin hp3 hm' hp hSEq h4SS hW1 hMW1 hW12 hW2S hN1 hm2 hm1s hm1 h1S hS4; omega :
          c9 + PStep + c12 = PStep + c21))
        9000 12000 21000 rfl
    rw [hrw, Nat.mul_add (N + 1) PStep 21000]
    have ha := Nat.mul_le_mul_right PStep hN1
    have hb : PStep ≤ S * PStep := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right PStep h1S
    have hc : (N + 1) * 21000 + 21000 ≤ S * 42000 := by
      have c1 := Nat.mul_le_mul_right 21000 hN1
      have c2 : 21000 ≤ S * 21000 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 21000 h1S
      have hc0 : (21000 : Nat) + 21000 = 42000 := rfl
      have cs : S * 21000 + S * 21000 = S * 42000 := by rw [← Nat.mul_add, hc0]
      exact Nat.le_trans (Nat.add_le_add c1 c2) (Nat.le_of_eq cs)
    exact (fun (x y z w a9 a12 a21 : Nat) (hs : a9 + a12 = a21)
        (h1 : x ≤ y) (h2 : PStep ≤ y) (h3 : z + a21 ≤ w) =>
      (by
        clear hSumMin hp3 hm' hp hSEq hrw ha hb hc h4SS hW1 hMW1 hW12 hW2S hN1 hm2 hm1s hm1 h1S hS4
        omega :
        x + z + a9 + PStep + a12 ≤ y + y + w))
      ((N + 1) * PStep) (S * PStep) ((N + 1) * 21000) (S * 42000) 9000 12000 21000 rfl ha hb hc
  have hP2 : (N + 1) * (PStep + 3500) + PStep + 3500 ≤ S * PStep + S * PStep + S * 7000 := by
    rw [Nat.mul_add (N + 1) PStep 3500]
    have ha := Nat.mul_le_mul_right PStep hN1
    have hb : PStep ≤ S * PStep := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right PStep h1S
    have hc : (N + 1) * 3500 + 3500 ≤ S * 7000 := by
      have c1 := Nat.mul_le_mul_right 3500 hN1
      have c2 : 3500 ≤ S * 3500 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 3500 h1S
      have hc0 : (3500 : Nat) + 3500 = 7000 := rfl
      have cs : S * 3500 + S * 3500 = S * 7000 := by rw [← Nat.mul_add, hc0]
      exact Nat.le_trans (Nat.add_le_add c1 c2) (Nat.le_of_eq cs)
    exact (fun (x y z w c0 : Nat) (h1 : x ≤ y) (h2 : PStep ≤ y) (h3 : z + c0 ≤ w) =>
      (by
        clear hP1 hSumMin hp3 hm' hp hSEq h4SS hW1 hMW1 hW12 hW2S hN1 hm2 hm1s hm1 h1S hS4 ha hb hc
        omega :
        x + z + PStep + c0 ≤ y + y + w))
      ((N + 1) * PStep) (S * PStep) ((N + 1) * 3500) (S * 7000) 3500 ha hb hc
  have hP4 : S * PStep + S * PStep + S * PStep + S * PStep ≤ S * S * PStep := by
    have h4 : S * PStep + S * PStep + S * PStep + S * PStep = (4 * S) * PStep := by
      have hs : S + S + S + S = 4 * S := by
        clear hP2 hP1 hSumMin hp3 hm' hp h4SS hW1 hMW1 hW12 hW2S hN1 hm2 hm1s hm1 h1S hS4 hSEq; omega
      simp only [← Nat.add_mul, hs]
    rw [h4]; exact Nat.mul_le_mul_right PStep h4SS
  have hs1 : (W₂ + W₂ * 7 + Nat.max W₁ W + Nat.max W₁ W * 7) +
      8 * Nat.max W W₁ + 8 * Nat.max W W₂ ≤ S * 32 := by
    clear hP4 hP2 hP1 hSumMin hp3 hm' hp h4SS hW1 hMW1 hW12 hN1 h1S hS4
    omega
  have hs2 : (W + 1) * 10500 ≤ S * 10500 := Nat.mul_le_mul_right 10500 hW1
  have hs3 : W₂ * 1409 + Nat.max W W₁ * 1409 ≤ S * 2818 := by
    have ha := Nat.mul_le_mul_right 1409 hW2S
    have hb := Nat.mul_le_mul_right 1409 hm1
    have hc0 : (1409 : Nat) + 1409 = 2818 := rfl
    have hs : S * 1409 + S * 1409 = S * 2818 := by rw [← Nat.mul_add, hc0]
    exact Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_eq hs)
  have hs4 : 10500 + 1401 + 1401 + 1 + 10 + 1 + 2 ≤ S * 15000 := by
    have hc0 : (10500 : Nat) + 1401 + 1401 + 1 + 10 + 1 + 2 = 13316 := rfl
    have hc : 10500 + 1401 + 1401 + 1 + 10 + 1 + 2 ≤ 15000 := by
      rw [hc0]; exact Nat.le_of_ble_eq_true rfl
    exact Nat.le_trans hc (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 15000 h1S)
  have hTot : S * 32 + S * 10500 + S * 2818 + S * 15000 + S * 42000 + S * 7000 ≤
      S * S * 200000 := by
    have hc0 : (32 : Nat) + 10500 + 2818 + 15000 + 42000 + 7000 = 77350 := rfl
    have hEq : S * 32 + S * 10500 + S * 2818 + S * 15000 + S * 42000 + S * 7000 =
        S * 77350 := by simp only [← Nat.mul_add, hc0]
    have h1 : S * 77350 ≤ S * 200000 :=
      Nat.mul_le_mul_left S (Nat.le_of_ble_eq_true rfl)
    have h2 : S * 200000 ≤ (S * S) * 200000 :=
      Nat.mul_le_mul_right 200000 (Nat.le_mul_of_pos_left S h1S)
    exact Nat.le_trans (Nat.le_of_eq hEq) (Nat.le_trans h1 h2)
  have hSplitRHS : S * S * (PStep + 300000) =
      S * S * PStep + S * S * 100000 + S * S * 200000 := by
    rw [Nat.mul_add (S * S) PStep 300000]
    have hc0 : (100000 : Nat) + 200000 = 300000 := rfl
    have h3 : S * S * 100000 + S * S * 200000 = S * S * 300000 := by rw [← Nat.mul_add, hc0]
    rw [← h3, Nat.add_assoc]
  exact addBvMin_right_comb_helper W₂ (Nat.max W₁ W) (Nat.max W W₁)
    ((Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500))
    ((W₁ + W₂ + 1) * 24500) 26500
    ((N + 1) * (9000 + PStep + 12000) + 9000 + PStep + 12000)
    ((N + 1) * (PStep + 3500) + PStep + 3500)
    (8 * Nat.max W W₁) (8 * Nat.max W W₂) ((W + 1) * 10500) 10500
    (W₂ * 1409) (Nat.max W W₁ * 1409)
    (S * 32) (S * 10500) (S * 2818) (S * 15000)
    (S * PStep) (S * 42000) (S * 7000)
    (S * S * 70000) (S * S * 30000) (S * S * 100000) (S * S * PStep) (S * S * 200000)
    (S * S * (PStep + 300000))
    hm' hp3 hSumMin hP1 hP2 hP4 hs1 hs2 hs3 hs4 hTot hSplitRHS

/-- Pure `Nat` budget helper for `g0StarB_addBvMin_le_right`. -/
theorem addBvMin_le_right_arith (W W₁ W₂ N PStep : Nat) :
    (((((Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) +
          (W₁ + W₂ + 1) * 24500 + 26500) +
        ((((N + 1) * (9000 + PStep + 12000) + 9000 + PStep + 12000) +
          W₂ + W₂ * 7 + (W₂ * 1409 + 1401)) +
          Nat.max W₁ W + Nat.max W₁ W * 7 + (Nat.max W W₁ * 1409 + 1401)) +
        8 * Nat.max W W₁) +
      (((W + 1) * 10500 + 10500) +
        ((N + 1) * (PStep + 3500) + PStep + 3500) +
        8 * Nat.max W W₂) + 1 + 10) + 1 + 2) ≤
    (W + W₁ + W₂ + N + 4) * (W + W₁ + W₂ + N + 4) * (PStep + 300000) :=
  addBvMin_le_right_arith_aux W W₁ W₂ N PStep (W + W₁ + W₂ + N + 4) rfl

/-- `min(u, v) ≤ v` in `G_0^*` on any `LeChain` of length `N ≥ max W₁ W₂` when `W₂ ≤ W`. -/
def g0StarB_addBvMin_le_right {W W₁ W₂ N PStep : Nat} {c cTot : QCircuit}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat} {hu : ∀ j, u j < c.size} {hv : ∀ j, v j < c.size}
    (hW₂ : W₂ ≤ W) (hN : Nat.max W₁ W₂ ≤ N)
    (hExt : (addBvMin c W u v hu hv).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (ch : LeChain Γ (circuitBitVec b (addBvMin c W u v hu hv).wires) (circuitBitVec b v) N PStep) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((W + W₁ + W₂ + N + 4) * (W + W₁ + W₂ + N + 4) * (PStep + 300000)) Γ Δ) := by
  let rLe := addBvLeFlex c u v hu hv
  have eLe : rLe.circuit.Extends cTot := by
    dsimp only [addBvMin] at hExt
    let h1 := c.size_le_of_extends (c.extends_of_logicExtends rLe.ext)
    let rIte := addBvIte rLe.circuit W rLe.wire u v rLe.lt
      (fun j => Nat.lt_of_lt_of_le (hu j) h1) (fun j => Nat.lt_of_lt_of_le (hv j) h1)
    exact rLe.circuit.extends_trans (rLe.circuit.extends_of_logicExtends rIte.ext) hExt
  let minV := circuitBitVec b (addBvMin c W u v hu hv).wires
  let uV := circuitBitVec b u
  let vV := circuitBitVec b v
  have hMin := bitVecAtom_circuitBitVec b (addBvMin c W u v hu hv).wires
  have hU := bitVecAtom_circuitBitVec b u
  have hV := bitVecAtom_circuitBitVec b v
  let condF := QForm.fvar (b + rLe.wire)
  let ΓT := condF :: Γ
  let dTIn : GStarBounded 0 (bvEqList minV uV ++ ΓT) (ch.wire N :: Δ)
      (0 + polyCost ((((N + 1) * (9000 + PStep + 12000) + 9000 + PStep + 12000) +
          W₂ + W₂ * 7 + (W₂ * 1409 + 1401)) +
        Nat.max W₁ W + Nat.max W₁ W * 7 + (Nat.max W W₁ * 1409 + 1401))
        (bvEqList minV uV ++ ΓT) (ch.wire N :: Δ)) := by
    let Γ0 := bvEqList minV uV ++ ΓT
    let Γ1 := bvEqList uV minV ++ Γ0
    let Γ2 := bvEqListN vV vV W₂ ++ Γ1
    let chUV := ((leChain_addBvLeFlex u v hu hv eLe b Γ2
      (fun φ hφ => List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_cons_of_mem _ (hDef φ hφ)))))).extend
      (Nat.le_refl _) N hN).monoP (P₂ := 9000) (Nat.le_of_ble_eq_true rfl)
    have hwUV : chUV.wire N = condF := by
      have hm : N.min (W₁.max W₂) = W₁.max W₂ := by simp only [Nat.min_def]; split <;> omega
      dsimp only [chUV, LeChain.monoP, LeChain.extend]; rw [hm]; rfl
    have hmW2 : W₂.max W₂ = W₂ := Nat.max_self W₂
    let dCongr := (g0StarB_leCongr_mp hU hV hMin hV chUV
      (ch.weaken (Γ' := Γ2)
        (fun _ h => List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_cons_of_mem _ h)))))
      (by rw [hwUV]; exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ List.mem_cons_self)))
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ (by rw [hmW2] at hk; exact hk)))
      (Δ := Δ)).mono (polyCost_mono_consR _ _ Δ (ch.wire N))
      |>.dropAppendLPoly (K := W₂) (Q := W₂ * 7)
      (Nat.le_of_eq (accumList_length _ W₂))
      (qListSize_accumList_le _ 7 W₂ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hV hV k)))
    let dReflV := ((g0StarB_bvEq_reflN hV W₂ _ dCongr).mono
      (polyCost_add_self Γ1 (ch.wire N :: Δ))).dropAppendLPoly
      (K := Nat.max W₁ W) (Q := Nat.max W₁ W * 7)
      (Nat.le_of_eq (accumList_length _ _))
      (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hU hMin k)))
    exact (g0StarB_bvEq_symm hMin hU Γ0 (ch.wire N :: Δ) _
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dReflV).mono
      (by
        rw [Nat.zero_add]
        exact polyCost_add_self Γ0 (ch.wire N :: Δ))
  let dTrue := (g0StarB_seq_bvEq hMin hU
    (fun B1 dB1 => g0StarB_addBvMin_true hW₂ hExt (Γ := ΓT) (Δ := ch.wire N :: Δ) B1
      (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ)) List.mem_cons_self dB1)
    dTIn).mono (Nat.zero_add _).le
  let ΓF := QForm.neg condF :: Γ
  let dFLeaf : GStarBounded 0 (bvEqList minV vV ++ ΓF) (ch.wire N :: Δ)
      (0 + polyCost ((N + 1) * (PStep + 3500) + PStep + 3500)
        (bvEqList minV vV ++ ΓF) (ch.wire N :: Δ)) :=
    (g0StarB_leRefl_of_bvEq hMin hV
      (ch.weaken (Γ' := bvEqList minV vV ++ ΓF)
        (fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      (Δ := Δ) (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))).mono
      (by
        rw [Nat.zero_add]
        exact polyCost_mono_consR _ _ Δ (ch.wire N))
  let dFalse := (g0StarB_seq_bvEq hMin hV
    (fun B1 dB1 => g0StarB_addBvMin_false hW₂ hExt (Γ := ΓF) (Δ := ch.wire N :: Δ) B1
      (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ)) List.mem_cons_self dB1)
    dFLeaf).mono (Nat.zero_add _).le
  let dSplit := (g0StarB_caseSplit condF 1 rfl (Nat.le_refl 1) dTrue dFalse).dropRPoly
    (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
  exact dSplit.mono (polyCost_mono (addBvMin_le_right_arith W W₁ W₂ N PStep) Γ Δ)

/-- Constant cut overhead bound `Base + (400 * 1 + 1000) + 5 + 5 ≤ Base + 2000`. -/
private theorem cut_imp5_budget_le (Base : Nat) :
    Base + (400 * 1 + 1000) + 5 + 5 ≤ Base + 2000 := by
  rw [Nat.add_assoc Base (400 * 1 + 1000) 5, Nat.add_assoc Base (400 * 1 + 1000 + 5) 5]
  have hc0 : (400 : Nat) * 1 + 1000 = 1400 := rfl
  have hc1 : (1400 : Nat) + 5 = 1405 := rfl
  have hc2 : (1405 : Nat) + 5 = 1410 := rfl
  have hEq : 400 * 1 + 1000 + 5 + 5 = 1410 := by rw [hc0, hc1, hc2]
  exact Nat.add_le_add_left
    (Nat.le_trans (Nat.le_of_eq hEq) (Nat.le_of_ble_eq_true rfl)) Base

/-- Linear budget combiner for a single branch of `g0StarB_addBvMin_mono`. -/
private theorem addBvMin_mono_branch_comb
    (TMin1 TMin2 TBody g1 g2 RMin1 RMin2 RBody RRest ROut : Nat)
    (h1 : TMin1 ≤ RMin1) (h2 : TMin2 ≤ RMin2) (h3 : TBody ≤ RBody)
    (h4 : g1 + g2 ≤ RRest) (hEq : RMin1 + RMin2 + RBody + RRest = ROut) :
    TMin1 + (TMin2 + TBody + g2) + g1 ≤ ROut := by
  omega

/-- Linear budget combiner for the 4-way case split of `g0StarB_addBvMin_mono`. -/
private theorem addBvMin_mono_split_comb
    (B ROut C1200 : Nat)
    (hB : B + B + B + B + C1200 ≤ ROut) (hC : 1 + 10 + 1 + 10 + 1 + 10 + 1 + 2 ≤ C1200) :
    ((B + B + 1 + 10) + (B + B + 1 + 10) + 1 + 10) + 1 + 2 ≤ ROut := by
  omega

/-- Equality-chained inequality helper avoiding `Eq.ndrec` / `kabstract` on large constants. -/
private theorem le_of_le_eq {A B C : Nat} (h1 : A ≤ B) (h2 : B = C) : A ≤ C := by
  omega

/-- Sum-bound helper avoiding `Eq.ndrec` / `kabstract` on large `Nat` constants. -/
private theorem le_add_of_eq {A B R1 R2 R : Nat} (h1 : A ≤ R1) (h2 : B ≤ R2)
    (hS : R1 + R2 = R) : A + B ≤ R := by
  omega

/-- Left-associated three-term sum-bound helper avoiding Peano `isDefEq` unfolding. -/
private theorem le_add3_of_eq {X Y Z R1 R2 R : Nat} (h1 : X ≤ R1) (h2 : Y + Z ≤ R2)
    (hS : R1 + R2 = R) : X + Y + Z ≤ R := by
  omega

/-- Commuting cut-step budget helper avoiding `rw`/`kabstract` on large constants. -/
private theorem cut_imp5_comm_budget_le (N PV POut C9 C15 C7 C20 : Nat)
    (hC : (400 * 1 + 1000) + 5 + 5 ≤ C20) :
    ((N + 1) * (C9 + PV + (POut + C15) + C7) + C9 + PV + (POut + C15) + C7) +
      (400 * 1 + 1000) + 5 + 5 ≤
    ((N + 1) * (PV + C9 + (POut + C15) + C7) + PV + C9 + (POut + C15) + C7) + C20 := by
  have hm : (N + 1) * (C9 + PV + (POut + C15) + C7) =
      (N + 1) * (PV + C9 + (POut + C15) + C7) :=
    congrArg ((N + 1) * ·) (by omega)
  omega

/-- Linear budget helper for `TCongr` in `addBvMin_mono_branch_arith` with opaque constants. -/
private theorem tcongr_comb_helper
    (N PU PV POut x y z c26 c28 c14 n7 s1409 s26 s31 s28 rP r60 rOut : Nat)
    (u0 : x + z = (N + 1) * (PU + PV + POut + c26))
    (u1 : x ≤ y) (u2 : PU + PV + POut ≤ y) (uP : y + y ≤ rP)
    (v1 : z ≤ s26) (v2 : c28 + c14 + c14 ≤ s31)
    (v3a : N + N * 7 + N + N * 7 ≤ n7)
    (v3b : n7 + s1409 + s1409 ≤ s28)
    (v3c : N * 1409 ≤ s1409)
    (vS : s26 + s31 + s28 ≤ r60)
    (uOut : rP + r60 = rOut) :
    ((N + 1) * (PU + PV + POut + c26) + PU + PV + POut + c28) +
      N + N * 7 + (N * 1409 + c14) + N + N * 7 + (N * 1409 + c14) ≤ rOut := by
  have d1 := v3c
  clear v3c
  generalize N * 1409 = m14 at d1 ⊢
  omega

/-- Fast `< 300`-step bound `9000 + 1500 + 7100 ≤ 26000` avoiding unary `Nat.ble` depth. -/
private theorem c9_15_7_le_26 : 9000 + 1500 + 7100 ≤ 26000 := by
  change 90 * 100 + 15 * 100 + 71 * 100 ≤ 260 * 100
  simp only [← Nat.add_mul]
  exact Nat.mul_le_mul_right 100 (by decide)

/-- Fast `< 300`-step bound `9000 + 1500 + 7100 + 2000 ≤ 28000` avoiding unary `Nat.ble` depth. -/
private theorem c9_15_7_20_le_28 : 9000 + 1500 + 7100 + 2000 ≤ 28000 := by
  change 90 * 100 + 15 * 100 + 71 * 100 + 20 * 100 ≤ 280 * 100
  simp only [← Nat.add_mul]
  exact Nat.mul_le_mul_right 100 (by decide)

/-- Core step budget helper for the 4 cases of `g0StarB_addBvMin_mono` with opaque constants. -/
private theorem mono_core_budget_le
    (N PU PV POut PSub C14 C15 C7 C20 C26 C28 : Nat)
    (hSub : PSub ≤ PU + PV)
    (h1 : C14 + C15 + C7 ≤ C26)
    (h2 : C14 + C15 + C7 + C20 ≤ C28) :
    (N + 1) * (PSub + C14 + (POut + C15) + C7) + PSub + C14 + (POut + C15) + C7 + C20 ≤
      (N + 1) * (PU + PV + POut + C26) + PU + PV + POut + C28 := by
  have hm : (N + 1) * (PSub + C14 + (POut + C15) + C7) ≤
      (N + 1) * (PU + PV + POut + C26) :=
    Nat.mul_le_mul_left (N + 1) (by omega)
  omega

/-- Single `addBvMin_true` budget bound with opaque `S`. -/
private theorem min_true_le_ss100k (W W₁ W₂ S : Nat)
    (hS4 : 4 ≤ S) (hMW : Nat.max W W₁ + 1 ≤ 2 * S) (hW12 : W₁ + W₂ + 1 ≤ S) :
    (Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) +
      (W₁ + W₂ + 1) * 24500 + 26500 ≤ S * S * 100000 := by
  have h4SS : 4 * S ≤ S * S := Nat.mul_le_mul_right S hS4
  have hp : (W₁ + W₂ + 1) * 24500 + 26500 ≤ S * 35000 := by
    have h26 : 26500 ≤ S * 10500 := by
      rw [Nat.mul_comm S 10500]
      exact Nat.le_trans (Nat.le_of_ble_eq_true rfl : 26500 ≤ 42000)
        (by
          have hc0 : (10500 : Nat) * 4 = 42000 := rfl
          rw [← hc0]; exact Nat.mul_le_mul_left 10500 hS4)
    have h24 := Nat.mul_le_mul_right 24500 hW12
    have hs : S * 24500 + S * 10500 = S * 35000 := by
      have hc0 : (24500 : Nat) + 10500 = 35000 := rfl
      rw [← Nat.mul_add, hc0]
    exact le_add_of_eq h24 h26 hs
  have hm : (Nat.max W W₁ + 1) * ((W₁ + W₂ + 1) * 24500 + 26500) ≤ S * S * 70000 := by
    have hm0 := Nat.mul_le_mul hMW hp
    have hmEq : (2 * S) * (S * 35000) = S * S * 70000 := by
      have hc0 : (2 : Nat) * 35000 = 70000 := rfl
      calc (2 * S) * (S * 35000)
          = S * (2 * (S * 35000)) := by rw [Nat.mul_comm 2 S, Nat.mul_assoc]
        _ = S * (S * (2 * 35000)) := by
              rw [← Nat.mul_assoc 2 S 35000, Nat.mul_comm 2 S, Nat.mul_assoc S 2 35000]
        _ = S * S * 70000 := by rw [hc0, ← Nat.mul_assoc S S 70000]
    exact le_of_le_eq hm0 hmEq
  have hp3 : (W₁ + W₂ + 1) * 24500 + 26500 ≤ S * S * 30000 := by
    have h1 : S * 35000 ≤ (4 * S) * 10000 := by
      have hc0 : (4 : Nat) * 10000 = 40000 := rfl
      rw [Nat.mul_comm 4 S, Nat.mul_assoc, hc0]
      exact Nat.mul_le_mul_left S (Nat.le_of_ble_eq_true rfl)
    exact Nat.le_trans hp (Nat.le_trans h1 (Nat.mul_le_mul h4SS (Nat.le_of_ble_eq_true rfl)))
  have hSum : S * S * 70000 + S * S * 30000 = S * S * 100000 := by
    have hc0 : (70000 : Nat) + 30000 = 100000 := rfl
    rw [← Nat.mul_add, hc0]
  exact le_add3_of_eq hm hp3 hSum

/-- Single `addBvMin_false` budget bound with opaque `S`. -/
private theorem min_false_le_ss100k (W S : Nat) (h1S : 1 ≤ S) (hW : W + 1 ≤ S) :
    (W + 1) * 10500 + 10500 ≤ S * S * 100000 := by
  have h1 := Nat.mul_le_mul_right 10500 hW
  have h2 : 10500 ≤ S * 10500 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 10500 h1S
  have hc0 : (10500 : Nat) + 10500 = 21000 := rfl
  have hs : S * 10500 + S * 10500 = S * 21000 := by rw [← Nat.mul_add, hc0]
  have h12 := le_add_of_eq h1 h2 hs
  have h3 : S * 21000 ≤ S * 100000 := Nat.mul_le_mul_left S (Nat.le_of_ble_eq_true rfl)
  have h4 : S * 100000 ≤ (S * S) * 100000 :=
    Nat.mul_le_mul_right 100000 (Nat.le_mul_of_pos_left S h1S)
  exact Nat.le_trans h12 (Nat.le_trans h3 h4)

/-- Auxiliary `Nat` branch bound for `g0StarB_addBvMin_mono` with opaque `S`. -/
private theorem addBvMin_mono_branch_arith
    (Wa W₁a W₂a Wb W₁b W₂b N PU PV POut S : Nat)
    (hSEq : Wa + W₁a + W₂a + Wb + W₁b + W₂b + N + 4 = S) :
    ((Nat.max Wa W₁a + 1) * ((W₁a + W₂a + 1) * 24500 + 26500) +
      (W₁a + W₂a + 1) * 24500 + 26500 ≤ S * S * 100000) ∧
    ((Wa + 1) * 10500 + 10500 ≤ S * S * 100000) ∧
    ((Nat.max Wb W₁b + 1) * ((W₁b + W₂b + 1) * 24500 + 26500) +
      (W₁b + W₂b + 1) * 24500 + 26500 ≤ S * S * 100000) ∧
    ((Wb + 1) * 10500 + 10500 ≤ S * S * 100000) ∧
    (((N + 1) * (PU + PV + POut + 26000) + PU + PV + POut + 28000) +
      N + N * 7 + (N * 1409 + 1401) + N + N * 7 + (N * 1409 + 1401) ≤
      S * S * (PU + PV + POut + 60000)) := by
  have hS4 : 4 ≤ S := by omega
  have h1S : 1 ≤ S := by omega
  have h4SS : 4 * S ≤ S * S := Nat.mul_le_mul_right S hS4
  have h1T := min_true_le_ss100k Wa W₁a W₂a S hS4
    (by have : Nat.max Wa W₁a ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩; omega) (by omega)
  have h2T := min_true_le_ss100k Wb W₁b W₂b S hS4
    (by have : Nat.max Wb W₁b ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩; omega) (by omega)
  have h1F := min_false_le_ss100k Wa S h1S (by omega)
  have h2F := min_false_le_ss100k Wb S h1S (by omega)
  refine ⟨h1T, h1F, h2T, h2F, ?_⟩
  have hN1 : N + 1 ≤ S := by omega
  have hNS : N ≤ S := by omega
  have ha := Nat.mul_le_mul_right (PU + PV + POut) hN1
  have hb : PU + PV + POut ≤ S * (PU + PV + POut) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (PU + PV + POut) h1S
  have hPS : S * (PU + PV + POut) + S * (PU + PV + POut) ≤ S * S * (PU + PV + POut) := by
    have h2S : S + S ≤ S * S := by
      have h4 : S + S ≤ 4 * S := by clear h2F h1F h2T h1T h4SS; omega
      exact Nat.le_trans h4 h4SS
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right (PU + PV + POut) h2S
  have hc1 := Nat.mul_le_mul_right 26000 hN1
  have hc2 : 28000 + 1401 + 1401 ≤ S * 31000 := by
    have hc0 : (28000 : Nat) + 1401 + 1401 = 30802 := rfl
    have hle : 28000 + 1401 + 1401 ≤ 31000 := by rw [hc0]; exact Nat.le_of_ble_eq_true rfl
    exact Nat.le_trans hle (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 31000 h1S)
  have hc3a : N + N * 7 + N + N * 7 ≤ S * 16 := by
    clear hPS hb ha hc1 hc2 h2F h1F h2T h1T h4SS
    omega
  have hc3b : S * 16 + S * 1409 + S * 1409 ≤ S * 2834 := by
    have hc0 : (16 : Nat) + 1409 + 1409 = 2834 := rfl
    have hs : S * 16 + S * 1409 + S * 1409 = S * 2834 := by simp only [← Nat.mul_add, hc0]
    exact le_of_le_eq (Nat.le_refl _) hs
  have hc3c : N * 1409 ≤ S * 1409 := Nat.mul_le_mul_right 1409 hNS
  have hRestS : S * 26000 + S * 31000 + S * 2834 ≤ S * S * 60000 := by
    have hc0 : (26000 : Nat) + 31000 + 2834 = 59834 := rfl
    have hs : S * 26000 + S * 31000 + S * 2834 = S * 59834 := by simp only [← Nat.mul_add, hc0]
    have h1 : S * 59834 ≤ S * 60000 := Nat.mul_le_mul_left S (Nat.le_of_ble_eq_true rfl)
    have h2 : S * 60000 ≤ (S * S) * 60000 :=
      Nat.mul_le_mul_right 60000 (Nat.le_mul_of_pos_left S h1S)
    exact Nat.le_trans (le_of_le_eq (Nat.le_refl _) hs) (Nat.le_trans h1 h2)
  exact tcongr_comb_helper N PU PV POut
    ((N + 1) * (PU + PV + POut)) (S * (PU + PV + POut)) ((N + 1) * 26000)
    26000 28000 1401 (S * 16) (S * 1409)
    (S * 26000) (S * 31000) (S * 2834)
    (S * S * (PU + PV + POut)) (S * S * 60000) (S * S * (PU + PV + POut + 60000))
    (Nat.mul_add (N + 1) (PU + PV + POut) 26000).symm
    ha hb hPS hc1 hc2 hc3a hc3b hc3c hRestS
    (Nat.mul_add (S * S) (PU + PV + POut) 60000).symm

/-- Cast both the succedent head and its occurrence inside `polyCost` simultaneously. -/
private def GStarBounded.castHeadR {r P : Nat} {Γ Δ : List QForm} {A B : QForm}
    (h : A = B) (d : GStarBounded r Γ (A :: Δ) (polyCost P Γ (A :: Δ))) :
    GStarBounded r Γ (B :: Δ) (polyCost P Γ (B :: Δ)) :=
  h ▸ d

/-- Coordinatewise monotonicity `u₁ ≤ u₂ ∧ v₁ ≤ v₂ ⊢ min(u₁, v₁) ≤ min(u₂, v₂)` in `G_0^*`. -/
def g0StarB_addBvMin_mono {Wa W₁a W₂a Wb W₁b W₂b N PU PV POut : Nat}
    {ca cb cTa cTb : QCircuit}
    {u₁ : Fin W₁a → Nat} {v₁ : Fin W₂a → Nat} {hu₁ : ∀ j, u₁ j < ca.size} {hv₁ : ∀ j, v₁ j < ca.size}
    {u₂ : Fin W₁b → Nat} {v₂ : Fin W₂b → Nat} {hu₂ : ∀ j, u₂ j < cb.size} {hv₂ : ∀ j, v₂ j < cb.size}
    (hW₂a : W₂a ≤ Wa) (hW₂b : W₂b ≤ Wb)
    (hNa : Nat.max W₁a W₂a ≤ N) (hNb : Nat.max W₁b W₂b ≤ N)
    (hExta : (addBvMin ca Wa u₁ v₁ hu₁ hv₁).circuit.Extends cTa)
    (hExtb : (addBvMin cb Wb u₂ v₂ hu₂ hv₂).circuit.Extends cTb)
    {ba bb : Nat} {Γ Δ : List QForm}
    (hDefa : ∀ φ ∈ circuitDefList cTa ba, φ ∈ Γ)
    (hDefb : ∀ φ ∈ circuitDefList cTb bb, φ ∈ Γ)
    (chU : LeChain Γ (circuitBitVec ba u₁) (circuitBitVec bb u₂) N PU)
    (chV : LeChain Γ (circuitBitVec ba v₁) (circuitBitVec bb v₂) N PV)
    (chOut : LeChain Γ
      (circuitBitVec ba (addBvMin ca Wa u₁ v₁ hu₁ hv₁).wires)
      (circuitBitVec bb (addBvMin cb Wb u₂ v₂ hu₂ hv₂).wires) N POut)
    (hULe : chU.wire N ∈ Γ) (hVLe : chV.wire N ∈ Γ) :
    GStarBounded 0 Γ (chOut.wire N :: Δ)
      (polyCost
        ((Wa + W₁a + W₂a + Wb + W₁b + W₂b + N + 4) *
          (Wa + W₁a + W₂a + Wb + W₁b + W₂b + N + 4) *
          (4 * PU + 4 * PV + 4 * POut + 1200000)) Γ Δ) := by
  let S := Wa + W₁a + W₂a + Wb + W₁b + W₂b + N + 4
  let BBranch := S * S * (PU + PV + POut + 280000)
  let rLe₁ := addBvLeFlex ca u₁ v₁ hu₁ hv₁
  have eLe₁ : rLe₁.circuit.Extends cTa := by
    dsimp only [addBvMin] at hExta
    let h1 := ca.size_le_of_extends (ca.extends_of_logicExtends rLe₁.ext)
    let rIte := addBvIte rLe₁.circuit Wa rLe₁.wire u₁ v₁ rLe₁.lt
      (fun j => Nat.lt_of_lt_of_le (hu₁ j) h1) (fun j => Nat.lt_of_lt_of_le (hv₁ j) h1)
    exact rLe₁.circuit.extends_trans (rLe₁.circuit.extends_of_logicExtends rIte.ext) hExta
  let min₁ := circuitBitVec ba (addBvMin ca Wa u₁ v₁ hu₁ hv₁).wires
  let min₂ := circuitBitVec bb (addBvMin cb Wb u₂ v₂ hu₂ hv₂).wires
  let u₁V := circuitBitVec ba u₁
  let v₁V := circuitBitVec ba v₁
  let u₂V := circuitBitVec bb u₂
  let v₂V := circuitBitVec bb v₂
  have hMin₁ := bitVecAtom_circuitBitVec ba (addBvMin ca Wa u₁ v₁ hu₁ hv₁).wires
  have hMin₂ := bitVecAtom_circuitBitVec bb (addBvMin cb Wb u₂ v₂ hu₂ hv₂).wires
  have hU₁ := bitVecAtom_circuitBitVec ba u₁
  have hV₁ := bitVecAtom_circuitBitVec ba v₁
  have hU₂ := bitVecAtom_circuitBitVec bb u₂
  have hV₂ := bitVecAtom_circuitBitVec bb v₂
  let cond₁ := QForm.fvar (ba + rLe₁.wire)
  let cond₂ := QForm.fvar (bb + (addBvLeFlex cb u₂ v₂ hu₂ hv₂).wire)
  have ⟨b1T, b1F, b2T, b2F, bC⟩ :=
    addBvMin_mono_branch_arith Wa W₁a W₂a Wb W₁b W₂b N PU PV POut S rfl
  have hRestS : ∀ (g1 g2 : Nat), g1 ≤ 8 * S → g2 ≤ 8 * S → g1 + g2 ≤ S * S * 20000 := by
    intro g1 g2 hg1 hg2
    have h16 : g1 + g2 ≤ S * 16 := by clear bC b2F b2T b1F b1T; omega
    have h1 : S * 16 ≤ S * 20000 := Nat.mul_le_mul_left S (Nat.le_of_ble_eq_true rfl)
    have h2 : S * 20000 ≤ (S * S) * 20000 :=
      Nat.mul_le_mul_right 20000 (Nat.le_mul_of_pos_left S (by dsimp only [S]; omega))
    exact Nat.le_trans h16 (Nat.le_trans h1 h2)
  have hBBranchEq : S * S * 100000 + S * S * 100000 + S * S * (PU + PV + POut + 60000) +
      S * S * 20000 = BBranch := by
    dsimp only [BBranch]
    rw [Nat.mul_add (S * S) (PU + PV + POut) 60000,
      Nat.mul_add (S * S) (PU + PV + POut) 280000]
    have hc1 : (100000 : Nat) + 100000 = 200000 := rfl
    have hc2 : (200000 : Nat) + 60000 = 260000 := rfl
    have hc3 : (260000 : Nat) + 20000 = 280000 := rfl
    have s1 : S * S * 100000 + S * S * 100000 = S * S * 200000 := by rw [← Nat.mul_add, hc1]
    have s2 : S * S * 200000 + S * S * 60000 = S * S * 260000 := by rw [← Nat.mul_add, hc2]
    have s3 : S * S * 260000 + S * S * 20000 = S * S * 280000 := by rw [← Nat.mul_add, hc3]
    exact (fun (A B C D E F G : Nat) (e1 : A + A = E) (e2 : E + C = F) (e3 : F + D = G) =>
      (by clear s3 s2 s1 bC b2F b2T b1F b1T hRestS; omega : A + A + (B + C) + D = B + G))
      (S * S * 100000) (S * S * (PU + PV + POut)) (S * S * 60000) (S * S * 20000)
      (S * S * 200000) (S * S * 260000) (S * S * 280000) s1 s2 s3
  -- Helper extending two `bvEqList`s to length `N` around a continuation on `chOut.congr`
  let finishCongr : ∀ {W₁' W₂' : Nat} {a₁ : BitVecQ W₁'} {a₂ : BitVecQ W₂'}
      (ha₁ : BitVecAtom a₁) (ha₂ : BitVecAtom a₂) {Γ0 : List QForm}
      (hSubΓ : ∀ x ∈ Γ, x ∈ Γ0)
      (hEq₁ : ∀ k < Nat.max Wa W₁', bvBitEq min₁ a₁ k ∈ Γ0)
      (hEq₂ : ∀ k < Nat.max Wb W₂', bvBitEq min₂ a₂ k ∈ Γ0)
      (dCore : ∀ (Γ2 : List QForm) (hSub2 : ∀ x ∈ Γ0, x ∈ Γ2)
        (chC : LeChain Γ2 a₁ a₂ N (POut + 1500)),
        chC.wire N = chOut.wire N →
        GStarBounded 0 Γ2 (chOut.wire N :: Δ)
          (polyCost ((N + 1) * (PU + PV + POut + 26000) + PU + PV + POut + 28000)
            Γ2 (chOut.wire N :: Δ))),
      GStarBounded 0 Γ0 (chOut.wire N :: Δ)
        (0 + polyCost (((N + 1) * (PU + PV + POut + 26000) + PU + PV + POut + 28000) +
          N + N * 7 + (N * 1409 + 1401) + N + N * 7 + (N * 1409 + 1401))
          Γ0 (chOut.wire N :: Δ)) := by
    intro W₁' W₂' a₁ a₂ ha₁ ha₂ Γ0 hSubΓ hEq₁ hEq₂ dCore
    let Γ1 := bvEqListN min₁ a₁ N ++ Γ0
    let Γ2 := bvEqListN min₂ a₂ N ++ Γ1
    let chC := (chOut.weaken (Γ' := Γ2)
      (fun _ h => List.mem_append_right _ (List.mem_append_right _ (hSubΓ _ h)))).congr
      hMin₁ hMin₂ ha₁ ha₂
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
    let d0 := (dCore Γ2 (fun _ h => List.mem_append_right _ (List.mem_append_right _ h)) chC rfl)
      |>.dropAppendLPoly (K := N) (Q := N * 7)
      (Nat.le_of_eq (accumList_length _ N))
      (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hMin₂ ha₂ k)))
    let d1 := ((g0StarB_bvEq_extend hMin₂ ha₂ N _
      (fun k hk => List.mem_append_right _ (hEq₂ k hk)) d0).mono
      (polyCost_add_self Γ1 (chOut.wire N :: Δ))).dropAppendLPoly (K := N) (Q := N * 7)
      (Nat.le_of_eq (accumList_length _ N))
      (qListSize_accumList_le _ 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hMin₁ ha₁ k)))
    exact (g0StarB_bvEq_extend hMin₁ ha₁ N _ hEq₁ d1).mono
      (by rw [Nat.zero_add]; exact polyCost_add_self Γ0 (chOut.wire N :: Δ))
  -- Case 1: `cond₁` and `cond₂` (`min₁ = u₁`, `min₂ = u₂`)
  let ΓTT := cond₂ :: cond₁ :: Γ
  let dTT : GStarBounded 0 ΓTT (chOut.wire N :: Δ) (polyCost BBranch ΓTT (chOut.wire N :: Δ)) := by
    let dIn := finishCongr hU₁ hU₂
      (Γ0 := bvEqList min₂ u₂V ++ (bvEqList min₁ u₁V ++ ΓTT))
      (fun _ h => List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      (fun Γ2 hSub2 chC hwC => by
        let chU' := chU.weaken (Γ' := Γ2)
          (fun _ h => hSub2 _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))
        let chTop : LeChain Γ2 u₂V u₂V N 1400 :=
          { wire := fun _ => .top
            wire_atom := fun _ _ => ⟨rfl, rfl⟩
            base := fun Γ' Δ' _ =>
              (g0StarBRule (k := 1) ![.top] (fun r => by fin_cases r; rfl)
                [] (BoolForm.iff .top .top) Γ' Δ' (by decide) (fun _ h => nomatch h)
                1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
                ⟨(fun _ h => nomatch h), by decide⟩).castR rfl
            step := fun k _ Γ' Δ' _ =>
              (g0StarBRule (k := 1) ![bitAt u₂V k]
                (fun r => by fin_cases r; exact isQFree_bitAt hU₂ k)
                [] (BoolForm.iff .top (bvLeStepBF (.var 0) (.var 0) .top)) Γ' Δ' (by decide)
                (fun _ h => nomatch h) 1 (Nat.le_refl 1)
                (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hU₂ k))
                (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castR rfl }
        let dTr := g0StarB_leTrans hU₁ hU₂ hU₂ chU' chTop chC (Δ := chOut.wire N :: Δ)
        let impF := QForm.imp (.and (chU.wire N) .top) (chOut.wire N)
        have hImpQF : IsQFree impF = true := by
          have h1 := (chU.wire_atom N (Nat.le_refl N)).1
          have h2 := (chOut.wire_atom N (Nat.le_refl N)).1
          simp only [impF, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
          exact ⟨⟨⟨h1.1, trivial⟩, h2.1⟩, ⟨⟨h1.2, trivial⟩, h2.2⟩⟩
        have hImpSz : qSize impF ≤ 5 := by
          simp only [impF, qSize, (chU.wire_atom N (Nat.le_refl N)).2,
            (chOut.wire_atom N (Nat.le_refl N)).2]; decide
        let dMP := g0StarBRuleR (k := 2) ![chU.wire N, chOut.wire N]
          (fun r => by
            fin_cases r
            · exact (chU.wire_atom N (Nat.le_refl N)).1
            · exact (chOut.wire_atom N (Nat.le_refl N)).1)
          [.imp (.and (.var 0) .top) (.var 1), .var 0] (.var 1) (impF :: Γ2) Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hSub2 _ (List.mem_append_right _
                (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hULe))))))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (chU.wire_atom N (Nat.le_refl N)).2
            · exact Nat.le_of_eq (chOut.wire_atom N (Nat.le_refl N)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide), by decide⟩
        exact (g0StarBCutPolyGen 5 hImpQF hImpSz
          (dTr.castR (by dsimp only [chU', chTop, LeChain.weaken, impF]; rw [hwC]))
          (dMP.castHeadR rfl)).mono
          (polyCost_mono (Nat.le_trans
            (cut_imp5_budget_le
              ((N + 1) * (PU + 1400 + (POut + 1500) + 7100) + PU + 1400 + (POut + 1500) + 7100))
            (mono_core_budget_le N PU PV POut PU 1400 1500 7100 2000 26000 28000
              (Nat.le_add_right PU PV) (Nat.le_of_ble_eq_true rfl)
              (Nat.le_of_ble_eq_true rfl))) Γ2 (chOut.wire N :: Δ)))
    let dM2 := g0StarB_seq_bvEq hMin₂ hU₂
      (fun B1 dB1 => g0StarB_addBvMin_true hW₂b hExtb
        (Γ := bvEqList min₁ u₁V ++ ΓTT) (Δ := chOut.wire N :: Δ) B1
        (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (hDefb φ hφ))))
        (List.mem_append_right _ List.mem_cons_self) dB1)
      dIn
    let dM1 := (g0StarB_seq_bvEq hMin₁ hU₁
      (fun B1 dB1 => g0StarB_addBvMin_true hW₂a hExta
        (Γ := ΓTT) (Δ := chOut.wire N :: Δ) B1
        (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDefa φ hφ)))
        (List.mem_cons_of_mem _ List.mem_cons_self) dB1)
      dM2).mono (Nat.zero_add _).le
    exact dM1.mono (polyCost_mono
      (addBvMin_mono_branch_comb _ _ _ _ _ _ _ _ _ BBranch b1T b2T bC
        (hRestS _ _
          (Nat.mul_le_mul_left 8 (Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩))
          (Nat.mul_le_mul_left 8 (Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩)))
        hBBranchEq) ΓTT (chOut.wire N :: Δ))
  -- Case 2: `cond₁` and `¬cond₂` (`min₁ = u₁`, `min₂ = v₂`, `u₁ ≤ v₁ ≤ v₂`)
  let ΓTF := QForm.neg cond₂ :: cond₁ :: Γ
  let dTF : GStarBounded 0 ΓTF (chOut.wire N :: Δ) (polyCost BBranch ΓTF (chOut.wire N :: Δ)) := by
    let dIn := finishCongr hU₁ hV₂
      (Γ0 := bvEqList min₂ v₂V ++ (bvEqList min₁ u₁V ++ ΓTF))
      (fun _ h => List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      (fun Γ2 hSub2 chC hwC => by
        let chUV₁ := ((leChain_addBvLeFlex u₁ v₁ hu₁ hv₁ eLe₁ ba Γ2
          (fun φ hφ => hSub2 _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDefa φ hφ))))))).extend
          (Nat.le_refl _) N hNa).monoP (P₂ := 9000) (Nat.le_of_ble_eq_true rfl)
        have hwUV₁ : chUV₁.wire N = cond₁ := by
          have hm : N.min (W₁a.max W₂a) = W₁a.max W₂a := by simp only [Nat.min_def]; split <;> omega
          dsimp only [chUV₁, LeChain.monoP, LeChain.extend]; rw [hm]; rfl
        let chV' := chV.weaken (Γ' := Γ2)
          (fun _ h => hSub2 _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))
        let dTr := g0StarB_leTrans hU₁ hV₁ hV₂ chUV₁ chV' chC (Δ := chOut.wire N :: Δ)
        let impF := QForm.imp (.and (chUV₁.wire N) (chV.wire N)) (chOut.wire N)
        have hImpQF : IsQFree impF = true := by
          have h1 := (chUV₁.wire_atom N (Nat.le_refl N)).1
          have h2 := (chV.wire_atom N (Nat.le_refl N)).1
          have h3 := (chOut.wire_atom N (Nat.le_refl N)).1
          simp only [impF, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 h3 ⊢
          exact ⟨⟨⟨h1.1, h2.1⟩, h3.1⟩, ⟨⟨h1.2, h2.2⟩, h3.2⟩⟩
        have hImpSz : qSize impF ≤ 5 := by
          simp only [impF, qSize, (chUV₁.wire_atom N (Nat.le_refl N)).2,
            (chV.wire_atom N (Nat.le_refl N)).2, (chOut.wire_atom N (Nat.le_refl N)).2]; decide
        let dMP := g0StarBRuleR (k := 3) ![cond₁, chV.wire N, chOut.wire N]
          (fun r => by
            fin_cases r
            · rfl
            · exact (chV.wire_atom N (Nat.le_refl N)).1
            · exact (chOut.wire_atom N (Nat.le_refl N)).1)
          [.imp (.and (.var 0) (.var 1)) (.var 2), .var 0, .var 1] (.var 2)
          (impF :: Γ2) Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · dsimp only [BoolForm.inst, impF]; rw [← hwUV₁]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hSub2 _ (List.mem_append_right _
                (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            · exact List.mem_cons_of_mem _ (hSub2 _ (List.mem_append_right _
                (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hVLe))))))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · rfl
            · exact Nat.le_of_eq (chV.wire_atom N (Nat.le_refl N)).2
            · exact Nat.le_of_eq (chOut.wire_atom N (Nat.le_refl N)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
        exact (g0StarBCutPolyGen 5 hImpQF hImpSz
          (dTr.castR (by dsimp only [chV', LeChain.weaken, impF]; rw [hwC]))
          (dMP.castHeadR rfl)).mono
          (polyCost_mono (Nat.le_trans
            (cut_imp5_comm_budget_le N PV POut 9000 1500 7100 2000 (Nat.le_of_ble_eq_true rfl))
            (mono_core_budget_le N PU PV POut PV 9000 1500 7100 2000 26000 28000
              (Nat.le_add_left PV PU) c9_15_7_le_26 c9_15_7_20_le_28))
            Γ2 (chOut.wire N :: Δ)))
    let dM2 := g0StarB_seq_bvEq hMin₂ hV₂
      (fun B1 dB1 => g0StarB_addBvMin_false hW₂b hExtb
        (Γ := bvEqList min₁ u₁V ++ ΓTF) (Δ := chOut.wire N :: Δ) B1
        (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (hDefb φ hφ))))
        (List.mem_append_right _ List.mem_cons_self) dB1)
      dIn
    let dM1 := (g0StarB_seq_bvEq hMin₁ hU₁
      (fun B1 dB1 => g0StarB_addBvMin_true hW₂a hExta
        (Γ := ΓTF) (Δ := chOut.wire N :: Δ) B1
        (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDefa φ hφ)))
        (List.mem_cons_of_mem _ List.mem_cons_self) dB1)
      dM2).mono (Nat.zero_add _).le
    exact dM1.mono (polyCost_mono
      (addBvMin_mono_branch_comb _ _ _ _ _ _ _ _ _ BBranch b1T b2F bC
        (hRestS _ _
          (Nat.mul_le_mul_left 8 (Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩))
          (Nat.mul_le_mul_left 8 (Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩)))
        hBBranchEq) ΓTF (chOut.wire N :: Δ))
  -- Case 3: `¬cond₁` and `cond₂` (`min₁ = v₁`, `min₂ = u₂`, `u₁ ≤ u₂ ∧ ¬(u₁ ≤ v₁) → v₁ ≤ u₂`)
  let ΓFT := cond₂ :: QForm.neg cond₁ :: Γ
  let dFT : GStarBounded 0 ΓFT (chOut.wire N :: Δ) (polyCost BBranch ΓFT (chOut.wire N :: Δ)) := by
    let dIn := finishCongr hV₁ hU₂
      (Γ0 := bvEqList min₂ u₂V ++ (bvEqList min₁ v₁V ++ ΓFT))
      (fun _ h => List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      (fun Γ2 hSub2 chC hwC => by
        let chUV₁ := ((leChain_addBvLeFlex u₁ v₁ hu₁ hv₁ eLe₁ ba Γ2
          (fun φ hφ => hSub2 _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDefa φ hφ))))))).extend
          (Nat.le_refl _) N hNa).monoP (P₂ := 9000) (Nat.le_of_ble_eq_true rfl)
        have hwUV₁ : chUV₁.wire N = cond₁ := by
          have hm : N.min (W₁a.max W₂a) = W₁a.max W₂a := by simp only [Nat.min_def]; split <;> omega
          dsimp only [chUV₁, LeChain.monoP, LeChain.extend]; rw [hm]; rfl
        let chU' := chU.weaken (Γ' := Γ2)
          (fun _ h => hSub2 _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))
        let dMid := g0StarB_le_split_mid hU₁ hV₁ hU₂ chU' chUV₁ chC (Δ := chOut.wire N :: Δ)
        let impF := QForm.imp (chU.wire N) (.or (chUV₁.wire N) (chOut.wire N))
        have hImpQF : IsQFree impF = true := by
          have h1 := (chU.wire_atom N (Nat.le_refl N)).1
          have h2 := (chUV₁.wire_atom N (Nat.le_refl N)).1
          have h3 := (chOut.wire_atom N (Nat.le_refl N)).1
          simp only [impF, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 h3 ⊢
          exact ⟨⟨h1.1, ⟨h2.1, h3.1⟩⟩, ⟨h1.2, ⟨h2.2, h3.2⟩⟩⟩
        have hImpSz : qSize impF ≤ 5 := by
          simp only [impF, qSize, (chU.wire_atom N (Nat.le_refl N)).2,
            (chUV₁.wire_atom N (Nat.le_refl N)).2, (chOut.wire_atom N (Nat.le_refl N)).2]; decide
        let dMP := g0StarBRuleR (k := 3) ![chU.wire N, cond₁, chOut.wire N]
          (fun r => by
            fin_cases r
            · exact (chU.wire_atom N (Nat.le_refl N)).1
            · rfl
            · exact (chOut.wire_atom N (Nat.le_refl N)).1)
          [.imp (.var 0) (.or (.var 1) (.var 2)), .var 0, .neg (.var 1)] (.var 2)
          (impF :: Γ2) Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · dsimp only [BoolForm.inst, impF]; rw [← hwUV₁]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hSub2 _ (List.mem_append_right _
                (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hULe)))))
            · exact List.mem_cons_of_mem _ (hSub2 _ (List.mem_append_right _
                (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (chU.wire_atom N (Nat.le_refl N)).2
            · rfl
            · exact Nat.le_of_eq (chOut.wire_atom N (Nat.le_refl N)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
        exact (g0StarBCutPolyGen 5 hImpQF hImpSz
          (dMid.castR (by dsimp only [chU', LeChain.weaken, impF]; rw [hwC]))
          (dMP.castHeadR rfl)).mono
          (polyCost_mono (Nat.le_trans
            (cut_imp5_budget_le
              ((N + 1) * (PU + 9000 + (POut + 1500) + 7100) + PU + 9000 + (POut + 1500) + 7100))
            (mono_core_budget_le N PU PV POut PU 9000 1500 7100 2000 26000 28000
              (Nat.le_add_right PU PV) c9_15_7_le_26 c9_15_7_20_le_28))
            Γ2 (chOut.wire N :: Δ)))
    let dM2 := g0StarB_seq_bvEq hMin₂ hU₂
      (fun B1 dB1 => g0StarB_addBvMin_true hW₂b hExtb
        (Γ := bvEqList min₁ v₁V ++ ΓFT) (Δ := chOut.wire N :: Δ) B1
        (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (hDefb φ hφ))))
        (List.mem_append_right _ List.mem_cons_self) dB1)
      dIn
    let dM1 := (g0StarB_seq_bvEq hMin₁ hV₁
      (fun B1 dB1 => g0StarB_addBvMin_false hW₂a hExta
        (Γ := ΓFT) (Δ := chOut.wire N :: Δ) B1
        (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDefa φ hφ)))
        (List.mem_cons_of_mem _ List.mem_cons_self) dB1)
      dM2).mono (Nat.zero_add _).le
    exact dM1.mono (polyCost_mono
      (addBvMin_mono_branch_comb _ _ _ _ _ _ _ _ _ BBranch b1F b2T bC
        (hRestS _ _
          (Nat.mul_le_mul_left 8 (Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩))
          (Nat.mul_le_mul_left 8 (Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩)))
        hBBranchEq) ΓFT (chOut.wire N :: Δ))
  -- Case 4: `¬cond₁` and `¬cond₂` (`min₁ = v₁`, `min₂ = v₂`)
  let ΓFF := QForm.neg cond₂ :: QForm.neg cond₁ :: Γ
  let dFF : GStarBounded 0 ΓFF (chOut.wire N :: Δ) (polyCost BBranch ΓFF (chOut.wire N :: Δ)) := by
    let dIn := finishCongr hV₁ hV₂
      (Γ0 := bvEqList min₂ v₂V ++ (bvEqList min₁ v₁V ++ ΓFF))
      (fun _ h => List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      (fun Γ2 hSub2 chC hwC => by
        let chV' := chV.weaken (Γ' := Γ2)
          (fun _ h => hSub2 _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))
        let chTop : LeChain Γ2 v₂V v₂V N 1400 :=
          { wire := fun _ => .top
            wire_atom := fun _ _ => ⟨rfl, rfl⟩
            base := fun Γ' Δ' _ =>
              (g0StarBRule (k := 1) ![.top] (fun r => by fin_cases r; rfl)
                [] (BoolForm.iff .top .top) Γ' Δ' (by decide) (fun _ h => nomatch h)
                1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
                ⟨(fun _ h => nomatch h), by decide⟩).castR rfl
            step := fun k _ Γ' Δ' _ =>
              (g0StarBRule (k := 1) ![bitAt v₂V k]
                (fun r => by fin_cases r; exact isQFree_bitAt hV₂ k)
                [] (BoolForm.iff .top (bvLeStepBF (.var 0) (.var 0) .top)) Γ' Δ' (by decide)
                (fun _ h => nomatch h) 1 (Nat.le_refl 1)
                (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hV₂ k))
                (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castR rfl }
        let dTr := g0StarB_leTrans hV₁ hV₂ hV₂ chV' chTop chC (Δ := chOut.wire N :: Δ)
        let impF := QForm.imp (.and (chV.wire N) .top) (chOut.wire N)
        have hImpQF : IsQFree impF = true := by
          have h1 := (chV.wire_atom N (Nat.le_refl N)).1
          have h2 := (chOut.wire_atom N (Nat.le_refl N)).1
          simp only [impF, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
          exact ⟨⟨⟨h1.1, trivial⟩, h2.1⟩, ⟨⟨h1.2, trivial⟩, h2.2⟩⟩
        have hImpSz : qSize impF ≤ 5 := by
          simp only [impF, qSize, (chV.wire_atom N (Nat.le_refl N)).2,
            (chOut.wire_atom N (Nat.le_refl N)).2]; decide
        let dMP := g0StarBRuleR (k := 2) ![chV.wire N, chOut.wire N]
          (fun r => by
            fin_cases r
            · exact (chV.wire_atom N (Nat.le_refl N)).1
            · exact (chOut.wire_atom N (Nat.le_refl N)).1)
          [.imp (.and (.var 0) .top) (.var 1), .var 0] (.var 1) (impF :: Γ2) Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hSub2 _ (List.mem_append_right _
                (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hVLe))))))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (chV.wire_atom N (Nat.le_refl N)).2
            · exact Nat.le_of_eq (chOut.wire_atom N (Nat.le_refl N)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide), by decide⟩
        exact (g0StarBCutPolyGen 5 hImpQF hImpSz
          (dTr.castR (by dsimp only [chV', chTop, LeChain.weaken, impF]; rw [hwC]))
          (dMP.castHeadR rfl)).mono
          (polyCost_mono (Nat.le_trans
            (cut_imp5_budget_le
              ((N + 1) * (PV + 1400 + (POut + 1500) + 7100) + PV + 1400 + (POut + 1500) + 7100))
            (mono_core_budget_le N PU PV POut PV 1400 1500 7100 2000 26000 28000
              (Nat.le_add_left PV PU) (Nat.le_of_ble_eq_true rfl)
              (Nat.le_of_ble_eq_true rfl))) Γ2 (chOut.wire N :: Δ)))
    let dM2 := g0StarB_seq_bvEq hMin₂ hV₂
      (fun B1 dB1 => g0StarB_addBvMin_false hW₂b hExtb
        (Γ := bvEqList min₁ v₁V ++ ΓFF) (Δ := chOut.wire N :: Δ) B1
        (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (hDefb φ hφ))))
        (List.mem_append_right _ List.mem_cons_self) dB1)
      dIn
    let dM1 := (g0StarB_seq_bvEq hMin₁ hV₁
      (fun B1 dB1 => g0StarB_addBvMin_false hW₂a hExta
        (Γ := ΓFF) (Δ := chOut.wire N :: Δ) B1
        (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDefa φ hφ)))
        (List.mem_cons_of_mem _ List.mem_cons_self) dB1)
      dM2).mono (Nat.zero_add _).le
    exact dM1.mono (polyCost_mono
      (addBvMin_mono_branch_comb _ _ _ _ _ _ _ _ _ BBranch b1F b2F bC
        (hRestS _ _
          (Nat.mul_le_mul_left 8 (Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩))
          (Nat.mul_le_mul_left 8 (Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩)))
        hBBranchEq) ΓFF (chOut.wire N :: Δ))
  let dT := g0StarB_caseSplit cond₂ 1 rfl (Nat.le_refl 1) dTT dTF
  let dF := g0StarB_caseSplit cond₂ 1 rfl (Nat.le_refl 1) dFT dFF
  let dAll := (g0StarB_caseSplit cond₁ 1 rfl (Nat.le_refl 1) dT dF).dropRPoly
    (Nat.le_of_eq (chOut.wire_atom N (Nat.le_refl N)).2)
  refine dAll.mono (polyCost_mono ?_ Γ Δ)
  have hSS1 : 1200 ≤ S * S * 1200 :=
    Nat.le_mul_of_pos_left 1200 (Nat.mul_pos (by dsimp only [S]; omega) (by dsimp only [S]; omega))
  have h4B : BBranch + BBranch + BBranch + BBranch + 1200 ≤
      S * S * (4 * PU + 4 * PV + 4 * POut + 1200000) := by
    dsimp only [BBranch]
    rw [Nat.mul_add (S * S) (PU + PV + POut) 280000,
      Nat.mul_add (S * S) (4 * PU + 4 * PV + 4 * POut) 1200000]
    have h4P : S * S * (PU + PV + POut) + S * S * (PU + PV + POut) +
        S * S * (PU + PV + POut) + S * S * (PU + PV + POut) =
        S * S * (4 * PU + 4 * PV + 4 * POut) := by
      simp only [← Nat.mul_add]
      apply congrArg (S * S * ·)
      clear hSS1 dAll dF dT dFF dFT dTF dTT finishCongr hBBranchEq hRestS bC b2F b2T b1F b1T
      omega
    have h4C : S * S * 280000 + S * S * 280000 + S * S * 280000 + S * S * 280000 + S * S * 1200 ≤
        S * S * 1200000 := by
      have hc0 : (280000 : Nat) + 280000 + 280000 + 280000 + 1200 = 1121200 := rfl
      have hs : S * S * 280000 + S * S * 280000 + S * S * 280000 + S * S * 280000 + S * S * 1200 =
          S * S * 1121200 := by simp only [← Nat.mul_add, hc0]
      exact Nat.le_trans (Nat.le_of_eq hs)
        (Nat.mul_le_mul_left (S * S) (Nat.le_of_ble_eq_true rfl))
    exact (fun (X Y C12 SC R1 R2 : Nat)
        (u1 : X + X + X + X = R1) (u2 : C12 ≤ SC) (u3 : Y + Y + Y + Y + SC ≤ R2) =>
      (by clear h4C h4P hSS1 dAll dF dT dFF dFT dTF dTT finishCongr hBBranchEq hRestS bC b2F b2T b1F b1T; omega :
        (X + Y) + (X + Y) + (X + Y) + (X + Y) + C12 ≤ R1 + R2))
      (S * S * (PU + PV + POut)) (S * S * 280000) 1200 (S * S * 1200)
      (S * S * (4 * PU + 4 * PV + 4 * POut)) (S * S * 1200000) h4P hSS1 h4C
  exact addBvMin_mono_split_comb BBranch
    (S * S * (4 * PU + 4 * PV + 4 * POut + 1200000)) 1200 h4B (Nat.le_of_ble_eq_true rfl)

/-- Automatic freshness-discharging wrapper around `g1StarB_elimCircuitDef`. -/
def g1StarB_elimCircuitDef_auto (c : QCircuit) (Γ Δ : List QForm) (BCont : Nat)
    (hqf : c.inputsQFree = true)
    (dCont : GStarBounded 1 (circuitDefList c (freshBase c Γ Δ) ++ Γ) Δ BCont) :
    GStarBounded 1 Γ Δ (BCont + polyCost (circuitPackBudget c) Γ Δ) :=
  g1StarB_elimCircuitDef c (freshBase c Γ Δ) Γ Δ BCont hqf
    (Nat.le_max_left _ _)
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (usesVarQ_false_of_listMaxFVar_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    dCont

/-- Pure `Nat` arithmetic helper for `GStarBounded.swapTopRPoly`. -/
private theorem swapTopRPoly_arith (L S P : Nat) :
    S + P * (L + P + 20) ^ 2 * (S + P + 20) ≤
      (P + 2) * (L + (P + 2) + 20) ^ 2 * (S + (P + 2) + 20) := by
  have hA : 1 ≤ (L + (P + 2) + 20) ^ 2 := one_le_sq_add20 (L + (P + 2))
  have hS1 : S ≤ 1 * (L + (P + 2) + 20) ^ 2 * (S + (P + 2) + 20) := by
    rw [Nat.one_mul]
    exact Nat.le_trans (by omega : S ≤ S + (P + 2) + 20)
      (Nat.le_mul_of_pos_left _ hA)
  have hP : P * (L + P + 20) ^ 2 * (S + P + 20) ≤
      P * (L + (P + 2) + 20) ^ 2 * (S + (P + 2) + 20) := by
    rw [Nat.mul_assoc P, Nat.mul_assoc P]
    exact Nat.mul_le_mul_left P (Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega) 2) (by omega))
  have hAdd := Nat.add_le_add hS1 hP
  rw [← Nat.add_mul, ← Nat.add_mul] at hAdd
  exact Nat.le_trans hAdd
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 1 + P ≤ P + 2)))

/-- Swap the top two RHS formulas in `G_r^*` with `polyCost` accounting. -/
def GStarBounded.swapTopRPoly {r : Nat} {Γ Δ : List QForm} (A B : QForm) {P : Nat}
    (d : GStarBounded r Γ (A :: B :: Δ) (polyCost P Γ (A :: B :: Δ))) :
    GStarBounded r Γ (B :: A :: Δ) (polyCost (P + 2) Γ (B :: A :: Δ)) :=
  ⟨.exchangeR (Δ₁ := []) A B d.proof, by
    have hLen : (B :: A :: Δ).length = (A :: B :: Δ).length := by simp only [List.length_cons]
    have hSeq : seqSize Γ (B :: A :: Δ) = seqSize Γ (A :: B :: Δ) := by
      simp only [seqSize, qListSize]; omega
    have hEqCost : polyCost P Γ (A :: B :: Δ) = polyCost P Γ (B :: A :: Δ) := by
      dsimp only [polyCost]; rw [hLen, hSeq]
    have hd' : gStarSize d.proof ≤ polyCost P Γ (B :: A :: Δ) :=
      le_of_le_eq d.size_le hEqCost
    dsimp only [gStarSize, polyCost] at hd' ⊢
    exact Nat.le_trans (Nat.add_le_add_left hd' _)
      (swapTopRPoly_arith (Γ.length + (B :: A :: Δ).length) (seqSize Γ (B :: A :: Δ)) P)⟩

/-- Pure `Nat` budget helper for `g1StarB_proveDisjSigmaR` (zero `QCircuit` / `QForm` in scope). -/
private theorem disjSigma_pack2_arith (PBody Pck₂ D₂ : Nat) (hPack₂ : Pck₂ + 60 ≤ D₂) :
    ((PBody + 25) + Pck₂ + (D₂ + 1) + (11 * D₂ + 1) + 1) ≤ PBody + 16 * D₂ + 600 := by
  omega

/-- Pure `Nat` budget helper for the outer pack in `g1StarB_proveDisjSigmaR`. -/
private theorem disjSigma_pack1_arith (PBody Pck₁ D₁ D₂ : Nat) (hPack₁ : Pck₁ + 60 ≤ D₁) :
    ((PBody + 16 * D₂ + 600 + 2) + Pck₁ + (D₁ + 1) + (11 * D₁ + 1) + 1) ≤
      PBody + 16 * D₁ + 16 * D₂ + 1500 := by
  omega

/-- Pure `Nat` budget helper for the final `.orR` in `g1StarB_proveDisjSigmaR`. -/
private theorem disjSigma_orR_arith (PBody D₁ D₂ : Nat) :
    (PBody + 16 * D₁ + 16 * D₂ + 1500) + 2 * D₁ + 2 * D₂ + 12 ≤
      PBody + 40 * D₁ + 40 * D₂ + 4000 := by
  omega

/-- Pure `Nat`/`List QForm` budget collapse helper for `g1StarB_packSigma_collapse` (zero circuits
or `freshBase` in scope). -/
private theorem packSigma_collapse_arith (cs ml PIn Pck POut D qd : Nat)
    (hSz : cs ≤ D) (hLf : ml ≤ 1) (hQd : qd ≤ cs * (2 * ml + 9))
    (hStep : PIn + Pck + (D + 1) + (11 * D + 1) + 1 ≤ POut)
    (Γ Δ E : List QForm) (w sig : QForm)
    (hEL : E.length = cs) (hEQ : qListSize E ≤ qd) (hwSz : qSize w = 1) :
    polyCost PIn (E ++ Γ) (w :: Δ) + polyCost Pck Γ Δ ≤
      polyCost POut Γ (sig :: Δ) := by
  have hQdLe : qd ≤ 11 * D := by
    have hm := Nat.mul_le_mul hSz (by omega : 2 * ml + 9 ≤ 11)
    rw [Nat.mul_comm D 11] at hm
    exact Nat.le_trans hQd hm
  have hCol := polyCost_collapse_ext PIn Pck
    (D + 1) (11 * D + 1) Γ Δ E [w]
    (by simp only [List.length_singleton, hEL]; omega)
    (by simp only [qListSize, hwSz]; omega)
  have hdS := polyCost_mono_consR (PIn + Pck + (D + 1) + (11 * D + 1) + 1) Γ Δ sig
  exact Nat.le_trans hCol (Nat.le_trans hdS (polyCost_mono hStep Γ (sig :: Δ)))

/-- Top-level `g1StarB_packSigmaR_auto` budget collapse helper with opaque `Γ, Δ`. -/
private def g1StarB_packSigma_collapse (c : QCircuit) (w : Nat) (Γ Δ : List QForm)
    (PIn POut D : Nat) (hw : w < c.size) (hqf : c.inputsQFree = true)
    (hLf : c.maxLeafSize ≤ 1) (hCs : c.size ≤ D)
    (hStep : PIn + circuitPackBudget c + (D + 1) + (11 * D + 1) + 1 ≤ POut)
    (d : GStarBounded 1 (circuitDefList c (freshBase c Γ Δ) ++ Γ)
      (.fvar (freshBase c Γ Δ + w) :: Δ)
      (polyCost PIn (circuitDefList c (freshBase c Γ Δ) ++ Γ)
        (.fvar (freshBase c Γ Δ + w) :: Δ))) :
    GStarBounded 1 Γ (circuitSigma c w :: Δ) (polyCost POut Γ (circuitSigma c w :: Δ)) :=
  (g1StarB_packSigmaR_auto c w Γ Δ
    (polyCost PIn (circuitDefList c (freshBase c Γ Δ) ++ Γ)
      (.fvar (freshBase c Γ Δ + w) :: Δ)) hw hqf d).mono
    (packSigma_collapse_arith c.size c.maxLeafSize PIn (circuitPackBudget c) POut D
      (qListSize (circuitDefList c (freshBase c Γ Δ))) hCs hLf
      (qListSize_circuitDefListAux_le (freshBase c Γ Δ) c.gatesRev) hStep
      Γ Δ (circuitDefList c (freshBase c Γ Δ)) (.fvar (freshBase c Γ Δ + w)) (circuitSigma c w)
      (circuitDefListAux_length (freshBase c Γ Δ) c.gatesRev) (Nat.le_refl _) rfl)

/-- High-level `G_1^*` combinator packing TWO `circuitSigma` disjuncts on the RHS from a `G_0^*`
proof of `.or (.fvar (b₁ + w₁)) (.fvar (b₂ + w₂))`. -/
def g1StarB_proveDisjSigmaR (c₁ c₂ : QCircuit) (w₁ w₂ : Nat) (Γ Δ : List QForm)
    (PBody D₁ D₂ : Nat)
    (hw₁ : w₁ < c₁.size) (hqf₁ : c₁.inputsQFree = true)
    (hw₂ : w₂ < c₂.size) (hqf₂ : c₂.inputsQFree = true)
    (hLf₁ : c₁.maxLeafSize ≤ 1) (hLf₂ : c₂.maxLeafSize ≤ 1)
    (hCs₁ : c₁.size ≤ D₁) (hCs₂ : c₂.size ≤ D₂)
    (hPack₁ : circuitPackBudget c₁ + 60 ≤ D₁)
    (hPack₂ : circuitPackBudget c₂ + 60 ≤ D₂)
    (hSig₁ : qSize (circuitSigma c₁ w₁) ≤ D₁)
    (hSig₂ : qSize (circuitSigma c₂ w₂) ≤ D₂)
    (hBody : ∀ (b₁ b₂ : Nat) {Γ' Δ' : List QForm},
      (∀ a ∈ Γ, a ∈ Γ') →
      (∀ φ ∈ circuitDefList c₁ b₁, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList c₂ b₂, φ ∈ Γ') →
      GStarBounded 0 Γ' (.or (.fvar (b₁ + w₁)) (.fvar (b₂ + w₂)) :: Δ')
        (polyCost PBody Γ' Δ')) :
    GStarBounded 1 Γ (.or (circuitSigma c₁ w₁) (circuitSigma c₂ w₂) :: Δ)
      (polyCost (PBody + 40 * D₁ + 40 * D₂ + 4000) Γ Δ) := by
  let S₁ := circuitSigma c₁ w₁
  let S₂ := circuitSigma c₂ w₂
  let b₁ := freshBase c₁ Γ (S₂ :: Δ)
  let Γ₁ := circuitDefList c₁ b₁ ++ Γ
  let b₂ := freshBase c₂ Γ₁ (.fvar (b₁ + w₁) :: Δ)
  let Γ₂ := circuitDefList c₂ b₂ ++ Γ₁
  let f₁ := QForm.fvar (b₁ + w₁)
  let f₂ := QForm.fvar (b₂ + w₂)
  let dOr0 := hBody b₁ b₂
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
    (fun _ h => List.mem_append_right _ (List.mem_append_left _ h))
    (fun _ h => List.mem_append_left _ h)
    (Δ' := f₂ :: f₁ :: Δ)
  let dSplitR : GStarBounded 0 (.or f₁ f₂ :: Γ₂) (f₂ :: f₁ :: Δ)
      (polyCost 10 (.or f₁ f₂ :: Γ₂) (f₂ :: f₁ :: Δ)) :=
    ⟨.orL f₁ f₂
      (.ax f₁ List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))
      (.ax f₂ List.mem_cons_self List.mem_cons_self),
     by
      dsimp only [gStarSize, polyCost]
      have hA : 1 ≤ ((QForm.or f₁ f₂ :: Γ₂).length + (f₂ :: f₁ :: Δ).length + 10 + 20) ^ 2 :=
        one_le_sq_add20 _
      have hS : seqSize (.or f₁ f₂ :: Γ₂) (f₂ :: f₁ :: Δ) +
          (seqSize (f₁ :: Γ₂) (f₂ :: f₁ :: Δ) + seqSize (f₂ :: Γ₂) (f₂ :: f₁ :: Δ)) ≤
          10 * (seqSize (.or f₁ f₂ :: Γ₂) (f₂ :: f₁ :: Δ) + 10 + 20) := by
        simp only [seqSize, qListSize, f₁, f₂, qSize]; omega
      exact Nat.le_trans hS (by
        have hm := Nat.mul_le_mul_right (seqSize (.or f₁ f₂ :: Γ₂) (f₂ :: f₁ :: Δ) + 10 + 20)
          (Nat.le_mul_of_pos_right 10 hA)
        simpa only [Nat.mul_assoc] using hm)⟩
  let dTwo : GStarBounded 0 Γ₂ (f₂ :: f₁ :: Δ) (polyCost (PBody + 25) Γ₂ (f₂ :: f₁ :: Δ)) :=
    (g0StarBCutPolyGen 3 rfl (by dsimp only [f₁, f₂, qSize]; decide) dOr0 dSplitR).mono
      (polyCost_mono (by omega) Γ₂ (f₂ :: f₁ :: Δ))
  let dPack₂ := g1StarB_packSigma_collapse c₂ w₂ Γ₁ (f₁ :: Δ)
    (PBody + 25) (PBody + 16 * D₂ + 600) D₂ hw₂ hqf₂ hLf₂ hCs₂
    (disjSigma_pack2_arith PBody (circuitPackBudget c₂) D₂ hPack₂)
    (dTwo.monoRank (Nat.zero_le 1))
  let dSwap := dPack₂.swapTopRPoly S₂ f₁
  let dPack₁ := g1StarB_packSigma_collapse c₁ w₁ Γ (S₂ :: Δ)
    (PBody + 16 * D₂ + 600 + 2) (PBody + 16 * D₁ + 16 * D₂ + 1500) D₁ hw₁ hqf₁ hLf₁ hCs₁
    (disjSigma_pack1_arith PBody (circuitPackBudget c₁) D₁ D₂ hPack₁)
    dSwap
  exact (gStarB_orR_poly S₁ S₂ D₁ D₂ hSig₁ hSig₂ dPack₁).mono
    (polyCost_mono (disjSigma_orR_arith PBody D₁ D₂) Γ Δ)

/-- Closed step-budget evaluation for `g1StarB_withLeChain`. -/
private theorem withLeChain_step_budget_le :
    (9000 + (1400 + (1400 + (400 * 1 + 1000) + 7 + 5) + 7 + 5) + 30 + 5) + 30 + 2 ≤ 14000 := by
  have hc0 : (400 : Nat) * 1 + 1000 = 1400 := rfl
  have hc1 : (1400 : Nat) + 1400 = 2800 := rfl
  have hc2 : (2800 : Nat) + 7 + 5 = 2812 := rfl
  have hc3 : (1400 : Nat) + 2812 = 4212 := rfl
  have hc4 : (4212 : Nat) + 7 + 5 = 4224 := rfl
  have hc5 : (9000 : Nat) + 4224 = 13224 := rfl
  have hc6 : (13224 : Nat) + 30 + 5 + 30 + 2 = 13291 := rfl
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  exact Nat.le_of_ble_eq_true rfl

/-- Allocate a fresh `LeChain` in `G_1^*` for any two atomic bit-vectors `u : BitVecQ W₁` and
`v : BitVecQ W₂` up to length `N ≥ max W₁ W₂` via `g1StarB_elimCircuitDef_auto`. -/
def g1StarB_withLeChain {W₁ W₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (N PCont : Nat) (hN : Nat.max W₁ W₂ ≤ N)
    {Γ Δ : List QForm}
    (dCont : ∀ {Γ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      LeChain Γ' u v N 14000 →
      GStarBounded 1 Γ' Δ (polyCost PCont Γ' Δ)) :
    GStarBounded 1 Γ Δ (polyCost (PCont + 3000 * (N + 1) + 5000) Γ Δ) := by
  let rU := addInputVec QCircuit.empty u
  let rV := addInputVec rU.circuit v
  let hUExt := rU.circuit.size_le_of_extends rV.ext
  let rLe := addBvLeFlex rV.circuit rU.wires rV.wires
    (fun j => Nat.lt_of_lt_of_le (rU.lt j) hUExt) rV.lt
  let cLe := rLe.circuit
  have eLe : rLe.circuit.Extends cLe := ⟨[], rfl⟩
  have eV : rV.circuit.Extends cLe :=
    rV.circuit.extends_trans (rV.circuit.extends_of_logicExtends rLe.ext) eLe
  have eU : rU.circuit.Extends cLe := rU.circuit.extends_trans rV.ext eV
  have hSpU := addInputVec_spec QCircuit.empty (fun _ => false) u
  have hSpV := addInputVec_spec rU.circuit (fun _ => false) v
  have hSpLe := addBvLeFlex_spec rV.circuit (fun _ => false) rU.wires rV.wires
    (fun j => Nat.lt_of_lt_of_le (rU.lt j) hUExt) rV.lt
  have hPres := rV.circuit.logicExtends_preserves rLe.ext
  have hqfLe : cLe.inputsQFree = true := by
    change rLe.circuit.inputsQFree = true
    rw [hPres.1]
    exact hSpV.2.2.1 (hSpU.2.2.1 rfl (bitVecQFree_of_atom hu)) (bitVecQFree_of_atom hv)
  have hLfLe : cLe.maxLeafSize ≤ 1 := by
    change rLe.circuit.maxLeafSize ≤ 1
    rw [hPres.2.2]
    have hgen : ∀ {k : Nat} (w : BitVecQ k), BitVecAtom w → maxQSizeBitVec w ≤ 1 := by
      intro k; induction k with
      | zero => intro _ _; exact Nat.le_refl 1
      | succ k' ih =>
          intro w hw
          have h0 : qSize (w 0) = 1 := qSize_bitAt hw 0
          exact Nat.max_le.mpr ⟨Nat.le_of_eq h0, ih _ (fun i => hw i.succ)⟩
    exact Nat.le_trans hSpV.2.2.2.2
      (Nat.max_le.mpr ⟨Nat.le_trans hSpU.2.2.2.2 (Nat.max_le.mpr ⟨Nat.le_refl 1, hgen u hu⟩),
        hgen v hv⟩)
  have hSzLe : cLe.size ≤ 8 * N + 2 := by
    have h0 : QCircuit.empty.size = 0 := rfl
    have h1 : rU.circuit.size = 0 + W₁ := hSpU.1
    have h2 : rV.circuit.size = rU.circuit.size + W₂ := hSpV.1
    have h3 : rLe.circuit.size = rV.circuit.size + 5 * Nat.max W₁ W₂ + 2 := hSpLe.1
    have hW1N : W₁ ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
    have hW2N : W₂ ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
    change rLe.circuit.size ≤ 8 * N + 2
    omega
  let b := freshBase cLe Γ Δ
  let Γ' := circuitDefList cLe b ++ Γ
  let chRaw := ((leChain_addBvLeFlex rU.wires rV.wires
    (fun j => Nat.lt_of_lt_of_le (rU.lt j) hUExt) rV.lt eLe b Γ'
    (fun _ h => List.mem_append_left _ h)).extend (Nat.le_refl _) N hN).monoP (P₂ := 9000)
    (Nat.le_of_ble_eq_true rfl)
  let hU_in := mem_addInputVec u eU (b := b) (Γ := Γ') (fun _ h => List.mem_append_left _ h)
  let hV_in := mem_addInputVec v eV (b := b) (Γ := Γ') (fun _ h => List.mem_append_left _ h)
  let chUV : LeChain Γ' u v N 14000 :=
    { wire := chRaw.wire
      wire_atom := chRaw.wire_atom
      base := fun Γ'' Δ'' hSub =>
        (chRaw.base Γ'' Δ'' hSub).mono (polyCost_mono (Nat.le_of_ble_eq_true rfl) Γ'' Δ'')
      step := fun k hk Γ'' Δ'' hSub => by
        let goal := qIff (chRaw.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v k) (chRaw.wire k))
        let qS := qIff (chRaw.wire (k + 1))
          (bvLeStepForm (bitAt (circuitBitVec b rU.wires) k)
            (bitAt (circuitBitVec b rV.wires) k) (chRaw.wire k))
        have dS := chRaw.step k hk Γ'' (goal :: Δ'') hSub
        let eqU := bvBitEq (circuitBitVec b rU.wires) u k
        let eqV := bvBitEq (circuitBitVec b rV.wires) v k
        have hU0 := bitVecAtom_circuitBitVec b rU.wires
        have hV0 := bitVecAtom_circuitBitVec b rV.wires
        have dEqU : GStarBounded 0 (qS :: Γ'') (eqU :: goal :: Δ'')
            (polyCost 1400 (qS :: Γ'') (goal :: Δ'')) :=
          if hk1 : k < W₁ then
            (((GStarBounded.ax eqU (List.mem_cons_of_mem _ (hSub _ (by
              simpa only [eqU, bvBitEq, bitAt, circuitBitVec, hk1, ↓reduceDIte] using
                hU_in ⟨k, hk1⟩))) List.mem_cons_self).mono
              (seqSize_le_polyCost _ _)).dropRPoly
              (Nat.le_of_eq (qSize_bvBitEq hU0 hu k))).mono
              (polyCost_mono (Nat.le_of_ble_eq_true rfl) _ _)
          else
            (g0StarBRule (k := 1) ![.bot] (fun r => by fin_cases r; rfl)
              [] (BoolForm.iff .bot .bot) (qS :: Γ'') (goal :: Δ'') (by decide)
              (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl)
              (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castR
              (by simp only [eqU, bvBitEq, bitAt, hk1, ↓reduceDIte]; rfl)
        have dEqV : GStarBounded 0 (eqU :: qS :: Γ'') (eqV :: goal :: Δ'')
            (polyCost 1400 (eqU :: qS :: Γ'') (goal :: Δ'')) :=
          if hk2 : k < W₂ then
            (((GStarBounded.ax eqV (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hSub _ (by
              simpa only [eqV, bvBitEq, bitAt, circuitBitVec, hk2, ↓reduceDIte] using
                hV_in ⟨k, hk2⟩)))) List.mem_cons_self).mono
              (seqSize_le_polyCost _ _)).dropRPoly
              (Nat.le_of_eq (qSize_bvBitEq hV0 hv k))).mono
              (polyCost_mono (Nat.le_of_ble_eq_true rfl) _ _)
          else
            (g0StarBRule (k := 1) ![.bot] (fun r => by fin_cases r; rfl)
              [] (BoolForm.iff .bot .bot) (eqU :: qS :: Γ'') (goal :: Δ'') (by decide)
              (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl)
              (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castR
              (by simp only [eqV, bvBitEq, bitAt, hk2, ↓reduceDIte]; rfl)
        have dFin := g0StarBRuleR (k := 6)
          ![chRaw.wire (k + 1), chRaw.wire k,
            bitAt (circuitBitVec b rU.wires) k, bitAt (circuitBitVec b rV.wires) k,
            bitAt u k, bitAt v k]
          (fun r => by
            fin_cases r
            · exact (chRaw.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
            · exact (chRaw.wire_atom k (Nat.le_of_lt hk)).1
            · exact isQFree_bitAt hU0 k
            · exact isQFree_bitAt hV0 k
            · exact isQFree_bitAt hu k
            · exact isQFree_bitAt hv k)
          [BoolForm.iff (.var 0) (bvLeStepBF (.var 2) (.var 3) (.var 1)),
           BoolForm.iff (.var 2) (.var 4), BoolForm.iff (.var 3) (.var 5)]
          (BoolForm.iff (.var 0) (bvLeStepBF (.var 4) (.var 5) (.var 1)))
          (eqV :: eqU :: qS :: Γ'') Δ'' (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_self)
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (chRaw.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2
            · exact Nat.le_of_eq (chRaw.wire_atom k (Nat.le_of_lt hk)).2
            · exact Nat.le_of_eq (qSize_bitAt hU0 k)
            · exact Nat.le_of_eq (qSize_bitAt hV0 k)
            · exact Nat.le_of_eq (qSize_bitAt hu k)
            · exact Nat.le_of_eq (qSize_bitAt hv k))
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
        have dC1 := g0StarBCutPolyGen 7 (isQFree_bvBitEq hV0 hv k)
          (Nat.le_of_eq (qSize_bvBitEq hV0 hv k)) dEqV (dFin.castRPoly rfl)
        have dC2 := g0StarBCutPolyGen 7 (isQFree_bvBitEq hU0 hu k)
          (Nat.le_of_eq (qSize_bvBitEq hU0 hu k)) dEqU dC1
        have hSQF : IsQFree qS = true :=
          isQFree_qIff (chRaw.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
            (isQFree_bvLeStepForm (isQFree_bitAt hU0 k) (isQFree_bitAt hV0 k)
              (chRaw.wire_atom k (Nat.le_of_lt hk)).1)
        have hSSz : qSize qS ≤ 30 := by
          simp only [qS, qIff, qSize, (chRaw.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
            qSize_bvLeStepForm (qSize_bitAt hU0 k) (qSize_bitAt hV0 k)
              (chRaw.wire_atom k (Nat.le_of_lt hk)).2]
          decide
        have hGSz : qSize goal ≤ 30 := by
          simp only [goal, qIff, qSize, (chRaw.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
            qSize_bvLeStepForm (qSize_bitAt hu k) (qSize_bitAt hv k)
              (chRaw.wire_atom k (Nat.le_of_lt hk)).2]
          decide
        exact ((g0StarBCutPolyGen 30 hSQF hSSz dS dC2).dropRPoly hGSz).mono
          (polyCost_mono withLeChain_step_budget_le Γ'' Δ'') }
  let dIn := dCont (fun _ h => List.mem_append_right _ h) chUV
  let dElim := g1StarB_elimCircuitDef_auto cLe Γ Δ _ hqfLe dIn
  refine dElim.mono ?_
  have hLc : (circuitDefList cLe b).length = cLe.size :=
    circuitDefListAux_length b cLe.gatesRev
  have hQd : qListSize (circuitDefList cLe b) ≤ cLe.size * (2 * cLe.maxLeafSize + 9) :=
    qListSize_circuitDefListAux_le b cLe.gatesRev
  have hQdLe : qListSize (circuitDefList cLe b) ≤ 11 * (8 * N + 2) := by
    have hm := Nat.mul_le_mul hSzLe (by omega : 2 * cLe.maxLeafSize + 9 ≤ 11)
    rw [Nat.mul_comm (8 * N + 2) 11] at hm
    exact Nat.le_trans hQd hm
  have hPackLe : circuitPackBudget cLe ≤ 100 * (8 * N + 3) + 120 := by
    dsimp only [circuitPackBudget]
    have hm := Nat.mul_le_mul (by omega : cLe.size + 1 ≤ 8 * N + 3)
      (by omega : 12 * cLe.maxLeafSize + 80 ≤ 100)
    rw [Nat.mul_comm (8 * N + 3) 100] at hm
    exact Nat.add_le_add_right hm 120
  have hCol := polyCost_collapse_ext PCont (circuitPackBudget cLe)
    (8 * N + 2) (11 * (8 * N + 2)) Γ Δ (circuitDefList cLe b) []
    (by simp only [List.length_nil, hLc]; exact hSzLe)
    (by simp only [qListSize]; omega)
  exact Nat.le_trans hCol (polyCost_mono (by
    clear hCol dElim dIn chUV hV_in hU_in chRaw
    omega) Γ Δ)

/-! ## Section 2: `succFunc` Ripple-Carry Specification & `bitLenTerm` Monotonicity -/

/-- High-suffix `d`-bit slice of an input wire vector `x : Fin W → Nat` at base `b`, representing
the low `d` bits of `x / 2^(W - d)` during `compileLRNLoop`. -/
def xSub {W : Nat} (x : Fin W → Nat) (b d : Nat) (hd : d ≤ W) : BitVecQ d :=
  fun j => .fvar (b + x ⟨W - d + j.val, by omega⟩)

/-- Every `xSub` slice is an atomic `.fvar` bit-vector. -/
theorem bitVecAtom_xSub {W : Nat} (x : Fin W → Nat) (b d : Nat) (hd : d ≤ W) :
    BitVecAtom (xSub x b d hd) :=
  fun _ => ⟨rfl, rfl⟩

/-- Shifting `xSub x b (d + 1)` down by 1 bit matches `xSub x b d`. -/
theorem xSub_bit_succ {W : Nat} (x : Fin W → Nat) (b d : Nat) (hd : d + 1 ≤ W) (j : Nat) :
    bitAt (xSub x b (d + 1) hd) (j + 1) = bitAt (xSub x b d (Nat.le_of_succ_le hd)) j := by
  dsimp only [bitAt, xSub]
  if hj : j < d then
    have hj1 : j + 1 < d + 1 := Nat.succ_lt_succ hj
    simp only [hj1, hj, ↓reduceDIte]
    have hIdx : (⟨W - (d + 1) + (j + 1), by omega⟩ : Fin W) = ⟨W - d + j, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hIdx]
  else
    have hj1 : ¬(j + 1 < d + 1) := by omega
    simp only [hj1, hj, ↓reduceDIte]

/-- At full width `d = W`, `xSub x b W` equals `circuitBitVec b x`. -/
theorem xSub_self_eq {W : Nat} (x : Fin W → Nat) (b : Nat) :
    xSub x b W (Nat.le_refl W) = circuitBitVec b x := by
  funext j
  dsimp only [xSub, circuitBitVec]
  have hIdx : (⟨W - W + j.val, by omega⟩ : Fin W) = j := Fin.ext (by dsimp only; omega)
  rw [hIdx]

/-- `bvSuccBit u y k` is quantifier-free for atomic `u, y`. -/
theorem isQFree_bvSuccBit {W₁ W₂ : Nat} {u : BitVecQ W₁} {y : BitVecQ W₂}
    (hu : BitVecAtom u) (hy : BitVecAtom y) (k : Nat) :
    IsQFree (bvSuccBit u y k) = true :=
  isQFree_qIff (isQFree_bitAt hy k) (isQFree_qXor (isQFree_bitAt hu k) (isQFree_andPrefix hu k))

/-- Exact `qSize` bound `qSize (bvSuccBit u y k) ≤ 8 * k + 25` for atomic `u, y`. -/
theorem qSize_bvSuccBit_le {W₁ W₂ : Nat} {u : BitVecQ W₁} {y : BitVecQ W₂}
    (hu : BitVecAtom u) (hy : BitVecAtom y) (k : Nat) :
    qSize (bvSuccBit u y k) ≤ 8 * k + 25 := by
  dsimp only [bvSuccBit, qIff]
  simp only [qSize, qSize_bitAt hy k, qSize_qXor, qSize_bitAt hu k, qSize_andPrefix hu k]
  omega

/-- Above both widths (`W₁ < k` and `W₂ ≤ k`), `bvSuccBit u y k` holds in 1 `G_0^*` rule. -/
def g0StarB_bvSuccBit_high {W₁ W₂ : Nat} {u : BitVecQ W₁} {y : BitVecQ W₂}
    (hu : BitVecAtom u) (_hy : BitVecAtom y) {Γ Δ : List QForm}
    (k : Nat) (hk₁ : W₁ < k) (hk₂ : W₂ ≤ k) :
    GStarBounded 0 Γ (bvSuccBit u y k :: Δ) (polyCost (800 * k + 1500) Γ Δ) := by
  cases k with
  | zero => exact absurd hk₁ (Nat.not_lt_zero W₁)
  | succ m =>
      have hm₁ : ¬(m < W₁) := by omega
      have hm1₁ : ¬(m + 1 < W₁) := by omega
      have hm1₂ : ¬(m + 1 < W₂) := by omega
      have hGoal : bvSuccBit u y (m + 1) =
          qIff .bot (qXor .bot (.and (andPrefix u m) .bot)) := by
        simp only [bvSuccBit, andPrefix, bitAt, hm₁, hm1₁, hm1₂, ↓reduceDIte]
      exact ((g0StarBRule (k := 1) ![andPrefix u m]
        (fun r => by fin_cases r; exact isQFree_andPrefix hu m)
        [] (BoolForm.iff .bot (qXorBF .bot (.and (.var 0) .bot))) Γ Δ (by decide)
        (fun _ h => nomatch h) (2 * m + 1) (by omega)
        (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_andPrefix hu m))
        (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castR
        (by rw [hGoal]; rfl)).mono (polyCost_mono (by omega) Γ Δ)

/-- If the LSB `bitAt (xSub x b (d + 1) hd) 0` holds in `Γ`, then
`andPrefix (xSub (d + 1)) (j + 1) ↔ andPrefix (xSub d) j` in `G_0^*`. -/
def g0StarB_andPrefix_cons_true {W : Nat} (x : Fin W → Nat) (b d : Nat) (hd : d + 1 ≤ W)
    {Γ Δ : List QForm} (hLsb : bitAt (xSub x b (d + 1) hd) 0 ∈ Γ) :
    ∀ j : Nat,
      GStarBounded 0 Γ
        (qIff (andPrefix (xSub x b (d + 1) hd) (j + 1))
          (andPrefix (xSub x b d (Nat.le_of_succ_le hd)) j) :: Δ)
        (polyCost ((j + 1) * (2000 * (j + 1) + 2000)) Γ Δ)
  | 0 =>
      let b0 := bitAt (xSub x b (d + 1) hd) 0
      have hb0QF : IsQFree b0 = true := isQFree_bitAt (bitVecAtom_xSub x b (d + 1) hd) 0
      have hb0Sz : qSize b0 = 1 := qSize_bitAt (bitVecAtom_xSub x b (d + 1) hd) 0
      ((g0StarBRule (k := 1) ![b0] (fun r => by fin_cases r; exact hb0QF)
        [.var 0] (BoolForm.iff (.and .top (.var 0)) .top) Γ Δ (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hLsb)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq hb0Sz)
        (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR
        rfl).mono (polyCost_mono (by decide) Γ Δ)
  | j + 1 => by
      let u1 := xSub x b (d + 1) hd
      let u0 := xSub x b d (Nat.le_of_succ_le hd)
      have hu1 := bitVecAtom_xSub x b (d + 1) hd
      have hu0 := bitVecAtom_xSub x b d (Nat.le_of_succ_le hd)
      let P1 := andPrefix u1 (j + 1)
      let P0 := andPrefix u0 j
      let bit := bitAt u0 j
      let iffP := qIff P1 P0
      let goal := qIff (andPrefix u1 (j + 2)) (andPrefix u0 (j + 1))
      have dIH := g0StarB_andPrefix_cons_true x b d hd hLsb j (Δ := goal :: Δ)
      have hBitEq : bitAt u1 (j + 1) = bit := xSub_bit_succ x b d hd j
      have hIffQF : IsQFree iffP = true :=
        isQFree_qIff (isQFree_andPrefix hu1 (j + 1)) (isQFree_andPrefix hu0 j)
      have hSz1 : qSize P1 = 2 * (j + 1) + 1 := qSize_andPrefix hu1 (j + 1)
      have hSz0 : qSize P0 = 2 * j + 1 := qSize_andPrefix hu0 j
      have hSzB : qSize bit = 1 := qSize_bitAt hu0 j
      have hIffSz : qSize iffP ≤ 8 * j + 12 := by
        dsimp only [iffP, qIff]; simp only [qSize, hSz1, hSz0]; omega
      have hGoalSz : qSize goal ≤ 8 * j + 20 := by
        have h12 := qSize_andPrefix hu1 (j + 2)
        have h01 := qSize_andPrefix hu0 (j + 1)
        dsimp only [goal, qIff, u1, u0] at h12 h01 ⊢
        simp only [qSize, h12, h01]; omega
      let dStep := g0StarBRuleR (k := 3) ![P1, P0, bit]
        (fun r => by
          fin_cases r
          · exact isQFree_andPrefix hu1 (j + 1)
          · exact isQFree_andPrefix hu0 j
          · exact isQFree_bitAt hu0 j)
        [BoolForm.iff (.var 0) (.var 1)]
        (BoolForm.iff (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2)))
        (iffP :: Γ) Δ (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
        (2 * j + 3) (by omega)
        (fun r => by
          fin_cases r
          · change qSize P1 ≤ 2 * j + 3; omega
          · change qSize P0 ≤ 2 * j + 3; omega
          · change qSize bit ≤ 2 * j + 3; omega)
        (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
      have hEqGoal : (BoolForm.iff (.and (.var 0) (.var 2)) (.and (.var 1) (.var 2))).inst
          ![P1, P0, bit] = goal := by
        dsimp only [BoolForm.inst, goal, andPrefix]
        rw [hBitEq]; rfl
      exact ((g0StarBCutPolyGen (8 * j + 12) hIffQF hIffSz dIH
        (dStep.castHeadR hEqGoal)).dropRPoly hGoalSz).mono
        (polyCost_mono (by
          clear dStep hIffSz hGoalSz hIffQF dIH hSz1 hSz0 hSzB
          simp only [Nat.mul_add, Nat.add_mul]; omega) Γ Δ)

/-- If `.neg (bitAt u 0)` holds in `Γ`, then `.neg (andPrefix u (j + 1))` holds in `G_0^*`
for every `j`. -/
def g0StarB_andPrefix_false_of_neg_lsb {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u)
    {Γ Δ : List QForm} (hNeg0 : .neg (bitAt u 0) ∈ Γ) :
    ∀ j : Nat,
      GStarBounded 0 Γ (.neg (andPrefix u (j + 1)) :: Δ)
        (polyCost ((j + 1) * (1200 * (j + 1) + 1800)) Γ Δ)
  | 0 =>
      ((g0StarBRule (k := 1) ![bitAt u 0] (fun r => by fin_cases r; exact isQFree_bitAt hu 0)
        [.neg (.var 0)] (.neg (.and .top (.var 0))) Γ Δ (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hNeg0)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hu 0))
        (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR
        rfl).mono (polyCost_mono (by decide) Γ Δ)
  | j + 1 => by
      let P := andPrefix u (j + 1)
      let bit := bitAt u (j + 1)
      let goal := QForm.neg (andPrefix u (j + 2))
      have dIH := g0StarB_andPrefix_false_of_neg_lsb hu hNeg0 j (Δ := goal :: Δ)
      have hSzP : qSize P = 2 * (j + 1) + 1 := qSize_andPrefix hu (j + 1)
      have hSzB : qSize bit = 1 := qSize_bitAt hu (j + 1)
      have hNPQF : IsQFree (.neg P) = true := by
        have h := isQFree_andPrefix hu (j + 1)
        simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h ⊢
        exact h
      have hNPSz : qSize (.neg P) ≤ 2 * j + 4 := by
        simp only [qSize, hSzP]; omega
      have hGSz : qSize goal ≤ 2 * j + 6 := by
        simp only [goal, qSize, qSize_andPrefix hu (j + 2)]; omega
      let dStep := g0StarBRuleR (k := 2) ![P, bit]
        (fun r => by
          fin_cases r
          · exact isQFree_andPrefix hu (j + 1)
          · exact isQFree_bitAt hu (j + 1))
        [.neg (.var 0)] (.neg (.and (.var 0) (.var 1))) (.neg P :: Γ) Δ (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
        (2 * j + 3) (by omega)
        (fun r => by
          fin_cases r
          · change qSize P ≤ 2 * j + 3; omega
          · change qSize bit ≤ 2 * j + 3; omega)
        (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
      exact ((g0StarBCutPolyGen (2 * j + 4) hNPQF hNPSz dIH
        (dStep.castHeadR rfl)).dropRPoly hGSz).mono
        (polyCost_mono (by
          clear dStep hGSz hNPSz hNPQF dIH hSzP hSzB
          simp only [Nat.mul_add, Nat.add_mul]; omega) Γ Δ)

/-- `d`-step loop state of `compileFunc c succFunc inW hin`. -/
private def succLoopVec (c : QCircuit) {ws : Fin 1 → Nat}
    (inW : ∀ i, Fin (ws i) → Nat) (hin : ∀ i j, inW i j < c.size)
    (d : Nat) (hd : d ≤ ws 0) :
    CWireVec (addConstFalse (compileFuncCore (onePV1 0) c
        (fun i => inW i.succ) (fun i => hin i.succ)).circuit).circuit
      (funcOutWidth succFunc ws) :=
  have hWsEq : consBounds (ws 0) (fun i => ws i.succ) = ws := by
    funext i; cases i using Fin.cases <;> rfl
  have WbdEq : funcOutWidth .s1 (consBounds (ws 0) (fun i => ws i.succ)) =
      funcOutWidth .s1 ws := by rw [hWsEq]
  let W0 := ws 0
  let Wba := funcOutWidth (onePV1 0) (fun i => ws i.succ)
  let Wbd := funcOutWidth .s1 ws
  let Wout := Nat.max Wba Wbd
  let rBase := compileFuncCore (onePV1 0) c (fun i => inW i.succ) (fun i => hin i.succ)
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rBase.ext)
  let rZ := addConstFalse rBase.circuit
  let h2 := rBase.circuit.size_le_of_extends (rBase.circuit.extends_of_logicExtends rZ.ext)
  let eZ := c.logicExtends_trans rBase.ext rZ.ext
  let basePad := padWireVec Wout rBase.wires rZ.wire
  let hBasePad : ∀ j, basePad j < rZ.circuit.size :=
    padWireVec_lt Wout (fun j => Nat.lt_of_lt_of_le (rBase.lt j) h2) rZ.lt
  let hxZ : ∀ j, inW 0 j < rZ.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (hin 0 j) (Nat.le_trans h1 h2)
  compileLRNLoop rZ.circuit (inW 0) rZ.wire hxZ rZ.lt
    (fun c' curW prevW he hc hp =>
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZ he))
      compileFuncCore (.comp .s1 (fun _ => .comp .half (fun _ => .proj 0))) c'
        (consWires curW (consWires prevW (fun i => inW i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))))
    (fun c' curW prevW he hc hp =>
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZ he))
      compileFuncCore (.comp .s0 (fun _ => .proj 1)) c'
        (consWires curW (consWires prevW (fun i => inW i.succ)))
        (consWires_lt hc (consWires_lt hp (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))))
    (fun c' curW he hc =>
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZ he))
      let rB := compileFuncCore .s1 c' (consWires curW (fun i => inW i.succ))
        (consWires_lt hc (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz))
      ⟨rB.circuit, fun j => rB.wires ⟨j.val, by rw [WbdEq]; exact j.isLt⟩,
        rB.ext, fun j => rB.lt _⟩)
    (Nat.le_max_right Wba Wbd) basePad hBasePad d hd

/-- Pure `Nat` budget bound for `g0StarBAccumCuts` with quadratic per-bit cost. -/
private theorem succ_accum_quad_le (W C : Nat) (hC : C ≤ 12000) :
    (W + 2) * ((C * ((4 + W) * (4 + W))) + (8 * (W + 2) + 25) + 2) +
      (C * ((4 + W) * (4 + W))) + 1 ≤
      16000 * ((4 + W) * (4 + W) * (4 + W)) := by
  let M := 4 + W
  have hM4 : 4 ≤ M := by dsimp only [M]; omega
  have h1M : 1 ≤ M := by omega
  have hW2 : W + 2 ≤ M := by dsimp only [M]; omega
  have hM2 : M ≤ M * M := Nat.le_mul_of_pos_left M h1M
  have hSub : (C * (M * M)) + (8 * (W + 2) + 25) + 2 ≤ 12500 * (M * M) := by
    have a1 : C * (M * M) ≤ 12000 * (M * M) := Nat.mul_le_mul_right (M * M) hC
    have a2 : (8 * (W + 2) + 25) + 2 ≤ 500 * (M * M) := by
      have b1 : (8 * (W + 2) + 25) + 2 ≤ 20 * M := by dsimp only [M]; omega
      exact Nat.le_trans b1 (Nat.le_trans (Nat.mul_le_mul_right M (by decide : 20 ≤ 500))
        (Nat.mul_le_mul_left 500 hM2))
    have a3 := Nat.add_le_add a1 a2
    rw [← Nat.add_mul] at a3
    simpa only [Nat.add_assoc] using a3
  have hProd : (W + 2) * ((C * (M * M)) + (8 * (W + 2) + 25) + 2) ≤ 12500 * (M * M * M) := by
    have p1 := Nat.mul_le_mul hW2 hSub
    have p2 : M * (12500 * (M * M)) = 12500 * (M * M * M) := by
      rw [← Nat.mul_assoc M 12500 (M * M), Nat.mul_comm M 12500, Nat.mul_assoc 12500 M (M * M),
        Nat.mul_assoc M M M]
    rw [p2] at p1; exact p1
  have hTail : (C * (M * M)) + 1 ≤ 3500 * (M * M * M) := by
    have t1 : (C * (M * M)) + 1 ≤ 12500 * (M * M) := by
      have u1 : C * (M * M) ≤ 12000 * (M * M) := Nat.mul_le_mul_right (M * M) hC
      have u2 : 1 ≤ 500 * (M * M) := Nat.le_trans h1M (Nat.le_trans hM2
        (Nat.le_mul_of_pos_left (M * M) (by decide)))
      have u3 := Nat.add_le_add u1 u2
      rw [← Nat.add_mul] at u3; exact u3
    have t2 : 12500 * (M * M) ≤ 3500 * (4 * (M * M)) := by
      rw [← Nat.mul_assoc 3500 4 (M * M)]
      exact Nat.mul_le_mul_right (M * M) (by decide)
    have t3 : 4 * (M * M) ≤ M * M * M := by
      rw [Nat.mul_comm 4 (M * M)]
      exact Nat.mul_le_mul_left (M * M) hM4
    exact Nat.le_trans t1 (Nat.le_trans t2 (Nat.mul_le_mul_left 3500 t3))
  have hs : 12500 * (M * M * M) + 3500 * (M * M * M) = 16000 * (M * M * M) := by
    rw [← Nat.add_mul]
  exact le_add3_of_eq hProd hTail hs

/-- Exact `qSize` bound `qSize (qIff y (qIte c t e)) ≤ 25` for unit-size atoms. -/
private theorem qSize_qIff_qIte {y c t e : QForm}
    (hy : qSize y = 1) (hc : qSize c = 1) (ht : qSize t = 1) (he : qSize e = 1) :
    qSize (qIff y (qIte c t e)) ≤ 25 := by
  dsimp only [qIff, qIte]
  simp only [qSize, hy, hc, ht, he]
  decide

/-- Pure `Nat` budget bound for `k = 0` of `g0StarB_succStep_raw`. -/
private theorem raw_zero_arith (W : Nat) :
    8500 + (400 * 1 + 1000) + 25 + 5 + 25 + 2 ≤ 12000 * ((4 + W) * (4 + W)) := by
  have hM4 : 4 ≤ 4 + W := Nat.le_add_right 4 W
  have hc : 8500 + (400 * 1 + 1000) + 25 + 5 + 25 + 2 ≤ 12000 * (4 * 4) := by decide
  exact Nat.le_trans hc (Nat.mul_le_mul_left 12000 (Nat.mul_le_mul hM4 hM4))

/-- Pure `Nat` budget bound for the true branch of `g0StarB_succStep_raw`. -/
private theorem raw_brT_arith (W j : Nat) (hj : j < W + 1) :
    (j + 1) * (2000 * (j + 1) + 2000) +
      ((400 * 1 + 1000) + (400 * (2 * j + 3) + 1000) + 7 + 5) +
      (8 * j + 12) + 5 ≤ 4000 * ((4 + W) * (4 + W)) := by
  let M := 4 + W
  have h1M : 1 ≤ M := by dsimp only [M]; omega
  have hj1 : j + 1 ≤ M := by dsimp only [M]; omega
  have p1 : 2000 * (j + 1) + 2000 ≤ 2000 * M := by dsimp only [M]; omega
  have p2 : (j + 1) * (2000 * (j + 1) + 2000) ≤ 2000 * (M * M) := by
    have z := Nat.mul_le_mul hj1 p1
    have eq1 : M * (2000 * M) = 2000 * (M * M) := by
      rw [← Nat.mul_assoc M 2000 M, Nat.mul_comm M 2000, Nat.mul_assoc]
    rw [eq1] at z; exact z
  have p3 : ((400 * 1 + 1000) + (400 * (2 * j + 3) + 1000) + 7 + 5) + (8 * j + 12) + 5 ≤
      2000 * (M * M) := by
    have u1 : ((400 * 1 + 1000) + (400 * (2 * j + 3) + 1000) + 7 + 5) + (8 * j + 12) + 5 ≤
        1000 * M := by clear p1 p2 hj1 h1M; dsimp only [M]; omega
    exact Nat.le_trans u1 (Nat.le_trans (Nat.mul_le_mul_right M (by decide : 1000 ≤ 2000))
      (Nat.mul_le_mul_left 2000 (Nat.le_mul_of_pos_left M h1M)))
  have hs := Nat.add_le_add p2 p3
  rw [← Nat.add_mul] at hs
  simpa only [Nat.add_assoc] using hs

/-- Pure `Nat` budget bound for the false branch of `g0StarB_succStep_raw`. -/
private theorem raw_brF_arith (W j : Nat) (hj : j < W + 1) :
    (j + 1) * (1200 * (j + 1) + 1800) +
      ((400 * 1 + 1000) + (400 * (2 * j + 3) + 1000) + 7 + 5) +
      (2 * j + 4) + 5 ≤ 4000 * ((4 + W) * (4 + W)) := by
  have h1 : 1200 * (j + 1) + 1800 ≤ 2000 * (j + 1) + 2000 := by omega
  have h2 := Nat.mul_le_mul_left (j + 1) h1
  have h3 : 2 * j + 4 ≤ 8 * j + 12 := by omega
  exact Nat.le_trans
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right h2 _) h3) 5)
    (raw_brT_arith W j hj)

/-- Pure `Nat` outer step bound for `j + 1` in `g0StarB_succStep_raw`. -/
private theorem raw_step_arith (W j : Nat) (_hj : j < W + 1) :
    8500 + (1400 + (4000 * ((4 + W) * (4 + W)) + 4000 * ((4 + W) * (4 + W)) + 1 + 10) + 7 + 5) +
      25 + 5 + (8 * (W + 2) + 25) + 2 ≤ 12000 * ((4 + W) * (4 + W)) := by
  let M := 4 + W
  have h1M : 1 ≤ M := by dsimp only [M]; omega
  have hMQ : M ≤ M * M := Nat.le_mul_of_pos_left M h1M
  have hLin : 8500 + 1400 + 1 + 10 + 7 + 5 + 25 + 5 + (8 * (W + 2) + 25) + 2 ≤
      4000 * (M * M) := by
    have b1 : 8500 + 1400 + 1 + 10 + 7 + 5 + 25 + 5 + (8 * (W + 2) + 25) + 2 ≤ 2600 * M := by
      dsimp only [M]; omega
    exact Nat.le_trans b1 (Nat.le_trans (Nat.mul_le_mul_right M (by decide : 2600 ≤ 4000))
      (Nat.mul_le_mul_left 4000 hMQ))
  have hGen : ∀ Q L : Nat, L ≤ 4000 * Q →
      8500 + (1400 + (4000 * Q + 4000 * Q + 1 + 10) + 7 + 5) +
        25 + 5 + (8 * (W + 2) + 25) + 2 = L + (4000 * Q + 4000 * Q) →
      8500 + (1400 + (4000 * Q + 4000 * Q + 1 + 10) + 7 + 5) +
        25 + 5 + (8 * (W + 2) + 25) + 2 ≤ 12000 * Q := by
    intro Q L hL hEq
    rw [hEq]
    have s1 := Nat.add_le_add_right hL (4000 * Q + 4000 * Q)
    simpa only [← Nat.add_mul] using s1
  exact hGen (M * M) _ hLin (by omega)

/-- Pure `Nat` budget bound for the false branch of `g0StarB_succStep_next`. -/
private theorem next_zf_arith (W : Nat) :
    (400 * 1 + 1000) + (400 * (4 * (W + 2) + 10) + 1000) + 7 + 5 ≤
      4000 * ((4 + W) * (4 + W)) := by
  let M := 4 + W
  have h1M : 1 ≤ M := by dsimp only [M]; omega
  have hMQ : M ≤ M * M := Nat.le_mul_of_pos_left M h1M
  have a1 : (400 * 1 + 1000) + (400 * (4 * (W + 2) + 10) + 1000) + 7 + 5 ≤ 2500 * M := by
    dsimp only [M]; omega
  exact Nat.le_trans a1 (Nat.le_trans (Nat.mul_le_mul_right M (by decide : 2500 ≤ 4000))
    (Nat.mul_le_mul_left 4000 hMQ))

/-- Pure `Nat` budget bound for `k = m + 1` in the true branch of `g0StarB_succStep_next`. -/
private theorem next_zt_succ_arith (W m : Nat) (hm : m + 1 < W + 2) :
    ((2000 * (4 + W) + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
      (((2000 * (4 + W) + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
        ((m + 1) * (1200 * (m + 1) + 1800) +
          ((m + 1) * (1200 * (m + 1) + 1800) +
            ((400 * (2 * m + 3) + 1000) + (400 * (2 * m + 3) + 1000) + 7 + 5) +
            (2 * m + 4) + 5) +
          (2 * m + 4) + 5) + 2 + 5) + 2 + 5 ≤ 4000 * ((4 + W) * (4 + W)) := by
  let M := 4 + W
  have hm3 : (m + 1) + 3 ≤ M := by dsimp only [M]; omega
  have p1 : 1200 * (m + 1) + 1800 ≤ 1200 * M := by dsimp only [M]; omega
  have pSlack : (m + 1) * (1200 * (m + 1) + 1800) + 3600 * M ≤ 1200 * (M * M) := by
    have z1 := Nat.mul_le_mul_left (m + 1) p1
    have z2 : (m + 1) * (1200 * M) + 3 * (1200 * M) ≤ M * (1200 * M) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right (1200 * M) hm3
    have eq1 : 3 * (1200 * M) = 3600 * M := by rw [← Nat.mul_assoc]
    have eq2 : M * (1200 * M) = 1200 * (M * M) := by
      rw [← Nat.mul_assoc M 1200 M, Nat.mul_comm M 1200, Nat.mul_assoc]
    rw [eq1, eq2] at z2
    exact Nat.le_trans (Nat.add_le_add_right z1 (3600 * M)) z2
  have pLin : ((2000 * M + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
      ((2000 * M + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
      ((400 * (2 * m + 3) + 1000) + (400 * (2 * m + 3) + 1000) + 7 + 5) +
      (2 * m + 4) + 5 + (2 * m + 4) + 5 + 2 + 5 + 2 + 5 ≤ 6000 * M := by
    clear pSlack p1 hm3
    have u1 : (400 * 1 + 1000) + 7 + 5 + 2 + 2 + ((400 * 1 + 1000) + 7 + 5 + 2 + 2) +
        ((400 * (2 * m + 3) + 1000) + (400 * (2 * m + 3) + 1000) + 7 + 5) +
        (2 * m + 4) + 5 + (2 * m + 4) + 5 + 2 + 5 + 2 + 5 ≤ 2000 * M := by
      dsimp only [M]; omega
    have hGen : ∀ A U : Nat, U ≤ 2000 * A →
        ((2000 * A + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
          ((2000 * A + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
          ((400 * (2 * m + 3) + 1000) + (400 * (2 * m + 3) + 1000) + 7 + 5) +
          (2 * m + 4) + 5 + (2 * m + 4) + 5 + 2 + 5 + 2 + 5 = 2000 * A + 2000 * A + U →
        ((2000 * A + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
          ((2000 * A + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
          ((400 * (2 * m + 3) + 1000) + (400 * (2 * m + 3) + 1000) + 7 + 5) +
          (2 * m + 4) + 5 + (2 * m + 4) + 5 + 2 + 5 + 2 + 5 ≤ 6000 * A := by
      intro A U hU hEq; rw [hEq]; omega
    have hId : ∀ A : Nat,
        ((2000 * A + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
          ((2000 * A + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
          ((400 * (2 * m + 3) + 1000) + (400 * (2 * m + 3) + 1000) + 7 + 5) +
          (2 * m + 4) + 5 + (2 * m + 4) + 5 + 2 + 5 + 2 + 5 =
        2000 * A + 2000 * A +
          ((400 * 1 + 1000) + 7 + 5 + 2 + 2 + ((400 * 1 + 1000) + 7 + 5 + 2 + 2) +
            ((400 * (2 * m + 3) + 1000) + (400 * (2 * m + 3) + 1000) + 7 + 5) +
            (2 * m + 4) + 5 + (2 * m + 4) + 5 + 2 + 5 + 2 + 5) := by
      intro A; clear u1 hGen hm; omega
    exact hGen M _ u1 (hId M)
  have hComb : ∀ (T Q L : Nat),
      T + 3600 * M ≤ 1200 * Q →
      L ≤ 6000 * M →
      ((2000 * M + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
        (((2000 * M + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
          (T + (T + ((400 * (2 * m + 3) + 1000) + (400 * (2 * m + 3) + 1000) + 7 + 5) +
            (2 * m + 4) + 5) + (2 * m + 4) + 5) + 2 + 5) + 2 + 5 = T + T + L →
      ((2000 * M + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
        (((2000 * M + (400 * 1 + 1000) + 7 + 5) + 2 + 2) +
          (T + (T + ((400 * (2 * m + 3) + 1000) + (400 * (2 * m + 3) + 1000) + 7 + 5) +
            (2 * m + 4) + 5) + (2 * m + 4) + 5) + 2 + 5) + 2 + 5 ≤ 4000 * Q := by
    intro T Q L hT hL hEq
    rw [hEq]
    have h2 : T + T + 7200 * M ≤ 2400 * Q := by
      have s := Nat.add_le_add hT hT
      have s2 : (T + 3600 * M) + (T + 3600 * M) = T + T + 7200 * M := by omega
      rw [s2, ← Nat.add_mul] at s; exact s
    have h3 : T + T + L ≤ T + T + 7200 * M := Nat.add_le_add_left
      (Nat.le_trans hL (Nat.mul_le_mul_right M (by decide : 6000 ≤ 7200))) (T + T)
    exact Nat.le_trans h3 (Nat.le_trans h2 (Nat.mul_le_mul_right Q (by decide : 2400 ≤ 4000)))
  exact hComb _ (M * M) _ pSlack pLin (by omega)

/-- Pure `Nat` outer budget bound for `dZT` in `g0StarB_succStep_next`. -/
private theorem next_zt_top_arith (W : Nat) :
    (400 * 1 + 1000) +
      (2000 * (4 + W) + (2000 * (4 + W) + 4000 * ((4 + W) * (4 + W)) + 7 + 5) + 7 + 5) +
      7 + 5 ≤ 5500 * ((4 + W) * (4 + W)) := by
  let M := 4 + W
  have hM4 : 4 ≤ M := by dsimp only [M]; omega
  have a1 : (400 * 1 + 1000) + 2000 * M + 2000 * M + 7 + 5 + 7 + 5 + 7 + 5 ≤ 1500 * (M * M) := by
    have b1 : (400 * 1 + 1000) + 2000 * M + 2000 * M + 7 + 5 + 7 + 5 + 7 + 5 ≤ 5000 * M := by
      dsimp only [M]; omega
    have b2 : 5000 * M ≤ 1500 * (4 * M) := by
      rw [← Nat.mul_assoc 1500 4 M]
      exact Nat.mul_le_mul_right M (by decide)
    exact Nat.le_trans b1 (Nat.le_trans b2 (Nat.mul_le_mul_left 1500 (Nat.mul_le_mul_right M hM4)))
  have hGen : ∀ Q L : Nat, L ≤ 1500 * Q →
      (400 * 1 + 1000) + (2000 * M + (2000 * M + 4000 * Q + 7 + 5) + 7 + 5) + 7 + 5 =
        L + 4000 * Q →
      (400 * 1 + 1000) + (2000 * M + (2000 * M + 4000 * Q + 7 + 5) + 7 + 5) + 7 + 5 ≤
        5500 * Q := by
    intro Q L hL hEq; rw [hEq]
    simpa only [← Nat.add_mul] using Nat.add_le_add_right hL (4000 * Q)
  exact hGen (M * M) _ a1 (by omega)

/-- Pure `Nat` outer step bound for `g0StarB_succStep_next`. -/
private theorem next_step_arith (W : Nat) :
    8500 + (8500 + (5500 * ((4 + W) * (4 + W)) + 4000 * ((4 + W) * (4 + W)) + 1 + 10) + 25 + 5) +
      25 + 5 + (8 * (W + 2) + 25) + 2 ≤ 12000 * ((4 + W) * (4 + W)) := by
  let M := 4 + W
  have hM4 : 4 ≤ M := by dsimp only [M]; omega
  have a1 : 8500 + 8500 + 1 + 10 + 25 + 5 + 25 + 5 + (8 * (W + 2) + 25) + 2 ≤
      2500 * (M * M) := by
    have b1 : 8500 + 8500 + 1 + 10 + 25 + 5 + 25 + 5 + (8 * (W + 2) + 25) + 2 ≤ 5000 * M := by
      dsimp only [M]; omega
    have b2 : 5000 * M ≤ 2500 * (4 * M) := by
      rw [← Nat.mul_assoc 2500 4 M]
      exact Nat.mul_le_mul_right M (by decide)
    exact Nat.le_trans b1 (Nat.le_trans b2 (Nat.mul_le_mul_left 2500 (Nat.mul_le_mul_right M hM4)))
  have hGen : ∀ Q L : Nat, L ≤ 2500 * Q →
      8500 + (8500 + (5500 * Q + 4000 * Q + 1 + 10) + 25 + 5) +
        25 + 5 + (8 * (W + 2) + 25) + 2 = L + (5500 * Q + 4000 * Q) →
      8500 + (8500 + (5500 * Q + 4000 * Q + 1 + 10) + 25 + 5) +
        25 + 5 + (8 * (W + 2) + 25) + 2 ≤ 12000 * Q := by
    intro Q L hL hEq; rw [hEq]
    simpa only [← Nat.add_mul] using Nat.add_le_add_right hL (5500 * Q + 4000 * Q)
  exact hGen (M * M) _ a1 (by omega)

/-- Base bit `k = 0` helper for `g0StarB_succStep_raw`. -/
private def g0StarB_succRaw_zero {W d Ws0 Ws1 Wraw : Nat}
    {u1 : BitVecQ (d + 1)} {vS0 : BitVecQ Ws0} {vS1 : BitVecQ Ws1} {vRaw : BitVecQ Wraw}
    (hu1 : BitVecAtom u1) (hvS0 : BitVecAtom vS0) (hvS1 : BitVecAtom vS1) (hvRaw : BitVecAtom vRaw)
    (b0 : QForm) (hb0QF : IsQFree b0 = true) (hb0Sz : qSize b0 = 1)
    {Γk Δ : List QForm}
    (hLsb : bitAt u1 0 = b0)
    (hS1_0 : qIff (bitAt vS1 0) .bot ∈ Γk)
    (hS0_0 : qIff (bitAt vS0 0) .top ∈ Γk)
    (dIte : GStarBounded 0 Γk
      (qIff (bitAt vRaw 0) (qIte b0 (bitAt vS1 0) (bitAt vS0 0)) :: bvSuccBit u1 vRaw 0 :: Δ)
      (polyCost 8500 Γk (bvSuccBit u1 vRaw 0 :: Δ))) :
    GStarBounded 0 Γk (bvSuccBit u1 vRaw 0 :: Δ)
      (polyCost (12000 * ((4 + W) * (4 + W))) Γk Δ) :=
  let iteF := qIff (bitAt vRaw 0) (qIte b0 (bitAt vS1 0) (bitAt vS0 0))
  have hIteQF : IsQFree iteF = true :=
    isQFree_qIff (isQFree_bitAt hvRaw 0)
      (isQFree_qIte hb0QF (isQFree_bitAt hvS1 0) (isQFree_bitAt hvS0 0))
  have hIteSz : qSize iteF ≤ 25 :=
    qSize_qIff_qIte (qSize_bitAt hvRaw 0) hb0Sz (qSize_bitAt hvS1 0) (qSize_bitAt hvS0 0)
  let dR0 := g0StarBRuleR (k := 4) ![bitAt vRaw 0, b0, bitAt vS1 0, bitAt vS0 0]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvRaw 0
      · exact hb0QF
      · exact isQFree_bitAt hvS1 0
      · exact isQFree_bitAt hvS0 0)
    [BoolForm.iff (.var 0)
      (.or (.and (.var 1) (.var 2)) (.and (.neg (.var 1)) (.var 3))),
     BoolForm.iff (.var 2) .bot, BoolForm.iff (.var 3) .top]
    (BoolForm.iff (.var 0) (qXorBF (.var 1) .top))
    (iteF :: Γk) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hS1_0
      · exact List.mem_cons_of_mem _ hS0_0)
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq (qSize_bitAt hvRaw 0)
      · exact Nat.le_of_eq hb0Sz
      · exact Nat.le_of_eq (qSize_bitAt hvS1 0)
      · exact Nat.le_of_eq (qSize_bitAt hvS0 0))
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
  have hG0 : (BoolForm.iff (.var 0) (qXorBF (.var 1) .top)).inst
      ![bitAt vRaw 0, b0, bitAt vS1 0, bitAt vS0 0] = bvSuccBit u1 vRaw 0 := by
    dsimp only [BoolForm.inst, bvSuccBit, andPrefix]; rw [hLsb]; rfl
  ((g0StarBCutPolyGen 25 hIteQF hIteSz dIte (dR0.castHeadR hG0)).dropRPoly
    (Nat.le_trans (qSize_bvSuccBit_le hu1 hvRaw 0) (by decide : 8 * 0 + 25 ≤ 25))).mono
    (polyCost_mono (raw_zero_arith W) Γk Δ)

/-- True branch (`b0 ∈ ...`) helper for `j + 1` in `g0StarB_succStep_raw`. -/
private def g0StarB_succRaw_brT {W d Wout Ws0 Ws1 Wraw j : Nat} (hjLt : j < W + 1)
    {u0 : BitVecQ d} {u1 : BitVecQ (d + 1)}
    {vPrev : BitVecQ Wout} {vS0 : BitVecQ Ws0} {vS1 : BitVecQ Ws1} {vRaw : BitVecQ Wraw}
    (hu0 : BitVecAtom u0) (hu1 : BitVecAtom u1) (hvPrev : BitVecAtom vPrev)
    (hvS0 : BitVecAtom vS0) (hvRaw : BitVecAtom vRaw)
    (b0 : QForm) (hb0QF : IsQFree b0 = true) (hb0Sz : qSize b0 = 1)
    {ΓBase Δ : List QForm}
    (hBitU1 : bitAt u1 (j + 1) = bitAt u0 j)
    (hS1_j : bitAt vS1 (j + 1) = bitAt vPrev j)
    (hIteMem : qIff (bitAt vRaw (j + 1)) (qIte b0 (bitAt vS1 (j + 1)) (bitAt vS0 (j + 1))) ∈ ΓBase)
    (hIHj : bvSuccBit u0 vPrev j ∈ ΓBase)
    (dPref : GStarBounded 0 (b0 :: ΓBase)
      (qIff (andPrefix u1 (j + 1)) (andPrefix u0 j) :: bvSuccBit u1 vRaw (j + 1) :: Δ)
      (polyCost ((j + 1) * (2000 * (j + 1) + 2000))
        (b0 :: ΓBase) (bvSuccBit u1 vRaw (j + 1) :: Δ))) :
    GStarBounded 0 (b0 :: ΓBase) (bvSuccBit u1 vRaw (j + 1) :: Δ)
      (polyCost (4000 * ((4 + W) * (4 + W))) (b0 :: ΓBase) (bvSuccBit u1 vRaw (j + 1) :: Δ)) :=
  let prefEq := qIff (andPrefix u1 (j + 1)) (andPrefix u0 j)
  have hPrefQF : IsQFree prefEq = true :=
    isQFree_qIff (isQFree_andPrefix hu1 (j + 1)) (isQFree_andPrefix hu0 j)
  have hPrefSz : qSize prefEq ≤ 8 * j + 12 := by
    dsimp only [prefEq, qIff]
    simp only [qSize, qSize_andPrefix hu1 (j + 1), qSize_andPrefix hu0 j]; omega
  let rawEqPrev := qIff (bitAt vRaw (j + 1)) (bitAt vPrev j)
  have hRPQF : IsQFree rawEqPrev = true :=
    isQFree_qIff (isQFree_bitAt hvRaw (j + 1)) (isQFree_bitAt hvPrev j)
  have hRPSz : qSize rawEqPrev ≤ 7 := by
    dsimp only [rawEqPrev, qIff]
    simp only [qSize, qSize_bitAt hvRaw (j + 1), qSize_bitAt hvPrev j]; decide
  let dRP := (g0StarBRule (k := 4)
    ![bitAt vRaw (j + 1), b0, bitAt vPrev j, bitAt vS0 (j + 1)]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvRaw (j + 1)
      · exact hb0QF
      · exact isQFree_bitAt hvPrev j
      · exact isQFree_bitAt hvS0 (j + 1))
    [.var 1,
     BoolForm.iff (.var 0)
       (.or (.and (.var 1) (.var 2)) (.and (.neg (.var 1)) (.var 3)))]
    (BoolForm.iff (.var 0) (.var 2))
    (prefEq :: b0 :: ΓBase) (bvSuccBit u1 vRaw (j + 1) :: Δ) (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · change qIff (bitAt vRaw (j + 1)) (qIte b0 (bitAt vPrev j) (bitAt vS0 (j + 1))) ∈
          prefEq :: b0 :: ΓBase
        rw [← hS1_j]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hIteMem))
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq (qSize_bitAt hvRaw (j + 1))
      · exact Nat.le_of_eq hb0Sz
      · exact Nat.le_of_eq (qSize_bitAt hvPrev j)
      · exact Nat.le_of_eq (qSize_bitAt hvS0 (j + 1)))
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩).castR rfl
  let dCombT := g0StarBRuleR (k := 5)
    ![bitAt vRaw (j + 1), bitAt vPrev j, bitAt u0 j,
      andPrefix u0 j, andPrefix u1 (j + 1)]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvRaw (j + 1)
      · exact isQFree_bitAt hvPrev j
      · exact isQFree_bitAt hu0 j
      · exact isQFree_andPrefix hu0 j
      · exact isQFree_andPrefix hu1 (j + 1))
    [BoolForm.iff (.var 0) (.var 1),
     BoolForm.iff (.var 1) (qXorBF (.var 2) (.var 3)),
     BoolForm.iff (.var 4) (.var 3)]
    (BoolForm.iff (.var 0) (qXorBF (.var 2) (.var 4)))
    (rawEqPrev :: prefEq :: b0 :: ΓBase) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hIHj))
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    (2 * j + 3) (Nat.le_add_left 1 (2 * j + 2))
    (fun r => by
      fin_cases r
      · change qSize (bitAt vRaw (j + 1)) ≤ 2 * j + 3
        rw [qSize_bitAt hvRaw (j + 1)]; exact Nat.le_add_left 1 (2 * j + 2)
      · change qSize (bitAt vPrev j) ≤ 2 * j + 3
        rw [qSize_bitAt hvPrev j]; exact Nat.le_add_left 1 (2 * j + 2)
      · change qSize (bitAt u0 j) ≤ 2 * j + 3
        rw [qSize_bitAt hu0 j]; exact Nat.le_add_left 1 (2 * j + 2)
      · change qSize (andPrefix u0 j) ≤ 2 * j + 3
        rw [qSize_andPrefix hu0 j]; exact Nat.add_le_add_left (by decide) (2 * j)
      · change qSize (andPrefix u1 (j + 1)) ≤ 2 * j + 3
        rw [qSize_andPrefix hu1 (j + 1)]; exact Nat.le_refl _)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
  have hGT : (BoolForm.iff (.var 0) (qXorBF (.var 2) (.var 4))).inst
      ![bitAt vRaw (j + 1), bitAt vPrev j, bitAt u0 j,
        andPrefix u0 j, andPrefix u1 (j + 1)] = bvSuccBit u1 vRaw (j + 1) := by
    dsimp only [BoolForm.inst, bvSuccBit]; rw [hBitU1]; rfl
  let dC1 := g0StarBCutPolyGen 7 hRPQF hRPSz dRP (dCombT.castHeadR hGT)
  (g0StarBCutPolyGen (8 * j + 12) hPrefQF hPrefSz dPref dC1).mono
    (polyCost_mono (raw_brT_arith W j hjLt) (b0 :: ΓBase) (bvSuccBit u1 vRaw (j + 1) :: Δ))

/-- False branch (`.neg b0 ∈ ...`) helper for `j + 1` in `g0StarB_succStep_raw`. -/
private def g0StarB_succRaw_brF {W d Ws0 Ws1 Wraw j : Nat} (hjLt : j < W + 1)
    {u0 : BitVecQ d} {u1 : BitVecQ (d + 1)}
    {vS0 : BitVecQ Ws0} {vS1 : BitVecQ Ws1} {vRaw : BitVecQ Wraw}
    (hu0 : BitVecAtom u0) (hu1 : BitVecAtom u1)
    (hvS0 : BitVecAtom vS0) (hvS1 : BitVecAtom vS1) (hvRaw : BitVecAtom vRaw)
    (b0 : QForm) (hb0QF : IsQFree b0 = true) (hb0Sz : qSize b0 = 1)
    {ΓBase Δ : List QForm}
    (hLsb : bitAt u1 0 = b0)
    (hBitU1 : bitAt u1 (j + 1) = bitAt u0 j)
    (hIteMem : qIff (bitAt vRaw (j + 1)) (qIte b0 (bitAt vS1 (j + 1)) (bitAt vS0 (j + 1))) ∈ ΓBase)
    (hS0Mem : qIff (bitAt vS0 (j + 1)) (bitAt u0 j) ∈ ΓBase) :
    GStarBounded 0 (.neg b0 :: ΓBase) (bvSuccBit u1 vRaw (j + 1) :: Δ)
      (polyCost (4000 * ((4 + W) * (4 + W))) (.neg b0 :: ΓBase) (bvSuccBit u1 vRaw (j + 1) :: Δ)) :=
  have hNegMem : .neg (bitAt u1 0) ∈ QForm.neg b0 :: ΓBase := by
    rw [hLsb]; exact List.mem_cons_self
  let dNegP := g0StarB_andPrefix_false_of_neg_lsb hu1 hNegMem j
    (Δ := bvSuccBit u1 vRaw (j + 1) :: Δ)
  let negP := QForm.neg (andPrefix u1 (j + 1))
  have hNPQF : IsQFree negP = true := by
    have h := isQFree_andPrefix hu1 (j + 1)
    simp only [negP, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h ⊢; exact h
  have hNPSz : qSize negP ≤ 2 * j + 4 := by
    simp only [negP, qSize, qSize_andPrefix hu1 (j + 1)]
    exact Nat.le_refl (2 * (j + 1) + 1 + 1)
  let rawEqU0 := qIff (bitAt vRaw (j + 1)) (bitAt u0 j)
  have hRUQF : IsQFree rawEqU0 = true :=
    isQFree_qIff (isQFree_bitAt hvRaw (j + 1)) (isQFree_bitAt hu0 j)
  have hRUSz : qSize rawEqU0 ≤ 7 := by
    dsimp only [rawEqU0, qIff]
    simp only [qSize, qSize_bitAt hvRaw (j + 1), qSize_bitAt hu0 j]; decide
  let dRU := (g0StarBRule (k := 5)
    ![bitAt vRaw (j + 1), b0, bitAt vS1 (j + 1), bitAt vS0 (j + 1), bitAt u0 j]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvRaw (j + 1)
      · exact hb0QF
      · exact isQFree_bitAt hvS1 (j + 1)
      · exact isQFree_bitAt hvS0 (j + 1)
      · exact isQFree_bitAt hu0 j)
    [.neg (.var 1),
     BoolForm.iff (.var 0)
       (.or (.and (.var 1) (.var 2)) (.and (.neg (.var 1)) (.var 3))),
     BoolForm.iff (.var 3) (.var 4)]
    (BoolForm.iff (.var 0) (.var 4))
    (negP :: .neg b0 :: ΓBase) (bvSuccBit u1 vRaw (j + 1) :: Δ) (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hIteMem)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS0Mem))
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq (qSize_bitAt hvRaw (j + 1))
      · exact Nat.le_of_eq hb0Sz
      · exact Nat.le_of_eq (qSize_bitAt hvS1 (j + 1))
      · exact Nat.le_of_eq (qSize_bitAt hvS0 (j + 1))
      · exact Nat.le_of_eq (qSize_bitAt hu0 j))
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castR rfl
  let dCombF := g0StarBRuleR (k := 3)
    ![bitAt vRaw (j + 1), bitAt u0 j, andPrefix u1 (j + 1)]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvRaw (j + 1)
      · exact isQFree_bitAt hu0 j
      · exact isQFree_andPrefix hu1 (j + 1))
    [BoolForm.iff (.var 0) (.var 1), .neg (.var 2)]
    (BoolForm.iff (.var 0) (qXorBF (.var 1) (.var 2)))
    (rawEqU0 :: negP :: .neg b0 :: ΓBase) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    (2 * j + 3) (Nat.le_add_left 1 (2 * j + 2))
    (fun r => by
      fin_cases r
      · change qSize (bitAt vRaw (j + 1)) ≤ 2 * j + 3
        rw [qSize_bitAt hvRaw (j + 1)]; exact Nat.le_add_left 1 (2 * j + 2)
      · change qSize (bitAt u0 j) ≤ 2 * j + 3
        rw [qSize_bitAt hu0 j]; exact Nat.le_add_left 1 (2 * j + 2)
      · change qSize (andPrefix u1 (j + 1)) ≤ 2 * j + 3
        rw [qSize_andPrefix hu1 (j + 1)]; exact Nat.le_refl _)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩
  have hGF : (BoolForm.iff (.var 0) (qXorBF (.var 1) (.var 2))).inst
      ![bitAt vRaw (j + 1), bitAt u0 j, andPrefix u1 (j + 1)] =
      bvSuccBit u1 vRaw (j + 1) := by
    dsimp only [BoolForm.inst, bvSuccBit]; rw [hBitU1]; rfl
  let dC1 := g0StarBCutPolyGen 7 hRUQF hRUSz dRU (dCombF.castHeadR hGF)
  (g0StarBCutPolyGen (2 * j + 4) hNPQF hNPSz dNegP dC1).mono
    (polyCost_mono (raw_brF_arith W j hjLt)
      (.neg b0 :: ΓBase) (bvSuccBit u1 vRaw (j + 1) :: Δ))

/-- Circuit-free `G_0^*` accumulator deriving `accumList (bvSuccBit u1 vRaw) (W + 2)` from
opaque bit-vectors `u0, u1, vPrev, vS0, vS1, vRaw`. -/
private def g0StarB_succStep_raw {W d Wout Ws0 Ws1 Wraw : Nat} (_hd : d + 1 ≤ W)
    {u0 : BitVecQ d} {u1 : BitVecQ (d + 1)}
    {vPrev : BitVecQ Wout} {vS0 : BitVecQ Ws0} {vS1 : BitVecQ Ws1} {vRaw : BitVecQ Wraw}
    (hu0 : BitVecAtom u0) (hu1 : BitVecAtom u1) (hvPrev : BitVecAtom vPrev)
    (hvS0 : BitVecAtom vS0) (hvS1 : BitVecAtom vS1) (hvRaw : BitVecAtom vRaw)
    (b0 : QForm) (hb0QF : IsQFree b0 = true) (hb0Sz : qSize b0 = 1)
    {Γ Δ : List QForm} (BCont : Nat)
    (hLsb : bitAt u1 0 = b0)
    (hBitSucc : ∀ j, bitAt u1 (j + 1) = bitAt u0 j)
    (hAndCons : ∀ {Γ' Δ' : List QForm}, bitAt u1 0 ∈ Γ' → ∀ j : Nat,
      GStarBounded 0 Γ' (qIff (andPrefix u1 (j + 1)) (andPrefix u0 j) :: Δ')
        (polyCost ((j + 1) * (2000 * (j + 1) + 2000)) Γ' Δ'))
    (hS1_0 : qIff (bitAt vS1 0) .bot ∈ Γ)
    (hS0_0 : qIff (bitAt vS0 0) .top ∈ Γ)
    (hS1_succ : ∀ j < W + 1, bitAt vS1 (j + 1) = bitAt vPrev j)
    (hIte : ∀ k < W + 2, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt vRaw k) (qIte b0 (bitAt vS1 k) (bitAt vS0 k)) :: Δ')
        (polyCost 8500 Γ' Δ'))
    (hS0_succ : ∀ j < W + 1, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt vS0 (j + 1)) (bitAt u0 j) :: Δ') (polyCost 1400 Γ' Δ'))
    (hIH : ∀ k < W + 2, bvSuccBit u0 vPrev k ∈ Γ)
    (dCont : GStarBounded 0 (accumList (bvSuccBit u1 vRaw) (W + 2) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (16000 * ((4 + W) * (4 + W) * (4 + W))) Γ Δ) :=
  (g0StarBAccumCuts (bvSuccBit u1 vRaw) (isQFree_bvSuccBit hu1 hvRaw)
    (12000 * ((4 + W) * (4 + W))) (8 * (W + 2) + 25) BCont (W + 2)
    (fun k hk => Nat.le_trans (qSize_bvSuccBit_le hu1 hvRaw k)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_of_lt hk)) 25))
    (fun k hk =>
      match k, hk with
      | 0, hk0 =>
          let Γ0 := accumList (bvSuccBit u1 vRaw) 0 ++ Γ
          have subΓ0 : ∀ a ∈ Γ, a ∈ Γ0 := fun _ h => List.mem_append_right _ h
          g0StarB_succRaw_zero hu1 hvS0 hvS1 hvRaw b0 hb0QF hb0Sz hLsb
            (subΓ0 _ hS1_0) (subΓ0 _ hS0_0)
            (hIte 0 hk0 subΓ0)
      | j + 1, hkj =>
          let Γk := accumList (bvSuccBit u1 vRaw) (j + 1) ++ Γ
          have subΓk : ∀ a ∈ Γ, a ∈ Γk := fun _ h => List.mem_append_right _ h
          have hjLt : j < W + 1 := Nat.lt_of_succ_lt_succ hkj
          let iteF := qIff (bitAt vRaw (j + 1)) (qIte b0 (bitAt vS1 (j + 1)) (bitAt vS0 (j + 1)))
          let s0EqF := qIff (bitAt vS0 (j + 1)) (bitAt u0 j)
          have hIteQF : IsQFree iteF = true :=
            isQFree_qIff (isQFree_bitAt hvRaw (j + 1))
              (isQFree_qIte hb0QF (isQFree_bitAt hvS1 (j + 1)) (isQFree_bitAt hvS0 (j + 1)))
          have hIteSz : qSize iteF ≤ 25 :=
            qSize_qIff_qIte (qSize_bitAt hvRaw (j + 1)) hb0Sz
              (qSize_bitAt hvS1 (j + 1)) (qSize_bitAt hvS0 (j + 1))
          have hS0QF : IsQFree s0EqF = true :=
            isQFree_qIff (isQFree_bitAt hvS0 (j + 1)) (isQFree_bitAt hu0 j)
          have hS0Sz : qSize s0EqF ≤ 7 := by
            dsimp only [s0EqF, qIff]
            simp only [qSize, qSize_bitAt hvS0 (j + 1), qSize_bitAt hu0 j]; decide
          let dBrT := g0StarB_succRaw_brT hjLt hu0 hu1 hvPrev hvS0 hvRaw b0 hb0QF hb0Sz
            (hBitSucc j) (hS1_succ j hjLt)
            (List.mem_cons_of_mem _ List.mem_cons_self)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (subΓk _ (hIH j (Nat.lt_trans (Nat.lt_succ_self j) hkj)))))
            (hAndCons (by rw [hLsb]; exact List.mem_cons_self) j)
          let dBrF := g0StarB_succRaw_brF hjLt hu0 hu1 hvS0 hvS1 hvRaw b0 hb0QF hb0Sz
            hLsb (hBitSucc j)
            (List.mem_cons_of_mem _ List.mem_cons_self)
            List.mem_cons_self
          let dSp := g0StarB_caseSplit b0 1 hb0QF (Nat.le_of_eq hb0Sz) dBrT dBrF
          let dCS0 := g0StarBCutPolyGen 7 hS0QF hS0Sz
            (hS0_succ j hjLt (fun _ h => List.mem_cons_of_mem _ (subΓk _ h))) dSp
          ((g0StarBCutPolyGen 25 hIteQF hIteSz (hIte (j + 1) hkj subΓk) dCS0).dropRPoly
            (Nat.le_trans (qSize_bvSuccBit_le hu1 hvRaw (j + 1))
              (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_of_lt hkj)) 25))).mono
            (polyCost_mono (raw_step_arith W j hjLt) Γk Δ))
    dCont).mono (Nat.add_le_add_left
      (polyCost_mono (succ_accum_quad_le W 12000 (Nat.le_refl 12000)) Γ Δ) BCont)

/-- False branch (`.neg zCond`) helper for `g0StarB_succStep_next`. -/
private def g0StarB_succNext_zf {W d Wout Wraw Wbd k : Nat} (hk : k < W + 2)
    {u1 : BitVecQ (d + 1)} {vPrev vMin vNext : BitVecQ Wout}
    {vRaw : BitVecQ Wraw} {vBd : BitVecQ Wbd}
    (hu1 : BitVecAtom u1) (hvPrev : BitVecAtom vPrev) (hvMin : BitVecAtom vMin)
    (hvNext : BitVecAtom vNext) (hvRaw : BitVecAtom vRaw) (hvBd : BitVecAtom vBd)
    (zCond leW : QForm) (hzQF : IsQFree zCond = true) (hzSz : qSize zCond = 1)
    (hleQF : IsQFree leW = true) (hleSz : qSize leW = 1)
    {ΓNM Δ : List QForm}
    (hleMem : leW ∈ ΓNM)
    (hIteMMem : qIff (bitAt vMin k) (qIte leW (bitAt vRaw k) (bitAt vBd k)) ∈ ΓNM)
    (hIteNMem : qIff (bitAt vNext k) (qIte zCond (bitAt vPrev k) (bitAt vMin k)) ∈ ΓNM)
    (hRawMem : bvSuccBit u1 vRaw k ∈ ΓNM) :
    GStarBounded 0 (.neg zCond :: ΓNM) (bvSuccBit u1 vNext k :: Δ)
      (polyCost (4000 * ((4 + W) * (4 + W))) (.neg zCond :: ΓNM) (bvSuccBit u1 vNext k :: Δ)) :=
  let minEqRaw := qIff (bitAt vMin k) (bitAt vRaw k)
  have hMRQF : IsQFree minEqRaw = true :=
    isQFree_qIff (isQFree_bitAt hvMin k) (isQFree_bitAt hvRaw k)
  have hMRSz : qSize minEqRaw ≤ 7 := by
    dsimp only [minEqRaw, qIff]
    simp only [qSize, qSize_bitAt hvMin k, qSize_bitAt hvRaw k]; decide
  let dMR := (g0StarBRule (k := 4)
    ![bitAt vMin k, leW, bitAt vRaw k, bitAt vBd k]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvMin k
      · exact hleQF
      · exact isQFree_bitAt hvRaw k
      · exact isQFree_bitAt hvBd k)
    [.var 1,
     BoolForm.iff (.var 0)
       (.or (.and (.var 1) (.var 2)) (.and (.neg (.var 1)) (.var 3)))]
    (BoolForm.iff (.var 0) (.var 2))
    (.neg zCond :: ΓNM) (bvSuccBit u1 vNext k :: Δ) (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_of_mem _ hleMem
      · exact List.mem_cons_of_mem _ hIteMMem)
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq (qSize_bitAt hvMin k)
      · exact Nat.le_of_eq hleSz
      · exact Nat.le_of_eq (qSize_bitAt hvRaw k)
      · exact Nat.le_of_eq (qSize_bitAt hvBd k))
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩).castR rfl
  let rhsXor := qXor (bitAt u1 k) (andPrefix u1 k)
  have hXorQF : IsQFree rhsXor = true :=
    isQFree_qXor (isQFree_bitAt hu1 k) (isQFree_andPrefix hu1 k)
  have hXorSz : qSize rhsXor ≤ 4 * (W + 2) + 10 := by
    simp only [rhsXor, qSize_qXor, qSize_bitAt hu1 k, qSize_andPrefix hu1 k]
    have hkW : k ≤ W + 2 := Nat.le_of_lt hk
    omega
  let dFinF := g0StarBRuleR (k := 6)
    ![bitAt vNext k, zCond, bitAt vPrev k, bitAt vMin k, bitAt vRaw k, rhsXor]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvNext k
      · exact hzQF
      · exact isQFree_bitAt hvPrev k
      · exact isQFree_bitAt hvMin k
      · exact isQFree_bitAt hvRaw k
      · exact hXorQF)
    [.neg (.var 1),
     BoolForm.iff (.var 0)
       (.or (.and (.var 1) (.var 2)) (.and (.neg (.var 1)) (.var 3))),
     BoolForm.iff (.var 3) (.var 4),
     BoolForm.iff (.var 4) (.var 5)]
    (BoolForm.iff (.var 0) (.var 5))
    (minEqRaw :: .neg zCond :: ΓNM) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hIteNMem)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hRawMem))
    (4 * (W + 2) + 10) (Nat.le_add_left 1 (4 * (W + 2) + 9))
    (fun r => by
      fin_cases r
      · change qSize (bitAt vNext k) ≤ 4 * (W + 2) + 10
        rw [qSize_bitAt hvNext k]; exact Nat.le_add_left 1 _
      · change qSize zCond ≤ 4 * (W + 2) + 10
        rw [hzSz]; exact Nat.le_add_left 1 _
      · change qSize (bitAt vPrev k) ≤ 4 * (W + 2) + 10
        rw [qSize_bitAt hvPrev k]; exact Nat.le_add_left 1 _
      · change qSize (bitAt vMin k) ≤ 4 * (W + 2) + 10
        rw [qSize_bitAt hvMin k]; exact Nat.le_add_left 1 _
      · change qSize (bitAt vRaw k) ≤ 4 * (W + 2) + 10
        rw [qSize_bitAt hvRaw k]; exact Nat.le_add_left 1 _
      · exact hXorSz)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩
  (g0StarBCutPolyGen 7 hMRQF hMRSz dMR (dFinF.castHeadR rfl)).mono
    (polyCost_mono (next_zf_arith W) (.neg zCond :: ΓNM) (bvSuccBit u1 vNext k :: Δ))

/-- `k = 0` core of `zCond` true branch in `g0StarB_succStep_next`. -/
private def g0StarB_succNext_zt_zero {W d Wout : Nat}
    {u0 : BitVecQ d} {u1 : BitVecQ (d + 1)} {vPrev vNext : BitVecQ Wout}
    (hu0 : BitVecAtom u0) (hu1 : BitVecAtom u1)
    (hvPrev : BitVecAtom vPrev) (hvNext : BitVecAtom vNext)
    {ΓZ2 Δ : List QForm}
    (hNP : qIff (bitAt vNext 0) (bitAt vPrev 0) ∈ ΓZ2)
    (hIH0 : bvSuccBit u0 vPrev 0 ∈ ΓZ2)
    (hU0 : qIff (bitAt u0 0) .bot ∈ ΓZ2)
    (hU1 : qIff (bitAt u1 0) .bot ∈ ΓZ2) :
    GStarBounded 0 ΓZ2 (bvSuccBit u1 vNext 0 :: Δ)
      (polyCost (4000 * ((4 + W) * (4 + W))) ΓZ2 (bvSuccBit u1 vNext 0 :: Δ)) :=
  let dR := g0StarBRuleR (k := 4)
    ![bitAt vNext 0, bitAt vPrev 0, bitAt u0 0, bitAt u1 0]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvNext 0
      · exact isQFree_bitAt hvPrev 0
      · exact isQFree_bitAt hu0 0
      · exact isQFree_bitAt hu1 0)
    [BoolForm.iff (.var 0) (.var 1),
     BoolForm.iff (.var 1) (qXorBF (.var 2) .top),
     BoolForm.iff (.var 2) .bot,
     BoolForm.iff (.var 3) .bot]
    (BoolForm.iff (.var 0) (qXorBF (.var 3) .top))
    ΓZ2 Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact hNP
      · exact hIH0
      · exact hU0
      · exact hU1)
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq (qSize_bitAt hvNext 0)
      · exact Nat.le_of_eq (qSize_bitAt hvPrev 0)
      · exact Nat.le_of_eq (qSize_bitAt hu0 0)
      · exact Nat.le_of_eq (qSize_bitAt hu1 0))
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩
  (dR.castHeadR rfl).mono (polyCost_mono
    (Nat.le_trans (by decide : 400 * 1 + 1000 ≤ 4000 * (4 * 4))
      (Nat.mul_le_mul_left 4000
        (Nat.mul_le_mul (Nat.le_add_right 4 W) (Nat.le_add_right 4 W))))
    ΓZ2 (bvSuccBit u1 vNext 0 :: Δ))

/-- `k = m + 1` core of `zCond` true branch in `g0StarB_succStep_next`. -/
private def g0StarB_succNext_zt_succ {W d Wout m : Nat} (hk : m + 1 < W + 2)
    {u0 : BitVecQ d} {u1 : BitVecQ (d + 1)} {vPrev vNext : BitVecQ Wout}
    (hu0 : BitVecAtom u0) (hu1 : BitVecAtom u1)
    (hvPrev : BitVecAtom vPrev) (hvNext : BitVecAtom vNext)
    {ΓZ2 Δ : List QForm}
    (hNP : qIff (bitAt vNext (m + 1)) (bitAt vPrev (m + 1)) ∈ ΓZ2)
    (hIHm : bvSuccBit u0 vPrev (m + 1) ∈ ΓZ2)
    (hU0m : qIff (bitAt u0 (m + 1)) .bot ∈ ΓZ2)
    (hU1m : qIff (bitAt u1 (m + 1)) .bot ∈ ΓZ2)
    (dZ0_0 : GStarBounded 0 ΓZ2
      (qIff (bitAt u0 0) .bot :: .neg (bitAt u0 0) :: bvSuccBit u1 vNext (m + 1) :: Δ)
      (polyCost (2000 * (4 + W)) ΓZ2 (.neg (bitAt u0 0) :: bvSuccBit u1 vNext (m + 1) :: Δ)))
    (dZ1_0 : GStarBounded 0 (.neg (bitAt u0 0) :: ΓZ2)
      (qIff (bitAt u1 0) .bot :: .neg (bitAt u1 0) :: bvSuccBit u1 vNext (m + 1) :: Δ)
      (polyCost (2000 * (4 + W)) (.neg (bitAt u0 0) :: ΓZ2)
        (.neg (bitAt u1 0) :: bvSuccBit u1 vNext (m + 1) :: Δ))) :
    GStarBounded 0 ΓZ2 (bvSuccBit u1 vNext (m + 1) :: Δ)
      (polyCost (4000 * ((4 + W) * (4 + W))) ΓZ2 (bvSuccBit u1 vNext (m + 1) :: Δ)) :=
  have hNB1QF : IsQFree (.neg (bitAt u1 0)) = true := by
    have h := isQFree_bitAt hu1 0
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h ⊢; exact h
  have hNB0QF : IsQFree (.neg (bitAt u0 0)) = true := by
    have h := isQFree_bitAt hu0 0
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h ⊢; exact h
  have hNB1Sz : qSize (.neg (bitAt u1 0)) ≤ 2 := by
    simp only [qSize, qSize_bitAt hu1 0]; decide
  have hNB0Sz : qSize (.neg (bitAt u0 0)) ≤ 2 := by
    simp only [qSize, qSize_bitAt hu0 0]; decide
  let dNeg0_0 := g0StarBRuleR (k := 1) ![bitAt u0 0]
    (fun r => by fin_cases r; exact isQFree_bitAt hu0 0)
    [BoolForm.iff (.var 0) .bot] (.neg (.var 0))
    (qIff (bitAt u0 0) .bot :: ΓZ2) (bvSuccBit u1 vNext (m + 1) :: Δ) (by decide)
    (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hu0 0))
    (by decide) (by decide)
    ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
  have hIff0QF : IsQFree (qIff (bitAt u0 0) .bot) = true :=
    isQFree_qIff (isQFree_bitAt hu0 0) rfl
  have hIff0Sz : qSize (qIff (bitAt u0 0) .bot) ≤ 7 := by
    dsimp only [qIff]; simp only [qSize, qSize_bitAt hu0 0]; decide
  let dN0 := (g0StarBCutPolyGen 7 hIff0QF hIff0Sz dZ0_0 (dNeg0_0.castHeadR rfl)).dropRPoly hNB0Sz
  let dNeg1_0 := g0StarBRuleR (k := 1) ![bitAt u1 0]
    (fun r => by fin_cases r; exact isQFree_bitAt hu1 0)
    [BoolForm.iff (.var 0) .bot] (.neg (.var 0))
    (qIff (bitAt u1 0) .bot :: .neg (bitAt u0 0) :: ΓZ2)
    (bvSuccBit u1 vNext (m + 1) :: Δ) (by decide)
    (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hu1 0))
    (by decide) (by decide)
    ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
  have hIff1QF : IsQFree (qIff (bitAt u1 0) .bot) = true :=
    isQFree_qIff (isQFree_bitAt hu1 0) rfl
  have hIff1Sz : qSize (qIff (bitAt u1 0) .bot) ≤ 7 := by
    dsimp only [qIff]; simp only [qSize, qSize_bitAt hu1 0]; decide
  let dN1 := (g0StarBCutPolyGen 7 hIff1QF hIff1Sz dZ1_0 (dNeg1_0.castHeadR rfl)).dropRPoly hNB1Sz
  let ΓN01 := QForm.neg (bitAt u1 0) :: QForm.neg (bitAt u0 0) :: ΓZ2
  let dNP0 := g0StarB_andPrefix_false_of_neg_lsb hu0
    (List.mem_cons_of_mem _ List.mem_cons_self : .neg (bitAt u0 0) ∈ ΓN01) m
    (Δ := bvSuccBit u1 vNext (m + 1) :: Δ)
  let dNP1 := g0StarB_andPrefix_false_of_neg_lsb hu1
    (List.mem_cons_of_mem _ List.mem_cons_self :
      .neg (bitAt u1 0) ∈ QForm.neg (andPrefix u0 (m + 1)) :: ΓN01) m
    (Δ := bvSuccBit u1 vNext (m + 1) :: Δ)
  let nextBot := qIff (bitAt vNext (m + 1)) .bot
  have hNBtQF : IsQFree nextBot = true := isQFree_qIff (isQFree_bitAt hvNext (m + 1)) rfl
  have hNBtSz : qSize nextBot ≤ 7 := by
    dsimp only [nextBot, qIff]; simp only [qSize, qSize_bitAt hvNext (m + 1)]; decide
  let dNextBot := (g0StarBRule (k := 4)
    ![bitAt vNext (m + 1), bitAt vPrev (m + 1), bitAt u0 (m + 1), andPrefix u0 (m + 1)]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvNext (m + 1)
      · exact isQFree_bitAt hvPrev (m + 1)
      · exact isQFree_bitAt hu0 (m + 1)
      · exact isQFree_andPrefix hu0 (m + 1))
    [BoolForm.iff (.var 0) (.var 1),
     BoolForm.iff (.var 1) (qXorBF (.var 2) (.var 3)),
     BoolForm.iff (.var 2) .bot, .neg (.var 3)]
    (BoolForm.iff (.var 0) .bot)
    (.neg (andPrefix u1 (m + 1)) :: .neg (andPrefix u0 (m + 1)) :: ΓN01)
    (bvSuccBit u1 vNext (m + 1) :: Δ) (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hNP)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hIHm)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hU0m)))
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    (2 * m + 3) (Nat.le_add_left 1 (2 * m + 2))
    (fun r => by
      fin_cases r
      · change qSize (bitAt vNext (m + 1)) ≤ 2 * m + 3
        rw [qSize_bitAt hvNext (m + 1)]; exact Nat.le_add_left 1 _
      · change qSize (bitAt vPrev (m + 1)) ≤ 2 * m + 3
        rw [qSize_bitAt hvPrev (m + 1)]; exact Nat.le_add_left 1 _
      · change qSize (bitAt u0 (m + 1)) ≤ 2 * m + 3
        rw [qSize_bitAt hu0 (m + 1)]; exact Nat.le_add_left 1 _
      · change qSize (andPrefix u0 (m + 1)) ≤ 2 * m + 3
        rw [qSize_andPrefix hu0 (m + 1)]; exact Nat.le_refl _)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩).castR rfl
  let dLeaf := g0StarBRuleR (k := 3)
    ![bitAt vNext (m + 1), bitAt u1 (m + 1), andPrefix u1 (m + 1)]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvNext (m + 1)
      · exact isQFree_bitAt hu1 (m + 1)
      · exact isQFree_andPrefix hu1 (m + 1))
    [BoolForm.iff (.var 0) .bot, BoolForm.iff (.var 1) .bot, .neg (.var 2)]
    (BoolForm.iff (.var 0) (qXorBF (.var 1) (.var 2)))
    (nextBot :: .neg (andPrefix u1 (m + 1)) :: .neg (andPrefix u0 (m + 1)) :: ΓN01)
    Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hU1m))))
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    (2 * m + 3) (Nat.le_add_left 1 (2 * m + 2))
    (fun r => by
      fin_cases r
      · change qSize (bitAt vNext (m + 1)) ≤ 2 * m + 3
        rw [qSize_bitAt hvNext (m + 1)]; exact Nat.le_add_left 1 _
      · change qSize (bitAt u1 (m + 1)) ≤ 2 * m + 3
        rw [qSize_bitAt hu1 (m + 1)]; exact Nat.le_add_left 1 _
      · change qSize (andPrefix u1 (m + 1)) ≤ 2 * m + 3
        rw [qSize_andPrefix hu1 (m + 1)]; exact Nat.le_refl _)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
  have hNP1QF : IsQFree (.neg (andPrefix u1 (m + 1))) = true := by
    have h := isQFree_andPrefix hu1 (m + 1)
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h ⊢; exact h
  have hNP0QF : IsQFree (.neg (andPrefix u0 (m + 1))) = true := by
    have h := isQFree_andPrefix hu0 (m + 1)
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h ⊢; exact h
  have hNP1Sz : qSize (.neg (andPrefix u1 (m + 1))) ≤ 2 * m + 4 := by
    simp only [qSize, qSize_andPrefix hu1 (m + 1)]; exact Nat.le_refl _
  have hNP0Sz : qSize (.neg (andPrefix u0 (m + 1))) ≤ 2 * m + 4 := by
    simp only [qSize, qSize_andPrefix hu0 (m + 1)]; exact Nat.le_refl _
  let c0 := g0StarBCutPolyGen 7 hNBtQF hNBtSz dNextBot (dLeaf.castHeadR rfl)
  let c1 := g0StarBCutPolyGen (2 * m + 4) hNP1QF hNP1Sz dNP1 c0
  let c2 := g0StarBCutPolyGen (2 * m + 4) hNP0QF hNP0Sz dNP0 c1
  let c3 := g0StarBCutPolyGen 2 hNB1QF hNB1Sz dN1 c2
  (g0StarBCutPolyGen 2 hNB0QF hNB0Sz dN0 c3).mono
    (polyCost_mono (next_zt_succ_arith W m hk) ΓZ2 (bvSuccBit u1 vNext (m + 1) :: Δ))

/-- Dispatch core (`k = 0` vs `k = m + 1`) for `g0StarB_succNext_zt`. -/
private def g0StarB_succNext_zt_core {W d Wout : Nat}
    {u0 : BitVecQ d} {u1 : BitVecQ (d + 1)} {vPrev vNext : BitVecQ Wout}
    (hu0 : BitVecAtom u0) (hu1 : BitVecAtom u1)
    (hvPrev : BitVecAtom vPrev) (hvNext : BitVecAtom vNext)
    {ΓZ2 Δ : List QForm} :
    ∀ (k : Nat) (_hk : k < W + 2),
      qIff (bitAt vNext k) (bitAt vPrev k) ∈ ΓZ2 →
      bvSuccBit u0 vPrev k ∈ ΓZ2 →
      qIff (bitAt u0 k) .bot ∈ ΓZ2 →
      qIff (bitAt u1 k) .bot ∈ ΓZ2 →
      (∀ {Γ' Δ' : List QForm}, (∀ a ∈ ΓZ2, a ∈ Γ') →
        GStarBounded 0 Γ' (qIff (bitAt u0 0) .bot :: Δ') (polyCost (2000 * (4 + W)) Γ' Δ')) →
      (∀ {Γ' Δ' : List QForm}, (∀ a ∈ ΓZ2, a ∈ Γ') →
        GStarBounded 0 Γ' (qIff (bitAt u1 0) .bot :: Δ') (polyCost (2000 * (4 + W)) Γ' Δ')) →
      GStarBounded 0 ΓZ2 (bvSuccBit u1 vNext k :: Δ)
        (polyCost (4000 * ((4 + W) * (4 + W))) ΓZ2 (bvSuccBit u1 vNext k :: Δ))
  | 0, _, hNP, hIH0, hU0, hU1, _, _ =>
      g0StarB_succNext_zt_zero hu0 hu1 hvPrev hvNext hNP hIH0 hU0 hU1
  | m + 1, hm, hNP, hIHm, hU0m, hU1m, hZ0_0, hZ1_0 =>
      g0StarB_succNext_zt_succ (m := m) hm hu0 hu1 hvPrev hvNext hNP hIHm hU0m hU1m
        (hZ0_0 (fun _ h => h))
        (hZ1_0 (fun _ h => List.mem_cons_of_mem _ h))

/-- Full `zCond` true branch for bit `k < W + 2` in `g0StarB_succStep_next`. -/
private def g0StarB_succNext_zt {W d Wout k : Nat} (hk : k < W + 2)
    {u0 : BitVecQ d} {u1 : BitVecQ (d + 1)} {vPrev vMin vNext : BitVecQ Wout}
    (hu0 : BitVecAtom u0) (hu1 : BitVecAtom u1)
    (hvPrev : BitVecAtom vPrev) (hvMin : BitVecAtom vMin) (hvNext : BitVecAtom vNext)
    (zCond : QForm) (hzQF : IsQFree zCond = true) (hzSz : qSize zCond = 1)
    {ΓNM Δ : List QForm}
    (hIteNMem : qIff (bitAt vNext k) (qIte zCond (bitAt vPrev k) (bitAt vMin k)) ∈ ΓNM)
    (hIHk : bvSuccBit u0 vPrev k ∈ ΓNM)
    (hZ0 : ∀ j < W + 2, ∀ {Γ' Δ' : List QForm}, zCond ∈ Γ' → (∀ a ∈ ΓNM, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt u0 j) .bot :: Δ') (polyCost (2000 * (4 + W)) Γ' Δ'))
    (hZ1 : ∀ j < W + 2, ∀ {Γ' Δ' : List QForm}, zCond ∈ Γ' → (∀ a ∈ ΓNM, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt u1 j) .bot :: Δ') (polyCost (2000 * (4 + W)) Γ' Δ')) :
    GStarBounded 0 (zCond :: ΓNM) (bvSuccBit u1 vNext k :: Δ)
      (polyCost (5500 * ((4 + W) * (4 + W))) (zCond :: ΓNM) (bvSuccBit u1 vNext k :: Δ)) :=
  let npF := qIff (bitAt vNext k) (bitAt vPrev k)
  let u0kF := qIff (bitAt u0 k) .bot
  let u1kF := qIff (bitAt u1 k) .bot
  have hNPQF : IsQFree npF = true := isQFree_qIff (isQFree_bitAt hvNext k) (isQFree_bitAt hvPrev k)
  have hNPSz : qSize npF ≤ 7 := by
    dsimp only [npF, qIff]; simp only [qSize, qSize_bitAt hvNext k, qSize_bitAt hvPrev k]; decide
  have hU0QF : IsQFree u0kF = true := isQFree_qIff (isQFree_bitAt hu0 k) rfl
  have hU0Sz : qSize u0kF ≤ 7 := by
    dsimp only [u0kF, qIff]; simp only [qSize, qSize_bitAt hu0 k]; decide
  have hU1QF : IsQFree u1kF = true := isQFree_qIff (isQFree_bitAt hu1 k) rfl
  have hU1Sz : qSize u1kF ≤ 7 := by
    dsimp only [u1kF, qIff]; simp only [qSize, qSize_bitAt hu1 k]; decide
  let dNP := (g0StarBRule (k := 4)
    ![bitAt vNext k, zCond, bitAt vPrev k, bitAt vMin k]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvNext k
      · exact hzQF
      · exact isQFree_bitAt hvPrev k
      · exact isQFree_bitAt hvMin k)
    [.var 1,
     BoolForm.iff (.var 0)
       (.or (.and (.var 1) (.var 2)) (.and (.neg (.var 1)) (.var 3)))]
    (BoolForm.iff (.var 0) (.var 2))
    (zCond :: ΓNM) (bvSuccBit u1 vNext k :: Δ) (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hIteNMem)
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq (qSize_bitAt hvNext k)
      · exact Nat.le_of_eq hzSz
      · exact Nat.le_of_eq (qSize_bitAt hvPrev k)
      · exact Nat.le_of_eq (qSize_bitAt hvMin k))
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩).castR rfl
  let ΓZ0 := npF :: zCond :: ΓNM
  let ΓZ1 := u0kF :: ΓZ0
  let ΓZ2 := u1kF :: ΓZ1
  let dU0k := hZ0 k hk (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    (Δ' := bvSuccBit u1 vNext k :: Δ)
  let dU1k := hZ1 k hk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    (Δ' := bvSuccBit u1 vNext k :: Δ)
  let dCore := g0StarB_succNext_zt_core (W := W) hu0 hu1 hvPrev hvNext (ΓZ2 := ΓZ2) (Δ := Δ)
    k hk
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hIHk))))
    (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self
    (fun hSub => hZ0 0 (Nat.zero_lt_succ _)
      (hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
      (fun _ h => hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))))
    (fun hSub => hZ1 0 (Nat.zero_lt_succ _)
      (hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
      (fun _ h => hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))))
  (g0StarBCutPolyGen 7 hNPQF hNPSz dNP
    (g0StarBCutPolyGen 7 hU0QF hU0Sz dU0k
      (g0StarBCutPolyGen 7 hU1QF hU1Sz dU1k dCore))).mono
    (polyCost_mono (next_zt_top_arith W) (zCond :: ΓNM) (bvSuccBit u1 vNext k :: Δ))

/-- High-bit budget bound `800 * k + 1500 ≤ 12000 * ((4 + W) * (4 + W))` for `k < W + 2`. -/
private theorem succ_high_bit_arith (W k : Nat) (hk : k < W + 2) :
    800 * k + 1500 ≤ 12000 * ((4 + W) * (4 + W)) := by
  let M := 4 + W
  have h1M : 1 ≤ M := by dsimp only [M]; omega
  have h1 : 800 * k + 1500 ≤ 1200 * M := by dsimp only [M]; omega
  exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right M (by decide : 1200 ≤ 12000))
    (Nat.mul_le_mul_left 12000 (Nat.le_mul_of_pos_left M h1M)))

/-- Circuit-free `G_0^*` accumulator deriving `accumList (bvSuccBit u1 vNext) (W + 2)` from
`vPrev, vRaw, vBd, vMin, vNext` using `leW` (`vRaw ≤ vBd`) and `zCond` (`cur = 0`). -/
private def g0StarB_succStep_next {W d Wout Wraw Wbd : Nat}
    (hd : d + 1 ≤ W) (hWout : Wout ≤ W + 1)
    {u0 : BitVecQ d} {u1 : BitVecQ (d + 1)}
    {vPrev vMin vNext : BitVecQ Wout} {vRaw : BitVecQ Wraw} {vBd : BitVecQ Wbd}
    (hu0 : BitVecAtom u0) (hu1 : BitVecAtom u1)
    (hvPrev : BitVecAtom vPrev) (hvMin : BitVecAtom vMin) (hvNext : BitVecAtom vNext)
    (hvRaw : BitVecAtom vRaw) (hvBd : BitVecAtom vBd)
    (zCond leW : QForm) (hzQF : IsQFree zCond = true) (hzSz : qSize zCond = 1)
    (hleQF : IsQFree leW = true) (hleSz : qSize leW = 1)
    {Γ Δ : List QForm} (BCont : Nat)
    (hleMem : leW ∈ Γ)
    (hRaw : ∀ k < W + 2, bvSuccBit u1 vRaw k ∈ Γ)
    (hIH : ∀ k < W + 2, bvSuccBit u0 vPrev k ∈ Γ)
    (hIteM : ∀ k < W + 1, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt vMin k) (qIte leW (bitAt vRaw k) (bitAt vBd k)) :: Δ')
        (polyCost 8500 Γ' Δ'))
    (hIteN : ∀ k < W + 1, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt vNext k) (qIte zCond (bitAt vPrev k) (bitAt vMin k)) :: Δ')
        (polyCost 8500 Γ' Δ'))
    (hZ0 : ∀ j < W + 2, ∀ {Γ' Δ' : List QForm}, zCond ∈ Γ' → (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt u0 j) .bot :: Δ') (polyCost (2000 * (4 + W)) Γ' Δ'))
    (hZ1 : ∀ j < W + 2, ∀ {Γ' Δ' : List QForm}, zCond ∈ Γ' → (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt u1 j) .bot :: Δ') (polyCost (2000 * (4 + W)) Γ' Δ'))
    (dCont : GStarBounded 0 (accumList (bvSuccBit u1 vNext) (W + 2) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (16000 * ((4 + W) * (4 + W) * (4 + W))) Γ Δ) :=
  (g0StarBAccumCuts (bvSuccBit u1 vNext) (isQFree_bvSuccBit hu1 hvNext)
    (12000 * ((4 + W) * (4 + W))) (8 * (W + 2) + 25) BCont (W + 2)
    (fun k hk => Nat.le_trans (qSize_bvSuccBit_le hu1 hvNext k)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_of_lt hk)) 25))
    (fun k hk =>
      let Γk := accumList (bvSuccBit u1 vNext) k ++ Γ
      have subΓk : ∀ a ∈ Γ, a ∈ Γk := fun _ h => List.mem_append_right _ h
      if hk1 : k < W + 1 then
        let iteM := qIff (bitAt vMin k) (qIte leW (bitAt vRaw k) (bitAt vBd k))
        let iteN := qIff (bitAt vNext k) (qIte zCond (bitAt vPrev k) (bitAt vMin k))
        have hIMQF : IsQFree iteM = true :=
          isQFree_qIff (isQFree_bitAt hvMin k)
            (isQFree_qIte hleQF (isQFree_bitAt hvRaw k) (isQFree_bitAt hvBd k))
        have hIMSz : qSize iteM ≤ 25 :=
          qSize_qIff_qIte (qSize_bitAt hvMin k) hleSz (qSize_bitAt hvRaw k) (qSize_bitAt hvBd k)
        have hINQF : IsQFree iteN = true :=
          isQFree_qIff (isQFree_bitAt hvNext k)
            (isQFree_qIte hzQF (isQFree_bitAt hvPrev k) (isQFree_bitAt hvMin k))
        have hINSz : qSize iteN ≤ 25 :=
          qSize_qIff_qIte (qSize_bitAt hvNext k) hzSz (qSize_bitAt hvPrev k) (qSize_bitAt hvMin k)
        let ΓNM := iteN :: iteM :: Γk
        have subNM : ∀ a ∈ Γ, a ∈ ΓNM := fun _ h =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (subΓk _ h))
        let dZT := g0StarB_succNext_zt hk hu0 hu1 hvPrev hvMin hvNext zCond hzQF hzSz
          List.mem_cons_self (subNM _ (hIH k hk))
          (fun j hj {_ _} hz hSub => hZ0 j hj hz (fun _ h => hSub _ (subNM _ h)))
          (fun j hj {_ _} hz hSub => hZ1 j hj hz (fun _ h => hSub _ (subNM _ h)))
        let dZF := g0StarB_succNext_zf hk hu1 hvPrev hvMin hvNext hvRaw hvBd
          zCond leW hzQF hzSz hleQF hleSz
          (subNM _ hleMem) (List.mem_cons_of_mem _ List.mem_cons_self)
          List.mem_cons_self (subNM _ (hRaw k hk))
        let dSp := g0StarB_caseSplit zCond 1 hzQF (Nat.le_of_eq hzSz) dZT dZF
        let dCN := g0StarBCutPolyGen 25 hINQF hINSz
          (hIteN k hk1 (fun _ h => List.mem_cons_of_mem _ (subΓk _ h))) dSp
        ((g0StarBCutPolyGen 25 hIMQF hIMSz (hIteM k hk1 subΓk) dCN).dropRPoly
          (Nat.le_trans (qSize_bvSuccBit_le hu1 hvNext k)
            (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_of_lt hk)) 25))).mono
          (polyCost_mono (next_step_arith W) Γk Δ)
      else
        (g0StarB_bvSuccBit_high hu1 hvNext k
          (Nat.lt_of_le_of_lt hd (Nat.lt_of_lt_of_le (Nat.lt_succ_self W) (Nat.le_of_not_lt hk1)))
          (Nat.le_trans hWout (Nat.le_of_not_lt hk1))).mono
          (polyCost_mono (succ_high_bit_arith W k hk) Γk Δ))
    dCont).mono (Nat.add_le_add_left
      (polyCost_mono (succ_accum_quad_le W 12000 (Nat.le_refl 12000)) Γ Δ) BCont)

/-- `G_0^*` tautology `qIff .bot .bot` in `polyCost 1400`. -/
private def g0StarB_iff_bot_bot1400 {Γ Δ : List QForm} :
    GStarBounded 0 Γ (qIff .bot .bot :: Δ) (polyCost 1400 Γ Δ) :=
  (g0StarBRule (k := 0) Fin.elim0 (fun r => Fin.elim0 r)
    [] (BoolForm.iff .bot .bot) Γ Δ (by decide) (fun _ h => nomatch h)
    1 (Nat.le_refl 1) (fun r => Fin.elim0 r) (by decide) (by decide)
    ⟨(fun _ h => nomatch h), by decide⟩).castR rfl

/-- `G_0^*` tautology `qIff A A` for any unit-size quantifier-free atom `A` in `polyCost 1400`. -/
private def g0StarB_iff_refl1400 {Γ Δ : List QForm} (A : QForm)
    (hQF : IsQFree A = true) (hSz : qSize A = 1) :
    GStarBounded 0 Γ (qIff A A :: Δ) (polyCost 1400 Γ Δ) :=
  (g0StarBRule (k := 1) ![A] (fun r => by fin_cases r; exact hQF)
    [] (BoolForm.iff (.var 0) (.var 0)) Γ Δ (by decide) (fun _ h => nomatch h)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq hSz)
    (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castR rfl

/-- Lift a context membership `Q ∈ Γ` (`qSize Q ≤ 7`) into `GStarBounded 0 Γ (Q :: Δ) (polyCost 1400 Γ Δ)`. -/
private def g0StarB_ax_poly1400 {Γ Δ : List QForm} (Q : QForm) (hMem : Q ∈ Γ) (hSz : qSize Q ≤ 7) :
    GStarBounded 0 Γ (Q :: Δ) (polyCost 1400 Γ Δ) :=
  (GStarBounded.ax Q hMem List.mem_cons_self).mono (by
    have hs := seqSize_le_polyCost Γ (Q :: Δ)
    have hE := polyCost_ext (P₁ := 1) (P₂ := 1400) (K := 1) (Q := 7) Γ Δ [] [Q]
      (by simp) (by simp only [qListSize]; omega) (by decide) (by decide)
    simp only [List.nil_append, List.cons_append] at hE
    exact Nat.le_trans hs (Nat.le_trans hE
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))))

/-- Pure `Nat` budget bound for bit `j + 1` in `g0StarB_succBase_accum`. -/
private theorem succ_base_succ_arith (W j : Nat) (hj : j < W + 1) :
    1400 + (1400 + ((j + 1) * (1200 * (j + 1) + 1800) +
      (400 * (2 * j + 3) + 1000) + (2 * j + 4) + 5) + 2 + 5) + 7 + 5 +
      (8 * (W + 2) + 25) + 2 ≤ 12000 * ((4 + W) * (4 + W)) := by
  let M := 4 + W
  have h1M : 1 ≤ M := by dsimp only [M]; omega
  have hj1 : j + 1 ≤ M := by dsimp only [M]; omega
  have h1 : 1200 * (j + 1) + 1800 ≤ 2000 * M := by dsimp only [M]; omega
  have hQuad : (j + 1) * (1200 * (j + 1) + 1800) ≤ 2000 * (M * M) := by
    have z := Nat.mul_le_mul hj1 h1
    have eq1 : M * (2000 * M) = 2000 * (M * M) := by
      rw [← Nat.mul_assoc M 2000 M, Nat.mul_comm M 2000, Nat.mul_assoc]
    rw [eq1] at z; exact z
  have hLin : 1400 + 1400 + (400 * (2 * j + 3) + 1000) + (2 * j + 4) + 5 + 2 + 5 + 7 + 5 +
      (8 * (W + 2) + 25) + 2 ≤ 10000 * (M * M) := by
    clear hQuad h1 hj1
    have b1 : 1400 + 1400 + (400 * (2 * j + 3) + 1000) + (2 * j + 4) + 5 + 2 + 5 + 7 + 5 +
        (8 * (W + 2) + 25) + 2 ≤ 2000 * M := by dsimp only [M]; omega
    exact Nat.le_trans b1 (Nat.le_trans (Nat.mul_le_mul_right M (by decide : 2000 ≤ 10000))
      (Nat.mul_le_mul_left 10000 (Nat.le_mul_of_pos_left M h1M)))
  have hGen : ∀ T L Q : Nat, T ≤ 2000 * Q → L ≤ 10000 * Q →
      1400 + (1400 + (T + (400 * (2 * j + 3) + 1000) + (2 * j + 4) + 5) + 2 + 5) + 7 + 5 +
        (8 * (W + 2) + 25) + 2 = T + L →
      1400 + (1400 + (T + (400 * (2 * j + 3) + 1000) + (2 * j + 4) + 5) + 2 + 5) + 7 + 5 +
        (8 * (W + 2) + 25) + 2 ≤ 12000 * Q := by
    intro T L Q hT hL hEq; rw [hEq]
    simpa only [← Nat.add_mul] using Nat.add_le_add hT hL
  exact hGen _ _ (M * M) hQuad hLin (by clear hQuad hLin h1 hj1 h1M; omega)

/-- Bit `j + 1` helper for `g0StarB_succBase_accum` (deriving `bvSuccBit u0 vBase (j + 1)`). -/
private def g0StarB_succBase_bit {W Wout j : Nat} (hj : j < W + 1)
    {u0 : BitVecQ 0} {vBase : BitVecQ Wout} (hu0 : BitVecAtom u0) (hvBase : BitVecAtom vBase)
    {Γk Δ : List QForm}
    (dVBot : GStarBounded 0 Γk (qIff (bitAt vBase (j + 1)) .bot :: bvSuccBit u0 vBase (j + 1) :: Δ)
      (polyCost 1400 Γk (bvSuccBit u0 vBase (j + 1) :: Δ))) :
    GStarBounded 0 Γk (bvSuccBit u0 vBase (j + 1) :: Δ)
      (polyCost (12000 * ((4 + W) * (4 + W))) Γk Δ) :=
  let vBot := qIff (bitAt vBase (j + 1)) .bot
  have hVBQF : IsQFree vBot = true := isQFree_qIff (isQFree_bitAt hvBase (j + 1)) rfl
  have hVBSz : qSize vBot ≤ 7 := by
    dsimp only [vBot, qIff]; simp only [qSize, qSize_bitAt hvBase (j + 1)]; decide
  let dNegBot := (g0StarBRule (k := 0) Fin.elim0 (fun r => Fin.elim0 r)
    [] (.neg .bot) (vBot :: Γk) (bvSuccBit u0 vBase (j + 1) :: Δ) (by decide)
    (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun r => Fin.elim0 r) (by decide) (by decide)
    ⟨(fun _ h => nomatch h), by decide⟩).castR rfl
  have hNegMem : .neg (bitAt u0 0) ∈ QForm.neg .bot :: vBot :: Γk := List.mem_cons_self
  let dNegP := g0StarB_andPrefix_false_of_neg_lsb hu0 hNegMem j
    (Δ := bvSuccBit u0 vBase (j + 1) :: Δ)
  let negP := QForm.neg (andPrefix u0 (j + 1))
  have hNPQF : IsQFree negP = true := by
    have h := isQFree_andPrefix hu0 (j + 1)
    simp only [negP, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h ⊢; exact h
  have hNPSz : qSize negP ≤ 2 * j + 4 := by
    simp only [negP, qSize, qSize_andPrefix hu0 (j + 1)]; exact Nat.le_refl _
  let dLeaf := g0StarBRuleR (k := 2) ![bitAt vBase (j + 1), andPrefix u0 (j + 1)]
    (fun r => by
      fin_cases r
      · exact isQFree_bitAt hvBase (j + 1)
      · exact isQFree_andPrefix hu0 (j + 1))
    [BoolForm.iff (.var 0) .bot, .neg (.var 1)]
    (BoolForm.iff (.var 0) (qXorBF .bot (.var 1)))
    (negP :: .neg .bot :: vBot :: Γk) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self)
    (2 * j + 3) (Nat.le_add_left 1 (2 * j + 2))
    (fun r => by
      fin_cases r
      · change qSize (bitAt vBase (j + 1)) ≤ 2 * j + 3
        rw [qSize_bitAt hvBase (j + 1)]; exact Nat.le_add_left 1 _
      · change qSize (andPrefix u0 (j + 1)) ≤ 2 * j + 3
        rw [qSize_andPrefix hu0 (j + 1)]; exact Nat.le_refl _)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩
  let c1 := g0StarBCutPolyGen (2 * j + 4) hNPQF hNPSz dNegP (dLeaf.castHeadR rfl)
  let c2 := g0StarBCutPolyGen 2 rfl (by decide : qSize (.neg .bot) ≤ 2) dNegBot c1
  ((g0StarBCutPolyGen 7 hVBQF hVBSz dVBot c2).dropRPoly
    (Nat.le_trans (qSize_bvSuccBit_le hu0 hvBase (j + 1))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_of_lt (Nat.succ_lt_succ hj))) 25))).mono
    (polyCost_mono (succ_base_succ_arith W j hj) Γk Δ)

/-- Base case (`d = 0`) accumulator for `succLoopVec`: `bvSuccBit u0 basePad k` for `k < W + 2`. -/
private def g0StarB_succBase_accum {W Wout : Nat}
    {u0 : BitVecQ 0} {vBase : BitVecQ Wout} (hu0 : BitVecAtom u0) (hvBase : BitVecAtom vBase)
    {Γ Δ : List QForm} (BCont : Nat)
    (hV0 : qIff (bitAt vBase 0) .top ∈ Γ)
    (hVHi : ∀ j < W + 1, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt vBase (j + 1)) .bot :: Δ') (polyCost 1400 Γ' Δ'))
    (dCont : GStarBounded 0 (accumList (bvSuccBit u0 vBase) (W + 2) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (16000 * ((4 + W) * (4 + W) * (4 + W))) Γ Δ) :=
  (g0StarBAccumCuts (bvSuccBit u0 vBase) (isQFree_bvSuccBit hu0 hvBase)
    (12000 * ((4 + W) * (4 + W))) (8 * (W + 2) + 25) BCont (W + 2)
    (fun k hk => Nat.le_trans (qSize_bvSuccBit_le hu0 hvBase k)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_of_lt hk)) 25))
    (fun k hk =>
      match k, hk with
      | 0, _ =>
          let Γ0 := accumList (bvSuccBit u0 vBase) 0 ++ Γ
          ((g0StarBRule (k := 1) ![bitAt vBase 0]
            (fun r => by fin_cases r; exact isQFree_bitAt hvBase 0)
            [BoolForm.iff (.var 0) .top] (BoolForm.iff (.var 0) (qXorBF .bot .top))
            Γ0 Δ (by decide)
            (fun g hg => by
              rcases List.mem_singleton.mp hg with rfl
              exact List.mem_append_right _ hV0)
            1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hvBase 0))
            (by decide) (by decide)
            ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR
            rfl).mono (polyCost_mono
              (Nat.le_trans (by decide : 400 * 1 + 1000 ≤ 12000 * (4 * 4))
                (Nat.mul_le_mul_left 12000
                  (Nat.mul_le_mul (Nat.le_add_right 4 W) (Nat.le_add_right 4 W)))) Γ0 Δ)
      | j + 1, hkj =>
          let Γk := accumList (bvSuccBit u0 vBase) (j + 1) ++ Γ
          g0StarB_succBase_bit (Nat.lt_of_succ_lt_succ hkj) hu0 hvBase
            (hVHi j (Nat.lt_of_succ_lt_succ hkj) (fun _ h => List.mem_append_right _ h)))
    dCont).mono (Nat.add_le_add_left
      (polyCost_mono (succ_accum_quad_le W 12000 (Nat.le_refl 12000)) Γ Δ) BCont)

/-- Pure `Nat` budget bound collapsing one `succLoopVec` induction step into `40000 * (4 + W)^3`. -/
private theorem succ_step_comb_arith (W : Nat) :
    16000 * ((4 + W) * (4 + W) * (4 + W)) +
      (((W + 2) * (1400 + 7 + 2) + 1400 + 1) +
        (((W + 2 + 1) * (9000 + 850 * (W + 2) + 3200) + 9000 + 1700 * (W + 2) + 5000) +
          (16000 * ((4 + W) * (4 + W) * (4 + W)) + 32 + (W + 2) +
            (W + 2) * (8 * (W + 2) + 25)) + 1 + 6) +
        (W + 2) + (W + 2) * 7) +
      (W + 2) + (W + 2) * (8 * (W + 2) + 25) ≤
      40000 * ((4 + W) * (4 + W) * (4 + W)) := by
  let M := 4 + W
  have hM4 : 4 ≤ M := by dsimp only [M]; omega
  have h1M : 1 ≤ M := by omega
  have hW2M : W + 2 ≤ M := by dsimp only [M]; omega
  have hW3M : W + 2 + 1 ≤ M := by dsimp only [M]; omega
  have hM2 : M ≤ M * M := Nat.le_mul_of_pos_left M h1M
  have hM3 : 4 * (M * M) ≤ M * M * M := by
    rw [Nat.mul_comm 4 (M * M)]; exact Nat.mul_le_mul_left (M * M) hM4
  have hQuad1 : (W + 2 + 1) * (9000 + 850 * (W + 2) + 3200) ≤ 4000 * (M * M) := by
    have a1 : 9000 + 850 * (W + 2) + 3200 ≤ 4000 * M := by dsimp only [M]; omega
    have a2 := Nat.mul_le_mul hW3M a1
    have eq1 : M * (4000 * M) = 4000 * (M * M) := by
      rw [← Nat.mul_assoc M 4000 M, Nat.mul_comm M 4000, Nat.mul_assoc]
    rw [eq1] at a2; exact a2
  have hQuad2 : (W + 2) * (8 * (W + 2) + 25) ≤ 100 * (M * M) := by
    have a1 : 8 * (W + 2) + 25 ≤ 100 * M := by dsimp only [M]; omega
    have a2 := Nat.mul_le_mul hW2M a1
    have eq1 : M * (100 * M) = 100 * (M * M) := by
      rw [← Nat.mul_assoc M 100 M, Nat.mul_comm M 100, Nat.mul_assoc]
    rw [eq1] at a2; exact a2
  have hLin : ((W + 2) * (1400 + 7 + 2) + 1400 + 1) + 9000 + 1700 * (W + 2) + 5000 +
      32 + (W + 2) + 1 + 6 + (W + 2) + (W + 2) * 7 + (W + 2) ≤ 8000 * (M * M) := by
    clear hQuad1 hQuad2 hM3 hW3M hW2M hM4
    have b1 : ((W + 2) * (1400 + 7 + 2) + 1400 + 1) + 9000 + 1700 * (W + 2) + 5000 +
        32 + (W + 2) + 1 + 6 + (W + 2) + (W + 2) * 7 + (W + 2) ≤ 8000 * M := by
      dsimp only [M]; omega
    exact Nat.le_trans b1 (Nat.mul_le_mul_left 8000 hM2)
  have hRest : ((W + 2) * (1400 + 7 + 2) + 1400 + 1) +
      (W + 2 + 1) * (9000 + 850 * (W + 2) + 3200) + 9000 + 1700 * (W + 2) + 5000 +
      32 + (W + 2) + (W + 2) * (8 * (W + 2) + 25) + 1 + 6 +
      (W + 2) + (W + 2) * 7 + (W + 2) + (W + 2) * (8 * (W + 2) + 25) ≤
      8000 * (M * M * M) := by
    have hSum : (W + 2 + 1) * (9000 + 850 * (W + 2) + 3200) +
        (W + 2) * (8 * (W + 2) + 25) + (W + 2) * (8 * (W + 2) + 25) +
        (((W + 2) * (1400 + 7 + 2) + 1400 + 1) + 9000 + 1700 * (W + 2) + 5000 +
          32 + (W + 2) + 1 + 6 + (W + 2) + (W + 2) * 7 + (W + 2)) ≤ 12200 * (M * M) := by
      simpa only [← Nat.add_mul] using
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hQuad1 hQuad2) hQuad2) hLin
    have hLift : 12200 * (M * M) ≤ 8000 * (4 * (M * M)) := by
      rw [← Nat.mul_assoc 8000 4 (M * M)]
      exact Nat.mul_le_mul_right (M * M) (by decide)
    have hSwap : ((W + 2) * (1400 + 7 + 2) + 1400 + 1) +
        (W + 2 + 1) * (9000 + 850 * (W + 2) + 3200) + 9000 + 1700 * (W + 2) + 5000 +
        32 + (W + 2) + (W + 2) * (8 * (W + 2) + 25) + 1 + 6 +
        (W + 2) + (W + 2) * 7 + (W + 2) + (W + 2) * (8 * (W + 2) + 25) =
        (W + 2 + 1) * (9000 + 850 * (W + 2) + 3200) +
        (W + 2) * (8 * (W + 2) + 25) + (W + 2) * (8 * (W + 2) + 25) +
        (((W + 2) * (1400 + 7 + 2) + 1400 + 1) + 9000 + 1700 * (W + 2) + 5000 +
          32 + (W + 2) + 1 + 6 + (W + 2) + (W + 2) * 7 + (W + 2)) := by
      clear hSum hQuad1 hQuad2 hLin hM3 hM2 hW3M hW2M h1M hM4 hLift; omega
    rw [hSwap]
    exact Nat.le_trans hSum (Nat.le_trans hLift (Nat.mul_le_mul_left 8000 hM3))
  have hGen : ∀ C R : Nat, R ≤ 8000 * C →
      16000 * C + (16000 * C + R) ≤ 40000 * C := fun C R hR => by
    simpa only [← Nat.add_assoc, ← Nat.add_mul] using
      Nat.add_le_add_left (Nat.add_le_add_left hR (16000 * C)) (16000 * C)
  have hEqTop : ∀ C : Nat, 16000 * C +
      (((W + 2) * (1400 + 7 + 2) + 1400 + 1) +
        (((W + 2 + 1) * (9000 + 850 * (W + 2) + 3200) + 9000 + 1700 * (W + 2) + 5000) +
          (16000 * C + 32 + (W + 2) + (W + 2) * (8 * (W + 2) + 25)) + 1 + 6) +
        (W + 2) + (W + 2) * 7) +
      (W + 2) + (W + 2) * (8 * (W + 2) + 25) =
      16000 * C + (16000 * C +
        (((W + 2) * (1400 + 7 + 2) + 1400 + 1) +
          (W + 2 + 1) * (9000 + 850 * (W + 2) + 3200) + 9000 + 1700 * (W + 2) + 5000 +
          32 + (W + 2) + (W + 2) * (8 * (W + 2) + 25) + 1 + 6 +
          (W + 2) + (W + 2) * 7 + (W + 2) + (W + 2) * (8 * (W + 2) + 25))) := by
    intro C; clear hRest hGen hQuad1 hQuad2 hLin hM3 hM2 hW3M hW2M h1M hM4; omega
  rw [hEqTop (M * M * M)]
  exact hGen (M * M * M) _ hRest

/-- Circuit-free single-step combinator chaining `g0StarB_succStep_raw`, `rBd ↔ bitPrevTop u1`,
`g0StarB_succ_le_s1`, and `g0StarB_succStep_next` into `40000 * (4 + W)^3`. -/
private def g0StarB_succStep_comb {W d Wout Ws0 Ws1 Wraw Wbd : Nat}
    (hd : d + 1 ≤ W) (hWout : Wout ≤ W + 1)
    {u0 : BitVecQ d} {u1 : BitVecQ (d + 1)}
    {vPrev vMin vNext : BitVecQ Wout}
    {vS0 : BitVecQ Ws0} {vS1 : BitVecQ Ws1} {vRaw : BitVecQ Wraw} {vBd : BitVecQ Wbd}
    (hu0 : BitVecAtom u0) (hu1 : BitVecAtom u1)
    (hvPrev : BitVecAtom vPrev) (hvMin : BitVecAtom vMin) (hvNext : BitVecAtom vNext)
    (hvS0 : BitVecAtom vS0) (hvS1 : BitVecAtom vS1) (hvRaw : BitVecAtom vRaw) (hvBd : BitVecAtom vBd)
    (b0 zCond : QForm) (hb0QF : IsQFree b0 = true) (hb0Sz : qSize b0 = 1)
    (hzQF : IsQFree zCond = true) (hzSz : qSize zCond = 1)
    {Γ Δ : List QForm} (BCont : Nat)
    (ch : LeChain Γ vRaw vBd (W + 2) 9000)
    (hLsb : bitAt u1 0 = b0)
    (hBitSucc : ∀ j, bitAt u1 (j + 1) = bitAt u0 j)
    (hAndCons : ∀ {Γ' Δ' : List QForm}, bitAt u1 0 ∈ Γ' → ∀ j : Nat,
      GStarBounded 0 Γ' (qIff (andPrefix u1 (j + 1)) (andPrefix u0 j) :: Δ')
        (polyCost ((j + 1) * (2000 * (j + 1) + 2000)) Γ' Δ'))
    (hS1_0 : qIff (bitAt vS1 0) .bot ∈ Γ)
    (hS0_0 : qIff (bitAt vS0 0) .top ∈ Γ)
    (hS1_succ : ∀ j < W + 1, bitAt vS1 (j + 1) = bitAt vPrev j)
    (hIteRaw : ∀ k < W + 2, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt vRaw k) (qIte b0 (bitAt vS1 k) (bitAt vS0 k)) :: Δ')
        (polyCost 8500 Γ' Δ'))
    (hS0_succ : ∀ j < W + 1, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt vS0 (j + 1)) (bitAt u0 j) :: Δ') (polyCost 1400 Γ' Δ'))
    (hBdBit : ∀ k < W + 2, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt vBd k) (bitPrevTop u1 k) :: Δ') (polyCost 1400 Γ' Δ'))
    (hIteM : ∀ k < W + 1, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt vMin k) (qIte (ch.wire (W + 2)) (bitAt vRaw k) (bitAt vBd k)) :: Δ')
        (polyCost 8500 Γ' Δ'))
    (hIteN : ∀ k < W + 1, ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt vNext k) (qIte zCond (bitAt vPrev k) (bitAt vMin k)) :: Δ')
        (polyCost 8500 Γ' Δ'))
    (hZ0 : ∀ j < W + 2, ∀ {Γ' Δ' : List QForm}, zCond ∈ Γ' → (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt u0 j) .bot :: Δ') (polyCost (2000 * (4 + W)) Γ' Δ'))
    (hZ1 : ∀ j < W + 2, ∀ {Γ' Δ' : List QForm}, zCond ∈ Γ' → (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 Γ' (qIff (bitAt u1 j) .bot :: Δ') (polyCost (2000 * (4 + W)) Γ' Δ'))
    (hIH : ∀ k < W + 2, bvSuccBit u0 vPrev k ∈ Γ)
    (dCont : GStarBounded 0 (accumList (bvSuccBit u1 vNext) (W + 2) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (40000 * ((4 + W) * (4 + W) * (4 + W))) Γ Δ) :=
  let Eraw := accumList (bvSuccBit u1 vRaw) (W + 2)
  let bdPred : Nat → QForm := fun k => qIff (bitAt vBd k) (bitPrevTop u1 k)
  let Ebd := accumList bdPred (W + 2)
  let Enext := accumList (bvSuccBit u1 vNext) (W + 2)
  let leW := ch.wire (W + 2)
  have hLeAtom := ch.wire_atom (W + 2) (Nat.le_refl _)
  let Γ1 := Eraw ++ Γ
  let Γ2 := Ebd ++ Γ1
  let Γ3 := leW :: Γ2
  have sub1 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_append_right _ h
  have sub2 : ∀ a ∈ Γ, a ∈ Γ2 := fun _ h => List.mem_append_right _ (sub1 _ h)
  have sub3 : ∀ a ∈ Γ, a ∈ Γ3 := fun _ h => List.mem_cons_of_mem _ (sub2 _ h)
  have hLen3 : Γ.length ≤ Γ3.length := by
    simp only [Γ3, Γ2, Γ1, List.length_cons, List.length_append]; omega
  have hSz3 : qListSize Γ ≤ qListSize Γ3 := by
    simp only [Γ3, Γ2, Γ1, qListSize, qListSize_append]; omega
  let dLeaf := dCont.weakenSubLPoly sub3 hLen3 hSz3
  let dNext := g0StarB_seq_ctx
    (K₁ := W + 2) (Q₁ := (W + 2) * (8 * (W + 2) + 25))
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le _ _ _ (fun k hk => Nat.le_trans (qSize_bvSuccBit_le hu1 hvNext k)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_of_lt hk)) 25)))
    (fun B dB => g0StarB_succStep_next hd hWout hu0 hu1 hvPrev hvMin hvNext hvRaw hvBd
      zCond leW hzQF hzSz hLeAtom.1 hLeAtom.2 B List.mem_cons_self
      (fun k hk => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_append_left _ (mem_accumList_of_lt _ hk))))
      (fun k hk => sub3 _ (hIH k hk))
      (fun k hk {_ _} hSub => hIteM k hk (fun _ h => hSub _ (sub3 _ h)))
      (fun k hk {_ _} hSub => hIteN k hk (fun _ h => hSub _ (sub3 _ h)))
      (fun j hj {_ _} hz hSub => hZ0 j hj hz (fun _ h => hSub _ (sub3 _ h)))
      (fun j hj {_ _} hz hSub => hZ1 j hj hz (fun _ h => hSub _ (sub3 _ h))) dB)
    dLeaf
  let ch2 : LeChain Γ2 vRaw vBd (W + 2) 9000 :=
    { wire := ch.wire
      wire_atom := ch.wire_atom
      base := fun Γ' Δ' hSub => ch.base Γ' Δ' (fun _ h => hSub _ (sub2 _ h))
      step := fun k hk Γ' Δ' hSub => ch.step k hk Γ' Δ' (fun _ h => hSub _ (sub2 _ h)) }
  let dLe := g0StarB_succ_le_s1 hu1 hvRaw hvBd ch2
    (Nat.lt_of_le_of_lt hd (Nat.lt_trans (Nat.lt_succ_self W) (Nat.lt_succ_self (W + 1))))
    (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
    (Δ := Δ)
  let dCutLe := g0StarB_cut_single_cont leW 1 hLeAtom.1 (Nat.le_of_eq hLeAtom.2) dLe dNext
  have hBdQF : ∀ k, IsQFree (bdPred k) = true := fun k =>
    isQFree_qIff (isQFree_bitAt hvBd k) (isQFree_bitPrevTop hu1 k)
  have hBdSz : ∀ k < W + 2, qSize (bdPred k) ≤ 7 := fun k _ => by
    dsimp only [bdPred, qIff]; simp only [qSize, qSize_bitAt hvBd k, qSize_bitPrevTop hu1 k]; decide
  let dBd := g0StarB_seq_ctx
    (K₁ := W + 2) (Q₁ := (W + 2) * 7)
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le _ 7 _ hBdSz)
    (fun B dB => g0StarBAccumCuts bdPred hBdQF 1400 7 B (W + 2) hBdSz
      (fun k hk => hBdBit k hk (fun _ h => List.mem_append_right _ (sub1 _ h))) dB)
    dCutLe
  let dAll := g0StarB_seq_ctx
    (K₁ := W + 2) (Q₁ := (W + 2) * (8 * (W + 2) + 25))
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le _ _ _ (fun k hk => Nat.le_trans (qSize_bvSuccBit_le hu1 hvRaw k)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_of_lt hk)) 25)))
    (fun B dB => g0StarB_succStep_raw hd hu0 hu1 hvPrev hvS0 hvS1 hvRaw b0 hb0QF hb0Sz B
      hLsb hBitSucc hAndCons hS1_0 hS0_0 hS1_succ hIteRaw hS0_succ hIH dB)
    dBd
  dAll.mono (Nat.add_le_add_left (polyCost_mono (succ_step_comb_arith W) Γ Δ) BCont)

/-- Bitwise `qIff` relating `rS0` (`s1 (half cur)`) bit `j + 1` to `xSub x b d` bit `j`. -/
private def g0StarB_succ_s0_bit {W d : Nat} (hd : d + 1 ≤ W) (x : Fin W → Nat) (zW hZ : Nat)
    (b : Nat) {Γ Δ : List QForm}
    (hZMem : qIff (.fvar (b + zW)) .bot ∈ Γ) (hHZMem : qIff (.fvar (b + hZ)) .bot ∈ Γ)
    (rS0One : Nat) (j : Nat) :
    GStarBounded 0 Γ
      (qIff (bitAt (circuitBitVec b (Fin.cases rS0One (shiftRightWires 1 (shiftRightWires (W - (d + 1)) x zW) hZ)))
          (j + 1))
        (bitAt (xSub x b d (Nat.le_of_succ_le hd)) j) :: Δ)
      (polyCost 1400 Γ Δ) :=
  if hjd : j < d then by
    have hjW : j < W := by omega
    have hj1W : j + 1 < W := by omega
    have hj1W1 : j + 1 < W + 1 := by omega
    have hShift : j + 1 + (W - (d + 1)) < W := by omega
    have hIdx : (⟨j + 1 + (W - (d + 1)), hShift⟩ : Fin W) =
        ⟨W - d + j, by omega⟩ := by ext; dsimp only; omega
    have hEq : bitAt (circuitBitVec b (Fin.cases rS0One
        (shiftRightWires 1 (shiftRightWires (W - (d + 1)) x zW) hZ))) (j + 1) =
        bitAt (xSub x b d (Nat.le_of_succ_le hd)) j := by
      simp only [bitAt, circuitBitVec, xSub, hj1W1, hjd, ↓reduceDIte]
      have hFin : (⟨j + 1, hj1W1⟩ : Fin (W + 1)) = (⟨j, hjW⟩ : Fin W).succ := rfl
      rw [hFin, Fin.cases_succ]
      simp only [shiftRightWires, hj1W, hShift, ↓reduceDIte, hIdx]
    exact (g0StarB_iff_refl1400 (bitAt (xSub x b d (Nat.le_of_succ_le hd)) j)
      (isQFree_bitAt (bitVecAtom_xSub x b d _) j)
      (qSize_bitAt (bitVecAtom_xSub x b d _) j)).castR (by rw [hEq])
  else if hj1W : j + 1 < W then by
    have hjW : j < W := by omega
    have hj1W1 : j + 1 < W + 1 := by omega
    have hShift : ¬(j + 1 + (W - (d + 1)) < W) := by omega
    have hEq : qIff (bitAt (circuitBitVec b (Fin.cases rS0One
          (shiftRightWires 1 (shiftRightWires (W - (d + 1)) x zW) hZ))) (j + 1))
          (bitAt (xSub x b d (Nat.le_of_succ_le hd)) j) = qIff (.fvar (b + zW)) .bot := by
      simp only [bitAt, circuitBitVec, xSub, hj1W1, hjd, ↓reduceDIte]
      have hFin : (⟨j + 1, hj1W1⟩ : Fin (W + 1)) = (⟨j, hjW⟩ : Fin W).succ := rfl
      rw [hFin, Fin.cases_succ]
      simp only [shiftRightWires, hj1W, hShift, ↓reduceDIte]
    exact (g0StarB_ax_poly1400 (qIff (.fvar (b + zW)) .bot) hZMem
      (Nat.le_of_eq (qSize_qIff_fvar_bot _))).castR (congrArg (· :: Δ) hEq.symm)
  else if hjW : j < W then by
    have hj1W1 : j + 1 < W + 1 := by omega
    have hEq : qIff (bitAt (circuitBitVec b (Fin.cases rS0One
          (shiftRightWires 1 (shiftRightWires (W - (d + 1)) x zW) hZ))) (j + 1))
          (bitAt (xSub x b d (Nat.le_of_succ_le hd)) j) = qIff (.fvar (b + hZ)) .bot := by
      simp only [bitAt, circuitBitVec, xSub, hj1W1, hjd, ↓reduceDIte]
      have hFin : (⟨j + 1, hj1W1⟩ : Fin (W + 1)) = (⟨j, hjW⟩ : Fin W).succ := rfl
      rw [hFin, Fin.cases_succ]
      simp only [shiftRightWires, hj1W, ↓reduceDIte]
    exact (g0StarB_ax_poly1400 (qIff (.fvar (b + hZ)) .bot) hHZMem
      (Nat.le_of_eq (qSize_qIff_fvar_bot _))).castR (congrArg (· :: Δ) hEq.symm)
  else by
    have hj1W1 : ¬(j + 1 < W + 1) := by omega
    have hEq : qIff (bitAt (circuitBitVec b (Fin.cases rS0One
          (shiftRightWires 1 (shiftRightWires (W - (d + 1)) x zW) hZ))) (j + 1))
          (bitAt (xSub x b d (Nat.le_of_succ_le hd)) j) = qIff .bot .bot := by
      simp only [bitAt, hj1W1, hjd, ↓reduceDIte]
    exact g0StarB_iff_bot_bot1400.castR (congrArg (· :: Δ) hEq.symm)

/-- Bitwise `qIff` relating `rBd` (`s1 cur`) bit `k` to `bitPrevTop (xSub x b (d + 1)) k`. -/
private def g0StarB_succ_bd_bit {W d : Nat} (hd : d + 1 ≤ W) (x : Fin W → Nat) (zW bdOne : Nat)
    (b : Nat) {Γ Δ : List QForm}
    (hZMem : qIff (.fvar (b + zW)) .bot ∈ Γ) (hOneMem : qIff (.fvar (b + bdOne)) .top ∈ Γ)
    (k : Nat) :
    GStarBounded 0 Γ
      (qIff (bitAt (circuitBitVec b (Fin.cases bdOne (shiftRightWires (W - (d + 1)) x zW))) k)
        (bitPrevTop (xSub x b (d + 1) hd) k) :: Δ)
      (polyCost 1400 Γ Δ) :=
  match k with
  | 0 =>
      have hEq : qIff (bitAt (circuitBitVec b (Fin.cases bdOne (shiftRightWires (W - (d + 1)) x zW))) 0)
          (bitPrevTop (xSub x b (d + 1) hd) 0) = qIff (.fvar (b + bdOne)) .top := by
        simp only [bitAt, circuitBitVec, bitPrevTop, Nat.zero_lt_succ, ↓reduceDIte]; rfl
      (g0StarB_ax_poly1400 (qIff (.fvar (b + bdOne)) .top) hOneMem
        (by dsimp only [qIff]; simp only [qSize]; decide)).castR (congrArg (· :: Δ) hEq.symm)
  | j + 1 =>
      if hjd : j < d + 1 then by
        have hjW : j < W := by omega
        have hj1W1 : j + 1 < W + 1 := by omega
        have hShift : j + (W - (d + 1)) < W := by omega
        have hIdx : (⟨j + (W - (d + 1)), hShift⟩ : Fin W) =
            ⟨W - (d + 1) + j, by omega⟩ := by ext; dsimp only; omega
        have hEq : bitAt (circuitBitVec b (Fin.cases bdOne (shiftRightWires (W - (d + 1)) x zW))) (j + 1) =
            bitPrevTop (xSub x b (d + 1) hd) (j + 1) := by
          simp only [bitAt, circuitBitVec, bitPrevTop, xSub, hj1W1, hjd, ↓reduceDIte]
          have hFin : (⟨j + 1, hj1W1⟩ : Fin (W + 1)) = (⟨j, hjW⟩ : Fin W).succ := rfl
          rw [hFin, Fin.cases_succ]
          simp only [shiftRightWires, hShift, ↓reduceDIte, hIdx]
        exact (g0StarB_iff_refl1400 (bitPrevTop (xSub x b (d + 1) hd) (j + 1))
          (isQFree_bitPrevTop (bitVecAtom_xSub x b (d + 1) hd) (j + 1))
          (qSize_bitPrevTop (bitVecAtom_xSub x b (d + 1) hd) (j + 1))).castR (by rw [hEq])
      else if hjW : j < W then by
        have hj1W1 : j + 1 < W + 1 := by omega
        have hShift : ¬(j + (W - (d + 1)) < W) := by omega
        have hEq : qIff (bitAt (circuitBitVec b (Fin.cases bdOne
              (shiftRightWires (W - (d + 1)) x zW))) (j + 1))
              (bitPrevTop (xSub x b (d + 1) hd) (j + 1)) = qIff (.fvar (b + zW)) .bot := by
          simp only [bitAt, circuitBitVec, bitPrevTop, xSub, hj1W1, hjd, ↓reduceDIte]
          have hFin : (⟨j + 1, hj1W1⟩ : Fin (W + 1)) = (⟨j, hjW⟩ : Fin W).succ := rfl
          rw [hFin, Fin.cases_succ]
          simp only [shiftRightWires, hShift, ↓reduceDIte]
        exact (g0StarB_ax_poly1400 (qIff (.fvar (b + zW)) .bot) hZMem
          (Nat.le_of_eq (qSize_qIff_fvar_bot _))).castR (congrArg (· :: Δ) hEq.symm)
      else by
        have hj1W1 : ¬(j + 1 < W + 1) := by omega
        have hEq : qIff (bitAt (circuitBitVec b (Fin.cases bdOne
              (shiftRightWires (W - (d + 1)) x zW))) (j + 1))
              (bitPrevTop (xSub x b (d + 1) hd) (j + 1)) = qIff .bot .bot := by
          simp only [bitAt, bitPrevTop, hj1W1, hjd, ↓reduceDIte]
        exact g0StarB_iff_bot_bot1400.castR (congrArg (· :: Δ) hEq.symm)

/-- From `addIsZero` on `shiftRightWires (W - (d + 1)) x zW`, every bit `j` of `xSub x b (d + 1)`
equals `.bot` in `polyCost (2000 * (4 + W))`. -/
private def g0StarB_succ_z_u1 {W d : Nat} (hd : d + 1 ≤ W) {c cTot : QCircuit}
    (x : Fin W → Nat) (zW : Nat) (hcur : ∀ i, shiftRightWires (W - (d + 1)) x zW i < c.size)
    (eZero : (addIsZero c (shiftRightWires (W - (d + 1)) x zW) hcur).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hZero : .fvar (b + (addIsZero c (shiftRightWires (W - (d + 1)) x zW) hcur).wire) ∈ Γ)
    (j : Nat) :
    GStarBounded 0 Γ (qIff (bitAt (xSub x b (d + 1) hd) j) .bot :: Δ)
      (polyCost (2000 * (4 + W)) Γ Δ) :=
  if hjd : j < d + 1 then by
    have hjW : j < W := by omega
    have hShift : j + (W - (d + 1)) < W := by omega
    have hIdx : (⟨j + (W - (d + 1)), hShift⟩ : Fin W) =
        ⟨W - (d + 1) + j, by omega⟩ := by ext; dsimp only; omega
    have hEq : qIff (.fvar (b + shiftRightWires (W - (d + 1)) x zW ⟨j, hjW⟩)) .bot =
        qIff (bitAt (xSub x b (d + 1) hd) j) .bot := by
      simp only [shiftRightWires, hShift, bitAt, xSub, hjd, ↓reduceDIte, hIdx]
    exact ((g0StarB_addIsZero_elim_bit (shiftRightWires (W - (d + 1)) x zW) hcur
      eZero hDef hZero ⟨j, hjW⟩).castR (congrArg (· :: Δ) hEq)).mono
      (polyCost_mono (by omega) Γ Δ)
  else by
    have hEq : qIff (bitAt (xSub x b (d + 1) hd) j) .bot = qIff .bot .bot := by
      simp only [bitAt, hjd, ↓reduceDIte]
    exact (g0StarB_iff_bot_bot1400.castR (congrArg (· :: Δ) hEq.symm)).mono
      (polyCost_mono (by omega) Γ Δ)

/-- Pure `Nat` helper bounding `(W + 2) + (W + 2) * (8 * (W + 2) + 25) + 32 ≤ 1000 * (4 + W)^3`. -/
private theorem succ_tail_cube_le (W : Nat) :
    (W + 2) + (W + 2) * (8 * (W + 2) + 25) + 32 ≤ 1000 * ((4 + W) * (4 + W) * (4 + W)) := by
  let M := 4 + W
  have h1M : 1 ≤ M := by dsimp only [M]; omega
  have hW2M : W + 2 ≤ M := by dsimp only [M]; omega
  have hM2 : M ≤ M * M := Nat.le_mul_of_pos_left M h1M
  have hM3 : M * M ≤ M * M * M := Nat.le_mul_of_pos_right (M * M) h1M
  have a1 : 8 * (W + 2) + 25 ≤ 100 * M := by dsimp only [M]; omega
  have a2 : (W + 2) * (8 * (W + 2) + 25) ≤ 100 * (M * M) := by
    have z := Nat.mul_le_mul hW2M a1
    have eq1 : M * (100 * M) = 100 * (M * M) := by
      rw [← Nat.mul_assoc M 100 M, Nat.mul_comm M 100, Nat.mul_assoc]
    rw [eq1] at z; exact z
  have a3 : (W + 2) + 32 ≤ 100 * (M * M) := by
    have b1 : (W + 2) + 32 ≤ 100 * M := by dsimp only [M]; omega
    exact Nat.le_trans b1 (Nat.mul_le_mul_left 100 hM2)
  have a4 := Nat.add_le_add a2 a3
  rw [← Nat.add_mul] at a4
  have eq2 : (W + 2) + (W + 2) * (8 * (W + 2) + 25) + 32 =
      (W + 2) * (8 * (W + 2) + 25) + ((W + 2) + 32) := by omega
  rw [eq2]
  exact Nat.le_trans a4 (Nat.le_trans (Nat.mul_le_mul_right (M * M) (by decide : 200 ≤ 1000))
    (Nat.mul_le_mul_left 1000 hM3))

/-- Pure `Nat` step-collapse budget bound for `dStepClean` in `g0StarB_compileSucc_accum`. -/
private theorem succ_step_clean_arith (W : Nat) :
    40000 * ((4 + W) * (4 + W) * (4 + W)) + 32 + (W + 2) + (W + 2) * (8 * (W + 2) + 25) ≤
      42000 * ((4 + W) * (4 + W) * (4 + W)) := by
  have h1 := Nat.add_le_add_left (succ_tail_cube_le W) (40000 * ((4 + W) * (4 + W) * (4 + W)))
  rw [← Nat.add_mul] at h1
  have hRe : ∀ C : Nat, 40000 * C + 32 + (W + 2) + (W + 2) * (8 * (W + 2) + 25) =
      40000 * C + ((W + 2) + (W + 2) * (8 * (W + 2) + 25) + 32) := by intro C; omega
  rw [hRe _]
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by decide : 41000 ≤ 42000))

/-- Pure `Nat` induction-step budget bound for `g0StarB_compileSucc_accum`. -/
private theorem succ_loop_ind_arith (W d : Nat) :
    (d + 1) * (45000 * ((4 + W) * (4 + W) * (4 + W))) +
      42000 * ((4 + W) * (4 + W) * (4 + W)) + (W + 2) + (W + 2) * (8 * (W + 2) + 25) ≤
      (d + 1 + 1) * (45000 * ((4 + W) * (4 + W) * (4 + W))) := by
  have hTail : (W + 2) + (W + 2) * (8 * (W + 2) + 25) ≤
      3000 * ((4 + W) * (4 + W) * (4 + W)) :=
    Nat.le_trans (Nat.le_add_right _ 32)
      (Nat.le_trans (succ_tail_cube_le W) (Nat.mul_le_mul_right _ (by decide : 1000 ≤ 3000)))
  have hStep : 42000 * ((4 + W) * (4 + W) * (4 + W)) + (W + 2) + (W + 2) * (8 * (W + 2) + 25) ≤
      45000 * ((4 + W) * (4 + W) * (4 + W)) := by
    have s := Nat.add_le_add_left hTail (42000 * ((4 + W) * (4 + W) * (4 + W)))
    rw [← Nat.add_assoc, ← Nat.add_mul] at s; exact s
  rw [Nat.add_mul (d + 1) 1 (45000 * ((4 + W) * (4 + W) * (4 + W))), Nat.one_mul]
  have s := Nat.add_le_add_left hStep ((d + 1) * (45000 * ((4 + W) * (4 + W) * (4 + W))))
  simpa only [Nat.add_assoc] using s

/-- Top-down `G_0^*` induction proving `accumList (bvSuccBit (xSub (inW 0) b d hd)
(succLoopVec c inW hin d hd).wires) (ws 0 + 2)` for every `d ≤ ws 0`. -/
private def g0StarB_compileSucc_accum (c cTot : QCircuit) {ws : Fin 1 → Nat}
    (inW : ∀ i, Fin (ws i) → Nat) (hin : ∀ i j, inW i j < c.size) :
    ∀ (d : Nat) (hd : d ≤ ws 0),
      (succLoopVec c inW hin d hd).circuit.Extends cTot →
      ∀ {b : Nat} {Γ Δ : List QForm} (BCont : Nat),
        (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) →
        GStarBounded 0
          (accumList (bvSuccBit (xSub (inW 0) b d hd)
            (circuitBitVec b (succLoopVec c inW hin d hd).wires)) (ws 0 + 2) ++ Γ) Δ BCont →
        GStarBounded 0 Γ Δ
          (BCont + polyCost ((d + 1) * (45000 * ((4 + ws 0) * (4 + ws 0) * (4 + ws 0)))) Γ Δ)
  | 0, hd, hExt, b, Γ, Δ, BCont, hDef, dCont => by
      let W := ws 0
      let rBase := compileFuncCore (onePV1 0) c (fun i => inW i.succ) (fun i => hin i.succ)
      let rZ := addConstFalse rBase.circuit
      have eZ : rZ.circuit.Extends cTot := hExt
      have eBase : rBase.circuit.Extends cTot :=
        rBase.circuit.extends_trans (rBase.circuit.extends_of_logicExtends rZ.ext) eZ
      have mZ : qIff (.fvar (b + rZ.wire)) .bot ∈ Γ := mem_addConstFalse eZ hDef
      have mOne : qIff (.fvar (b + (addConstTrue c).wire)) .top ∈ Γ :=
        mem_addConstTrue eBase hDef
      let Wout := funcOutWidth succFunc ws
      have hWoutEq : Wout = W + 1 := Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le W))
      let basePad := (succLoopVec c inW hin 0 hd).wires
      have hV0 : qIff (bitAt (circuitBitVec b basePad) 0) .top ∈ Γ := by
        have h0 : 0 < Wout := by omega
        have hBit0 : bitAt (circuitBitVec b basePad) 0 = .fvar (b + (addConstTrue c).wire) := by
          simp only [basePad, succLoopVec, compileLRNLoop, padWireVec, bitAt, circuitBitVec, h0,
            Nat.zero_lt_one, ↓reduceDIte]
          rfl
        rw [hBit0]; exact mOne
      refine (g0StarB_succBase_accum (W := W) (bitVecAtom_xSub (inW 0) b 0 hd)
        (bitVecAtom_circuitBitVec b basePad) BCont hV0 (fun j _ {_ _} hSub => by
          if hj1 : j + 1 < funcOutWidth succFunc ws then
            have hNot1 : ¬(j + 1 < funcOutWidth (onePV1 0) (fun i => ws i.succ)) := by
              change ¬(j + 1 < 1); omega
            have hBitJ : qIff (bitAt (circuitBitVec b basePad) (j + 1)) .bot =
                qIff (.fvar (b + rZ.wire)) .bot := by
              simp only [basePad, succLoopVec, compileLRNLoop, padWireVec, bitAt, circuitBitVec,
                hj1, hNot1, ↓reduceDIte]
              rfl
            exact (g0StarB_ax_poly1400 (qIff (.fvar (b + rZ.wire)) .bot) (hSub _ mZ)
              (Nat.le_of_eq (qSize_qIff_fvar_bot _))).castR (congrArg (· :: _) hBitJ.symm)
          else
            have hBitJ : qIff (bitAt (circuitBitVec b basePad) (j + 1)) .bot = qIff .bot .bot := by
              simp only [bitAt, hj1, ↓reduceDIte]
            exact g0StarB_iff_bot_bot1400.castR (congrArg (· :: _) hBitJ.symm)) dCont).mono ?_
      apply Nat.add_le_add_left
      refine polyCost_mono ?_ Γ Δ
      simp only [Nat.zero_add, Nat.one_mul]
      exact Nat.mul_le_mul_right _ (by decide : 16000 ≤ 45000)
  | d + 1, hd, hExt, b, Γ, Δ, BCont, hDef, dCont => by
      let W := ws 0
      let rBase := compileFuncCore (onePV1 0) c (fun i => inW i.succ) (fun i => hin i.succ)
      let h1b := c.size_le_of_extends (c.extends_of_logicExtends rBase.ext)
      let rZ := addConstFalse rBase.circuit
      let h2b := rBase.circuit.size_le_of_extends (rBase.circuit.extends_of_logicExtends rZ.ext)
      let eZB := c.logicExtends_trans rBase.ext rZ.ext
      let Wout := funcOutWidth succFunc ws
      have hWoutEq : Wout = W + 1 := Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le W))
      let rPrev := succLoopVec c inW hin d (Nat.le_of_succ_le hd)
      let s := W - (d + 1)
      have hs : s < W := by omega
      let cur := shiftRightWires s (inW 0) rZ.wire
      let h1 := rZ.circuit.size_le_of_extends (rZ.circuit.extends_of_logicExtends rPrev.ext)
      let hxZ : ∀ j, inW 0 j < rZ.circuit.size := fun j =>
        Nat.lt_of_lt_of_le (hin 0 j) (Nat.le_trans h1b h2b)
      let hcur : ∀ j, cur j < rPrev.circuit.size := fun j =>
        Nat.lt_of_lt_of_le (shiftRightWires_lt s hxZ rZ.lt j) h1
      let rZero := addIsZero rPrev.circuit cur hcur
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rZero.ext)
      let eZ0 := rZ.circuit.logicExtends_trans rPrev.ext rZero.ext
      let hSz0 := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZB eZ0))
      let rS0 := compileFuncCore (.comp .s1 (fun _ => .comp .half (fun _ => .proj 0))) rZero.circuit
        (consWires cur (consWires rPrev.wires (fun i => inW i.succ)))
        (consWires_lt (fun j => Nat.lt_of_lt_of_le (hcur j) h2)
          (consWires_lt (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) h2)
            (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz0)))
      let h3 := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
      let eS0 := rZ.circuit.logicExtends_trans eZ0 rS0.ext
      let hSz1 := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZB eS0))
      let rS1 := compileFuncCore (.comp .s0 (fun _ => .proj 1)) rS0.circuit
        (consWires cur (consWires rPrev.wires (fun i => inW i.succ)))
        (consWires_lt (fun j => Nat.lt_of_lt_of_le (hcur j) (Nat.le_trans h2 h3))
          (consWires_lt (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2 h3))
            (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSz1)))
      let h4 := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
      let eS1 := rZ.circuit.logicExtends_trans eS0 rS1.ext
      let hBit0 : inW 0 ⟨s, hs⟩ < rS1.circuit.size :=
        Nat.lt_of_lt_of_le (hxZ ⟨s, hs⟩)
          (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4)))
      let rRaw := addBvIte rS1.circuit
        (Nat.max (W + 1) (Wout + 1)) (inW 0 ⟨s, hs⟩) rS1.wires rS0.wires
        hBit0 rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4)
      let h5 := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
      let eRaw := rZ.circuit.logicExtends_trans eS1 rRaw.ext
      let hSzB := c.size_le_of_extends (c.extends_of_logicExtends (c.logicExtends_trans eZB eRaw))
      let rBdRaw := compileFuncCore .s1 rRaw.circuit
        (consWires cur (fun i => inW i.succ))
        (consWires_lt (fun j => Nat.lt_of_lt_of_le (hcur j)
            (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
          (fun i j => Nat.lt_of_lt_of_le (hin i.succ j) hSzB))
      let h6 := rRaw.circuit.size_le_of_extends (rRaw.circuit.extends_of_logicExtends rBdRaw.ext)
      let rMin := addBvMin rBdRaw.circuit Wout rRaw.wires rBdRaw.wires
        (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6) rBdRaw.lt
      let h7 := rBdRaw.circuit.size_le_of_extends (rBdRaw.circuit.extends_of_logicExtends rMin.ext)
      let rNext := addBvIte rMin.circuit Wout rZero.wire rPrev.wires rMin.wires
        (Nat.lt_of_lt_of_le rZero.lt
          (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7)))))
        (fun j => Nat.lt_of_lt_of_le (rPrev.lt j)
          (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7))))))
        rMin.lt
      have exNext : rNext.circuit.Extends cTot := hExt
      have exMin : rMin.circuit.Extends cTot :=
        rMin.circuit.extends_trans (rMin.circuit.extends_of_logicExtends rNext.ext) exNext
      let rLe := addBvLeFlex rBdRaw.circuit rRaw.wires rBdRaw.wires
        (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6) rBdRaw.lt
      let rMinIte := addBvIte rLe.circuit Wout rLe.wire rRaw.wires rBdRaw.wires rLe.lt
        (fun j => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (rRaw.lt j) h6)
          (rBdRaw.circuit.size_le_of_extends (rBdRaw.circuit.extends_of_logicExtends rLe.ext)))
        (fun j => Nat.lt_of_lt_of_le (rBdRaw.lt j)
          (rBdRaw.circuit.size_le_of_extends (rBdRaw.circuit.extends_of_logicExtends rLe.ext)))
      have exMinIte : rMinIte.circuit.Extends cTot := exMin
      have exLe : rLe.circuit.Extends cTot :=
        rLe.circuit.extends_trans (rLe.circuit.extends_of_logicExtends rMinIte.ext) exMinIte
      have exBd : rBdRaw.circuit.Extends cTot :=
        rBdRaw.circuit.extends_trans (rBdRaw.circuit.extends_of_logicExtends rMin.ext) exMin
      have exRaw : rRaw.circuit.Extends cTot :=
        rRaw.circuit.extends_trans (rRaw.circuit.extends_of_logicExtends rBdRaw.ext) exBd
      have exS1 : rS1.circuit.Extends cTot :=
        rS1.circuit.extends_trans (rS1.circuit.extends_of_logicExtends rRaw.ext) exRaw
      have exS0 : rS0.circuit.Extends cTot :=
        rS0.circuit.extends_trans (rS0.circuit.extends_of_logicExtends rS1.ext) exS1
      have exZero : rZero.circuit.Extends cTot :=
        rZero.circuit.extends_trans (rZero.circuit.extends_of_logicExtends rS0.ext) exS0
      have exPrev : rPrev.circuit.Extends cTot :=
        rPrev.circuit.extends_trans (rPrev.circuit.extends_of_logicExtends rZero.ext) exZero
      have exRZ : rZ.circuit.Extends cTot :=
        rZ.circuit.extends_trans (rZ.circuit.extends_of_logicExtends rPrev.ext) exPrev
      let rHalfZ := addConstFalse rZero.circuit
      have exHalfZ : rHalfZ.circuit.Extends cTot :=
        rHalfZ.circuit.extends_trans
          (rHalfZ.circuit.extends_of_logicExtends (addConstTrue rHalfZ.circuit).ext) exS0
      have mZ : qIff (.fvar (b + rZ.wire)) .bot ∈ Γ := mem_addConstFalse exRZ hDef
      have mHalfZ : qIff (.fvar (b + rHalfZ.wire)) .bot ∈ Γ := mem_addConstFalse exHalfZ hDef
      have mS0One : qIff (.fvar (b + (addConstTrue rHalfZ.circuit).wire)) .top ∈ Γ :=
        mem_addConstTrue exS0 hDef
      have mS1Zero : qIff (.fvar (b + (addConstFalse rS0.circuit).wire)) .bot ∈ Γ :=
        mem_addConstFalse exS1 hDef
      have mBdOne : qIff (.fvar (b + (addConstTrue rRaw.circuit).wire)) .top ∈ Γ :=
        mem_addConstTrue exBd hDef
      let u0 := xSub (inW 0) b d (Nat.le_of_succ_le hd)
      let u1 := xSub (inW 0) b (d + 1) hd
      let Eprev := accumList (bvSuccBit u0 (circuitBitVec b rPrev.wires)) (W + 2)
      let ΓP := Eprev ++ Γ
      have hSubP : ∀ a ∈ Γ, a ∈ ΓP := fun _ h => List.mem_append_right _ h
      have hWbd : funcOutWidth PV1Func.s1 (consBounds (ws 0) (fun i => ws i.succ)) = W + 1 := rfl
      have hMax1 : Nat.max (W + 1) (Wout + 1) = W + 2 := by
        rw [hWoutEq]; exact Nat.max_eq_right (Nat.le_succ (W + 1))
      have hMax2 : Nat.max (W + 2) (W + 1) = W + 2 := Nat.max_eq_left (Nat.le_succ (W + 1))
      let chRaw := leChain_addBvLeFlex rRaw.wires rBdRaw.wires
        (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6) rBdRaw.lt exLe b ΓP
        (fun φ hφ => hSubP _ (hDef φ hφ))
      let ch : LeChain ΓP (circuitBitVec b rRaw.wires) (circuitBitVec b rBdRaw.wires) (W + 2) 9000 :=
        (chRaw.extend (Nat.le_refl _) (W + 2)
          (by rw [hWbd, hMax1, hMax2])).monoP (Nat.le_of_ble_eq_true rfl)
      have hChTop : ch.wire (W + 2) = .fvar (b + rLe.wire) := by
        dsimp only [ch, chRaw, LeChain.monoP, LeChain.extend, leChain_addBvLeFlex]
        rw [show Nat.min (W + 2) (Nat.max (Nat.max (W + 1) (Wout + 1))
          (funcOutWidth PV1Func.s1 (consBounds (ws 0) (fun i => ws i.succ)))) =
          Nat.max (Nat.max (W + 1) (Wout + 1))
            (funcOutWidth PV1Func.s1 (consBounds (ws 0) (fun i => ws i.succ))) by
          rw [hWbd, hMax1, hMax2]; exact Nat.min_self (W + 2)]; rfl
      have hLsb : bitAt u1 0 = .fvar (b + inW 0 ⟨s, hs⟩) := by
        simp only [u1, xSub, bitAt, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_zero]; rfl
      have hS1_0 : qIff (bitAt (circuitBitVec b rS1.wires) 0) .bot ∈ ΓP := by
        simp only [bitAt, circuitBitVec, funcOutWidth, consBounds, Nat.zero_lt_succ, ↓reduceDIte]
        exact hSubP _ mS1Zero
      have hS0_0 : qIff (bitAt (circuitBitVec b rS0.wires) 0) .top ∈ ΓP := by
        simp only [bitAt, circuitBitVec, funcOutWidth, consBounds, Nat.zero_lt_succ, ↓reduceDIte]
        exact hSubP _ mS0One
      have hS1_succ : ∀ j < W + 1,
          bitAt (circuitBitVec b rS1.wires) (j + 1) = bitAt (circuitBitVec b rPrev.wires) j := by
        intro j hj
        have hjO : j < funcOutWidth succFunc ws := by change j < Wout; omega
        have hj1' : j + 1 < funcOutWidth (.comp .s0 (fun _ => .proj 1))
            (consBounds (ws 0) (consBounds (funcOutWidth succFunc ws) (fun i => ws i.succ))) :=
          Nat.succ_lt_succ hjO
        simp only [bitAt, circuitBitVec, hjO, hj1', ↓reduceDIte]; rfl
      have hLenP : Γ.length ≤ ΓP.length := by simp only [ΓP, List.length_append]; omega
      have hSzP : qListSize Γ ≤ qListSize ΓP := by simp only [ΓP, qListSize_append]; omega
      let dStepClean := g0StarB_seq_ctx
        (K₁ := W + 2) (Q₁ := (W + 2) * (8 * (W + 2) + 25))
        (Nat.le_of_eq (accumList_length _ _))
        (qListSize_accumList_le _ _ _ (fun k hk => Nat.le_trans
          (qSize_bvSuccBit_le (bitVecAtom_xSub (inW 0) b (d + 1) hd)
            (bitVecAtom_circuitBitVec b rNext.wires) k)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_of_lt hk)) 25)))
        (fun B dB => g0StarB_succStep_comb (W := W) hd (by omega : Wout ≤ W + 1)
          (bitVecAtom_xSub (inW 0) b d (Nat.le_of_succ_le hd))
          (bitVecAtom_xSub (inW 0) b (d + 1) hd)
          (bitVecAtom_circuitBitVec b rPrev.wires)
          (bitVecAtom_circuitBitVec b rMin.wires)
          (bitVecAtom_circuitBitVec b rNext.wires)
          (bitVecAtom_circuitBitVec b rS0.wires)
          (bitVecAtom_circuitBitVec b rS1.wires)
          (bitVecAtom_circuitBitVec b rRaw.wires)
          (bitVecAtom_circuitBitVec b rBdRaw.wires)
          (.fvar (b + inW 0 ⟨s, hs⟩)) (.fvar (b + rZero.wire)) rfl rfl rfl rfl B
          ch hLsb (xSub_bit_succ (inW 0) b d hd)
          (fun hM => g0StarB_andPrefix_cons_true (inW 0) b d hd hM)
          hS1_0 hS0_0 hS1_succ
          (fun k hk {_ _} hSub =>
            have hkRaw : k < Nat.max (W + 1) (Wout + 1) := by rw [hMax1]; exact hk
            (g0StarB_addBvIte_wire exRaw (fun φ hφ => hSub _ (hSubP _ (hDef φ hφ))) ⟨k, hkRaw⟩).castR
              (congrArg (· :: _) (congrArg (qIff · _)
                (by simp only [bitAt, circuitBitVec, hkRaw, ↓reduceDIte]; rfl))))
          (fun j _ {_ _} hSub =>
            g0StarB_succ_s0_bit hd (inW 0) rZ.wire rHalfZ.wire b
              (hSub _ (hSubP _ mZ)) (hSub _ (hSubP _ mHalfZ)) (addConstTrue rHalfZ.circuit).wire j)
          (fun k _ {_ _} hSub =>
            g0StarB_succ_bd_bit hd (inW 0) rZ.wire (addConstTrue rRaw.circuit).wire b
              (hSub _ (hSubP _ mZ)) (hSub _ (hSubP _ mBdOne)) k)
          (fun k hk {_ Δ'} hSub =>
            have hkO : k < Wout := by omega
            (g0StarB_addBvIte_wire exMinIte (fun φ hφ => hSub _ (hSubP _ (hDef φ hφ))) ⟨k, hkO⟩).castR
              (congrArg (· :: Δ') (by
                rw [hChTop]
                exact congrArg (qIff · _)
                  (by simp only [bitAt, circuitBitVec, hkO, ↓reduceDIte]; rfl))))
          (fun k hk {_ _} hSub =>
            have hkO : k < Wout := by omega
            (g0StarB_addBvIte_wire exNext (fun φ hφ => hSub _ (hSubP _ (hDef φ hφ))) ⟨k, hkO⟩).castR
              (congrArg (· :: _) (congrArg (qIff · _)
                (by simp only [bitAt, circuitBitVec, hkO, ↓reduceDIte]; rfl))))
          (fun j _ {_ _} hz hSub =>
            (g0StarB_succ_z_u1 hd (inW 0) rZ.wire hcur exZero
              (fun φ hφ => hSub _ (hSubP _ (hDef φ hφ))) hz (j + 1)).castR
              (by rw [xSub_bit_succ (inW 0) b d hd j]))
          (fun j _ {_ _} hz hSub =>
            g0StarB_succ_z_u1 hd (inW 0) rZ.wire hcur exZero
              (fun φ hφ => hSub _ (hSubP _ (hDef φ hφ))) hz j)
          (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dB)
        (dCont.weakenSubLPoly hSubP hLenP hSzP)
      let dWrap := g0StarB_seq_ctx
        (K₁ := W + 2) (Q₁ := (W + 2) * (8 * (W + 2) + 25))
        (Nat.le_of_eq (accumList_length _ _))
        (qListSize_accumList_le _ _ _ (fun k hk => Nat.le_trans
          (qSize_bvSuccBit_le (bitVecAtom_xSub (inW 0) b d (Nat.le_of_succ_le hd))
            (bitVecAtom_circuitBitVec b rPrev.wires) k)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_of_lt hk)) 25)))
        (fun B dB => g0StarB_compileSucc_accum c cTot inW hin d (Nat.le_of_succ_le hd)
          exPrev B hDef dB)
        (dStepClean.mono (Nat.add_le_add_left
          (polyCost_mono (succ_step_clean_arith W) ΓP Δ) BCont))
      exact dWrap.mono (Nat.add_le_add_left
        (polyCost_mono (succ_loop_ind_arith W d) Γ Δ) BCont)

/-- Full bitwise successor specification for `compileFunc c succFunc inW hin` in `G_0^*`:
exposes `bvSuccBit (circuitBitVec b (inW 0)) (circuitBitVec b (compileFunc c succFunc inW hin).wires) k`
for all `k < ws 0 + 2` in polynomial continuation cost. -/
def g0StarB_compileSucc_spec (c cTot : QCircuit) {ws : Fin 1 → Nat}
    (inW : ∀ i, Fin (ws i) → Nat) (hin : ∀ i j, inW i j < c.size)
    (hExt : (compileFunc c succFunc inW hin).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (dCont : GStarBounded 0
      (accumList (bvSuccBit (circuitBitVec b (inW 0))
        (circuitBitVec b (compileFunc c succFunc inW hin).wires)) (ws 0 + 2) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((ws 0 + 1) * (45000 * ((4 + ws 0) * (4 + ws 0) * (4 + ws 0)))) Γ Δ) :=
  g0StarB_compileSucc_accum c cTot inW hin (ws 0) (Nat.le_refl (ws 0)) hExt BCont hDef
    (dCont.castL (by rw [xSub_self_eq (inW 0) b]; rfl))

end PNP.S12ToG1Star
