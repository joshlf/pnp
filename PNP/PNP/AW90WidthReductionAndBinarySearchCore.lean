/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AW90WidthBoundedOracleCircuitCore

/-!
# Allender–Wilson (1990): Width-Bounded Reducibility, Binary Search, and Width Separations

This module formalizes the three flagship theorems of Eric Allender and Christopher B. Wilson (1990),
*"Width-bounded reducibility and binary search over complexity classes"*, *Proceedings of the Fifth
Annual IEEE Structure in Complexity Theory Conference (SCT '90)*, pp. 122–129
(`doi:10.1109/sct.1990.113961`), building on the concrete circuit, machine, and query-accounting
foundations in `PNP.AW90WidthBoundedOracleCircuitCore`.

## Main Results

1. **Flagship Theorem 1 (`aw90_width_bounded_red_equiv_rst`):**
   Exact three-way structural equivalence between Ruzzo–Simon–Tompa deterministic logspace oracle
   reductions `L_{RST}^A`, uniform `O(log n)`-width `AC^0` oracle circuits, and uniform
   `O(log n)`-width `NC^1` oracle circuits:
   `InLRST A L ↔ InAC0LogWidth A L` and `InAC0LogWidth A L ↔ InNC1LogWidth A L`.
2. **Flagship Theorem 2 (`aw90_binary_search_width_depth_char`):**
   Exact characterization of binary search over `NP`, proving bidirectional inclusions
   `InWidthDepthRedNP L ↔ InPNPLog L` and `InPNPLog L ↔ InPParNP L`
   (`P^{NP[O(log n)]} = P_{||}^{NP}`).
3. **Flagship Theorem 3 (`aw90_width_log_vs_poly_separation`):**
   Explicit relativized separation against `aw90WidthOracle`, placing `adaptiveChain` inside
   unrestricted polynomial-width adaptive `P^A` while excluding `L_{RST}^A`, `AC^0(A)_{O(log n)}`,
   `NC^1(A)_{O(log n)}`, `AC^0(A)_{O(1)}`, `P^{A[O(log n)]}`, `P^{A[O(1)]}`, `P_{||}^A`, and
   `InWidthDepthRed A`.
-/

set_option autoImplicit false

namespace PNP.AW90

/-! ## Section 1: Flagship Theorem 1 — Width-Bounded Oracle Circuits Capture `L_{RST}^A` -/

/-- Upper bound on the query length produced by `M : LogSpaceOracleProg` at input length `n`. -/
def LogSpaceOracleProg.qLenCap (M : LogSpaceOracleProg) : PolyBound :=
  (M.queryLen.valBound.comp (PolyBound.idPlusOne.add M.widthBound.powPoly)).add (PolyBound.const 1)

/-- For every `x` and `s < 2 ^ M.widthBound.eval x.length`, `M.queryLen` is strictly below
`M.qLenCap.eval x.length`. -/
theorem LogSpaceOracleProg.queryLen_lt_qLenCap (M : LogSpaceOracleProg) (x : Word) {s : Nat}
    (hs : s < 2 ^ M.widthBound.eval x.length) :
    M.queryLen.eval x [] [0, s] < M.qLenCap.eval x.length := by
  have hvb := M.queryLen.eval_le_valBound x [] [0, s]
  have hpow := M.widthBound.pow2_le_poly x.length
  have hctx : ctxSize x [] [0, s] ≤
      (PolyBound.idPlusOne.add M.widthBound.powPoly).eval x.length := by
    have hadd := PolyBound.le_add_eval PolyBound.idPlusOne M.widthBound.powPoly x.length
    simp only [PolyBound.eval_idPlusOne] at hadd
    unfold ctxSize
    simp only [List.length_nil, List.foldl_cons, List.foldl_nil, Nat.max_self, Nat.zero_max]
    omega
  have h1 := le_trans hvb (le_trans (M.queryLen.valBound.eval_mono hctx)
    (M.queryLen.valBound.eval_comp_le _ x.length))
  have h2 := PolyBound.le_add_eval
    (M.queryLen.valBound.comp (PolyBound.idPlusOne.add M.widthBound.powPoly))
    (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at h2
  unfold LogSpaceOracleProg.qLenCap
  omega

/-- Micro-layer stride per step of `M`: `P_S(n) * Q(n)` where `P_S = M.widthBound.powPoly` and
`Q = M.qLenCap`. -/
def LogSpaceOracleProg.microStride (M : LogSpaceOracleProg) : PolyBound :=
  M.widthBound.powPoly.mul M.qLenCap

/-- Micro-layer activation predicate: micro-layer `ℓ` encodes `(t, s, len)` and activates iff
the phase bit `bus % 2` equals `t % 2`, the state `bus / 2` equals `s`, and `M.queryLen` equals
`len`. -/
def LogSpaceOracleProg.microActiveExpr (M : LogSpaceOracleProg) (ellExpr busExpr : NatExpr) :
    LocalExpr :=
  let stride := NatExpr.poly M.microStride .inLen
  let qCap := NatExpr.poly M.qLenCap .inLen
  let tExpr := NatExpr.div ellExpr stride
  let remExpr := NatExpr.mod ellExpr stride
  let sExpr := NatExpr.div remExpr qCap
  let lenExpr := NatExpr.mod remExpr qCap
  let stateExpr := NatExpr.div busExpr (.const 2)
  .and (.eq (.mod busExpr (.const 2)) (.mod tExpr (.const 2)))
    (.and (.eq stateExpr sExpr)
      (.eq (M.queryLen.subst01 (.const 0) stateExpr) lenExpr))

/-- Uniform `O(log n)`-width `AC^0` circuit family simulating `M : LogSpaceOracleProg`. -/
def LogSpaceOracleProg.toAC0Width (M : LogSpaceOracleProg) :
    AC0Width (M.widthBound.add (LogBound.const 1)).eval :=
  let wb' := M.widthBound.add (LogBound.const 1)
  let stageB := M.stepBound.mul M.microStride
  let strideE := NatExpr.poly M.microStride .inLen
  let qCapE := NatExpr.poly M.qLenCap .inLen
  let ellE := NatExpr.unpairL (.var 0)
  let idxE := NatExpr.unpairR (.var 0)
  let stateE := NatExpr.div (.var 1) (.const 2)
  let askDesc : LocalExpr :=
    .and (M.microActiveExpr (.var 0) (.var 1))
      (M.askQuery.substAll stateE (.const 0) (.const false))
  let queryLenDesc : NatExpr := .mod (.var 0) qCapE
  let queryBitDesc : LocalExpr :=
    M.queryBit.substAll stateE idxE (.const false)
  let nextBusBitDesc : LocalExpr :=
    .ite (M.microActiveExpr ellE (.var 1))
      (.ite (.eq idxE (.const 0))
        (.not (.stateBit (.const 0)))
        (M.nextStateBit.substAll stateE (.sub idxE (.const 1)) .ansBit))
      (.stateBit idxE)
  let outputDesc : LocalExpr :=
    M.acceptProg.substAll stateE (.const 0) (.const false)
  let buildCircuit (n : Nat) : LayeredWidthCircuit (wb'.eval n) (stageB.eval n) :=
    let w' := wb'.eval n
    let wireLen := w' + 1 + n
    let mkC (evalFn : Word → Nat → Bool → Bool) : OracleCircuitW :=
      dnfCircuit wireLen (fun wire =>
        evalFn (wire.drop (w' + 1)) (natOfBits (wire.take w')) (wire.getD w' false))
    { initBus := 2 * M.initState
      layers := fun ℓ =>
        let qLen := ℓ.val % M.qLenCap.eval n
        { askGate := mkC (fun x bus _ => askDesc.eval x bus false ℓ.val)
          queryBits := List.ofFn (fun j : Fin qLen =>
            mkC (fun x bus _ => queryBitDesc.eval x bus false (Nat.pair ℓ.val j.val)))
          nextBusBits := fun i =>
            mkC (fun x bus ans => nextBusBitDesc.eval x bus ans (Nat.pair ℓ.val i.val))
          ask_oracleFree := dnfCircuit_maxOracleWidth _ _
          query_oracleFree := by
            intro c hc
            rw [List.mem_ofFn] at hc
            rcases hc with ⟨j, rfl⟩
            exact dnfCircuit_maxOracleWidth _ _
          next_oracleFree := fun _ => dnfCircuit_maxOracleWidth _ _ }
      outputGate := mkC (fun x bus _ => outputDesc.eval x bus false 0)
      output_oracleFree := dnfCircuit_maxOracleWidth _ _ }
  { stageBound := stageB
    constLayerDepth := 3
    circuit := buildCircuit
    depth_le := by
      intro n ℓ
      unfold WidthLayer.layerDepth
      dsimp only [buildCircuit]
      refine max_le (dnfCircuit_circuitDepth_le _ _) (max_le ?_ ?_)
      · apply circuitDepthList_le_of_forall
        intro c hc
        rw [List.mem_ofFn] at hc
        rcases hc with ⟨j, rfl⟩
        exact dnfCircuit_circuitDepth_le _ _
      · apply circuitDepthList_le_of_forall
        intro c hc
        rw [List.mem_ofFn] at hc
        rcases hc with ⟨i, rfl⟩
        exact dnfCircuit_circuitDepth_le _ _
    initBusDesc := 2 * M.initState
    queryLenDesc := queryLenDesc
    askDesc := askDesc
    queryBitDesc := queryBitDesc
    nextBusBitDesc := nextBusBitDesc
    outputDesc := outputDesc
    init_agree := fun _ => rfl
    ask_agree := by
      intro x ℓ bus hbus
      dsimp only [buildCircuit]
      obtain ⟨hlen, hnat, _, hdrop⟩ := layerWireWord_decode hbus false x
      rw [dnfCircuit_eval _ _ _ hlen, hnat, hdrop]
    query_agree := by
      intro x ℓ bus hbus
      dsimp only [buildCircuit, queryLenDesc, qCapE]
      obtain ⟨hlen, hnat, _, hdrop⟩ := layerWireWord_decode hbus false x
      have hql : (NatExpr.mod (.var 0) (.poly M.qLenCap .inLen)).eval x [] [ℓ.val, bus] =
          ℓ.val % M.qLenCap.eval x.length := by
        simp [NatExpr.eval]
      rw [hql]
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_ofFn]
        rw [dnfCircuit_eval _ _ _ hlen, hnat, hdrop]
    next_agree := by
      intro x ℓ bus ans i hbus
      dsimp only [buildCircuit]
      obtain ⟨hlen, hnat, hans, hdrop⟩ := layerWireWord_decode hbus ans x
      rw [dnfCircuit_eval _ _ _ hlen, hnat, hans, hdrop]
    output_agree := by
      intro x bus hbus
      dsimp only [buildCircuit]
      obtain ⟨hlen, hnat, _, hdrop⟩ := layerWireWord_decode hbus false x
      rw [dnfCircuit_eval _ _ _ hlen, hnat, hdrop] }

/-- Exact simulation theorem: `M.toAC0Width` evaluates identically to `M` on every `(A, x)`. -/
theorem LogSpaceOracleProg.toAC0Width_eval (M : LogSpaceOracleProg) (A : Lang) (x : Word) :
    ((M.toAC0Width).circuit x.length).eval A x = M.eval A x := by
  let F := M.toAC0Width
  let w := M.widthBound.eval x.length
  let w' := (M.widthBound.add (LogBound.const 1)).eval x.length
  have hw' : w' = w + 1 := by
    simp [w', w, LogBound.eval_add, LogBound.eval, LogBound.const]
  let P_S := M.widthBound.powPoly.eval x.length
  let Q := M.qLenCap.eval x.length
  let K := M.microStride.eval x.length
  have hK : K = P_S * Q := PolyBound.eval_mul M.widthBound.powPoly M.qLenCap x.length
  have hQpos : 0 < Q := by
    have h0 := M.queryLen_lt_qLenCap x (s := 0) (Nat.two_pow_pos w)
    dsimp only [Q]
    omega
  have hPSpos : 0 < P_S := by
    have h1 := M.widthBound.pow2_le_poly x.length
    have h2 : 0 < 2 ^ w := Nat.two_pow_pos w
    dsimp only [P_S, w] at *
    omega
  have hKpos : 0 < K := by rw [hK]; exact Nat.mul_pos hPSpos hQpos
  let D := M.stepBound.eval x.length
  have hStage : F.stageBound.eval x.length = D * K :=
    PolyBound.eval_mul M.stepBound M.microStride x.length
  -- Evaluate `microActiveExpr` directly.
  have hActive : ∀ (ℓ bus : Nat),
      (M.microActiveExpr (.var 0) (.var 1)).eval x bus false ℓ =
        (decide (bus % 2 = (ℓ / K) % 2) &&
         (decide (bus / 2 = (ℓ % K) / Q) &&
          decide (M.queryLen.eval x [] [0, bus / 2] = (ℓ % K) % Q))) := by
    intro ℓ bus
    unfold LogSpaceOracleProg.microActiveExpr
    simp only [LocalExpr.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ]
    rw [M.queryLen.eval_subst01 (.const 0) (.div (.var 1) (.const 2)) x [] [ℓ, bus] (by simp)]
    simp [NatExpr.eval, K, Q]
  -- Evaluate a single micro-layer `ℓ` on a bus `< 2 ^ w'`.
  have hLayer : ∀ (ℓ : Fin (F.stageBound.eval x.length)) (bus : Nat) (hbus : bus < 2 ^ w'),
      ((F.circuit x.length).layers ℓ).eval w' A x bus =
        if (bus % 2 = (ℓ.val / K) % 2) ∧ (bus / 2 = (ℓ.val % K) / Q) ∧
           (M.queryLen.eval x [] [0, bus / 2] = (ℓ.val % K) % Q) then
          2 * M.step A x (bus / 2) + (1 - bus % 2)
        else
          bus := by
    intro ℓ bus hbus
    unfold WidthLayer.eval
    dsimp only
    have hask := F.ask_agree x ℓ bus hbus
    have hqry := F.query_agree x ℓ bus hbus
    rw [hask, hqry]
    have hactVal : (M.microActiveExpr (.var 0) (.var 1)).eval x bus false ℓ.val =
        decide ((bus % 2 = (ℓ.val / K) % 2) ∧ (bus / 2 = (ℓ.val % K) / Q) ∧
          (M.queryLen.eval x [] [0, bus / 2] = (ℓ.val % K) % Q)) := by
      rw [hActive]
      by_cases h1 : bus % 2 = (ℓ.val / K) % 2 <;>
        by_cases h2 : bus / 2 = (ℓ.val % K) / Q <;>
        by_cases h3 : M.queryLen.eval x [] [0, bus / 2] = (ℓ.val % K) % Q <;>
        simp [h1, h2, h3]
    have hactPair : ∀ (i : Fin w'),
        (M.microActiveExpr (.unpairL (.var 0)) (.var 1)).eval x bus
          (if F.askDesc.eval x bus false ℓ.val = true then
            A (List.ofFn fun j : Fin (F.queryLenDesc.eval x [] [ℓ.val, bus]) =>
              F.queryBitDesc.eval x bus false (Nat.pair ℓ.val j.val))
          else false) (Nat.pair ℓ.val i.val) =
        decide ((bus % 2 = (ℓ.val / K) % 2) ∧ (bus / 2 = (ℓ.val % K) / Q) ∧
          (M.queryLen.eval x [] [0, bus / 2] = (ℓ.val % K) % Q)) := by
      intro i
      unfold LogSpaceOracleProg.microActiveExpr
      simp only [LocalExpr.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        Nat.unpair_pair]
      rw [M.queryLen.eval_subst01 (.const 0) (.div (.var 1) (.const 2)) x []
        [Nat.pair ℓ.val i.val, bus] (by simp)]
      simp only [NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, K, Q]
      by_cases h1 : bus % 2 = (ℓ.val / K) % 2 <;>
        by_cases h2 : bus / 2 = (ℓ.val % K) / Q <;>
        by_cases h3 : M.queryLen.eval x [] [0, bus / 2] = (ℓ.val % K) % Q <;>
        simp [h1, h2, h3]
    by_cases hcond : (bus % 2 = (ℓ.val / K) % 2) ∧ (bus / 2 = (ℓ.val % K) / Q) ∧
        (M.queryLen.eval x [] [0, bus / 2] = (ℓ.val % K) % Q)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      have hql : F.queryLenDesc.eval x [] [ℓ.val, bus] = M.queryLen.eval x [] [0, bus / 2] := by
        dsimp only [F, LogSpaceOracleProg.toAC0Width]
        simp only [NatExpr.eval, List.getD_cons_zero]
        have hmod : ℓ.val % M.qLenCap.eval x.length = (ℓ.val % K) % Q := by
          dsimp only [Q]
          rw [hK, Nat.mod_mul_left_mod]
        omega
      have hqEq : (List.ofFn fun j : Fin (F.queryLenDesc.eval x [] [ℓ.val, bus]) =>
            F.queryBitDesc.eval x bus false (Nat.pair ℓ.val j.val)) =
          M.buildQuery x (bus / 2) := by
        unfold LogSpaceOracleProg.buildQuery
        apply List.ext_getElem
        · simp [hql]
        · intro j hj1 hj2
          simp only [List.getElem_ofFn]
          dsimp only [F, LogSpaceOracleProg.toAC0Width]
          rw [LocalExpr.eval_substAll]
          simp [LocalExpr.eval, NatExpr.eval, Nat.unpair_pair]
      have haskEq : F.askDesc.eval x bus false ℓ.val = M.askQuery.eval x (bus / 2) false 0 := by
        dsimp only [F, LogSpaceOracleProg.toAC0Width]
        simp only [LocalExpr.eval]
        have hactT : (M.microActiveExpr (.var 0) (.var 1)).eval x bus false ℓ.val = true := by
          rw [hactVal]; exact decide_eq_true hcond
        rw [hactT, Bool.true_and, LocalExpr.eval_substAll]
        simp [LocalExpr.eval, NatExpr.eval]
      set ansVal := if M.askQuery.eval x (bus / 2) false 0 = true then
          A (M.buildQuery x (bus / 2)) else false
      have hansEq : (if F.askDesc.eval x bus false ℓ.val = true then
            A (List.ofFn fun j : Fin (F.queryLenDesc.eval x [] [ℓ.val, bus]) =>
              F.queryBitDesc.eval x bus false (Nat.pair ℓ.val j.val))
          else false) = ansVal := by
        rw [haskEq, hqEq]
      rw [hansEq]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [testBit_natOfBits]
      by_cases hk : k < w'
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk])]
        simp only [Option.getD_some, List.getElem_ofFn]
        rw [F.next_agree x ℓ bus ansVal ⟨k, hk⟩ hbus]
        have hactK : (M.microActiveExpr (.unpairL (.var 0)) (.var 1)).eval x bus ansVal
            (Nat.pair ℓ.val k) = true := by
          have := hactPair ⟨k, hk⟩
          rw [hansEq] at this
          rw [this]
          exact decide_eq_true hcond
        dsimp only [F, LogSpaceOracleProg.toAC0Width]
        simp only [LocalExpr.eval, hactK, ↓reduceIte, NatExpr.eval, List.getD_cons_zero,
          Nat.unpair_pair]
        cases k with
        | zero =>
          simp only [decide_true, ↓reduceIte, Nat.testBit_zero]
          have hmod2 : (2 * M.step A x (bus / 2) + (1 - bus % 2)) % 2 = 1 - bus % 2 := by omega
          rw [hmod2]
          rcases Nat.mod_two_eq_zero_or_one bus with h0 | h1
          · simp [h0]
          · simp [h1]
        | succ k' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
            Bool.false_eq_true, ↓reduceIte]
          rw [LocalExpr.eval_substAll]
          simp only [LocalExpr.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
            Nat.unpair_pair, Nat.add_sub_cancel]
          rw [Nat.testBit_succ]
          have hdiv2 : (2 * M.step A x (bus / 2) + (1 - bus % 2)) / 2 = M.step A x (bus / 2) := by
            omega
          rw [hdiv2]
          unfold LogSpaceOracleProg.step
          rw [testBit_natOfBits]
          have hk' : k' < w := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w, hk'])]
          simp [ansVal]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        simp only [Option.getD_none]
        symm
        apply Nat.testBit_eq_false_of_lt
        have hstepLt : M.step A x (bus / 2) < 2 ^ w := M.step_lt A x (bus / 2)
        have hbound : 2 * M.step A x (bus / 2) + (1 - bus % 2) < 2 ^ w' := by
          rw [hw', pow_succ]; omega
        exact lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [testBit_natOfBits]
      by_cases hk : k < w'
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk])]
        simp only [Option.getD_some, List.getElem_ofFn]
        rw [F.next_agree x ℓ bus _ ⟨k, hk⟩ hbus]
        have hactK := hactPair ⟨k, hk⟩
        have hactF : (M.microActiveExpr (.unpairL (.var 0)) (.var 1)).eval x bus
            (if F.askDesc.eval x bus false ℓ.val = true then
              A (List.ofFn fun j : Fin (F.queryLenDesc.eval x [] [ℓ.val, bus]) =>
                F.queryBitDesc.eval x bus false (Nat.pair ℓ.val j.val))
            else false) (Nat.pair ℓ.val k) = false := by
          rw [hactK]; exact decide_eq_false hcond
        change (if (M.microActiveExpr (.unpairL (.var 0)) (.var 1)).eval x bus
            (if F.askDesc.eval x bus false ℓ.val = true then
              A (List.ofFn fun j : Fin (F.queryLenDesc.eval x [] [ℓ.val, bus]) =>
                F.queryBitDesc.eval x bus false (Nat.pair ℓ.val j.val))
            else false) (Nat.pair ℓ.val k) = true then _ else
            bus.testBit ((Nat.unpair (Nat.pair ℓ.val k)).2)) = _
        rw [hactF, Nat.unpair_pair]
        rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        simp only [Option.getD_none]
        symm
        apply Nat.testBit_eq_false_of_lt
        exact lt_of_lt_of_le hbus (Nat.pow_le_pow_right (by omega) (by omega))
  -- Main induction across steps `t ≤ D`.
  have hStepInv : ∀ (t : Nat) (ht : t ≤ D),
      (F.circuit x.length).runBus A x (t * K) (by rw [hStage]; exact Nat.mul_le_mul_right K ht) =
        2 * M.runSteps A x t + t % 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.zero_mul, LayeredWidthCircuit.runBus, LogSpaceOracleProg.runSteps,
        Nat.zero_mod, Nat.add_zero]
      change (2 * M.initState) % 2 ^ w' = 2 * (M.initState % 2 ^ w)
      rw [hw', pow_succ, mul_comm (2 ^ w) 2, Nat.mul_mod_mul_left]
    | succ t ih =>
      intro ht
      set s₀ := M.runSteps A x t
      have hs₀ : s₀ < 2 ^ w := M.runSteps_lt A x t
      have hs₀PS : s₀ < P_S := lt_of_lt_of_le hs₀ (M.widthBound.pow2_le_poly x.length)
      set q₀ := M.queryLen.eval x [] [0, s₀]
      have hq₀ : q₀ < Q := M.queryLen_lt_qLenCap x hs₀
      set rStar := s₀ * Q + q₀
      have hrStar : rStar < K := by
        rw [hK]
        have : (s₀ + 1) * Q ≤ P_S * Q := Nat.mul_le_mul_right Q (by omega)
        dsimp only [rStar]
        nlinarith
      have hMicro : ∀ (r : Nat) (hr : r ≤ K),
          (F.circuit x.length).runBus A x (t * K + r)
              (by rw [hStage]; have : (t + 1) * K ≤ D * K := Nat.mul_le_mul_right K ht; nlinarith) =
            if r ≤ rStar then 2 * s₀ + t % 2 else 2 * M.step A x s₀ + (t + 1) % 2 := by
        intro r
        induction r with
        | zero =>
          intro _
          simp only [Nat.add_zero, Nat.zero_le, ↓reduceIte]
          exact ih (Nat.le_of_succ_le ht)
        | succ r ihr =>
          intro hr
          let ℓVal := t * K + r
          have hℓLt : ℓVal < F.stageBound.eval x.length := by
            rw [hStage]
            have : (t + 1) * K ≤ D * K := Nat.mul_le_mul_right K ht
            dsimp only [ℓVal]
            nlinarith
          have hdivK : ℓVal / K = t := by
            dsimp only [ℓVal]
            have h1 : (t * K + r) / K = t + r / K := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hKpos, Nat.add_comm]
            have h2 : r / K = 0 := Nat.div_eq_of_lt (by omega)
            omega
          have hmodK : ℓVal % K = r := by
            dsimp only [ℓVal]
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hprev := ihr (Nat.le_of_succ_le hr)
          have hbusLt : (F.circuit x.length).runBus A x ℓVal (Nat.le_of_succ_le hℓLt) < 2 ^ w' :=
            (F.circuit x.length).runBus_lt A x ℓVal (Nat.le_of_succ_le hℓLt)
          change ((F.circuit x.length).layers ⟨ℓVal, hℓLt⟩).eval w' A x
            ((F.circuit x.length).runBus A x ℓVal (Nat.le_of_succ_le hℓLt)) = _
          rw [hLayer ⟨ℓVal, hℓLt⟩ _ hbusLt, hprev, hdivK, hmodK]
          by_cases hlt : r < rStar
          · have h1 : r ≤ rStar := Nat.le_of_lt hlt
            have h2 : r + 1 ≤ rStar := hlt
            simp only [h1, h2, ↓reduceIte]
            have hdiv2 : (2 * s₀ + t % 2) / 2 = s₀ := by omega
            have hneq : ¬ (s₀ = r / Q ∧ q₀ = r % Q) := by
              intro ⟨hs, hq⟩
              have hrecon : r = Q * (r / Q) + r % Q := (Nat.div_add_mod r Q).symm
              dsimp only [rStar] at hlt
              nlinarith
            have hcondF : ¬ ((2 * s₀ + t % 2) % 2 = t % 2 ∧
                (2 * s₀ + t % 2) / 2 = r / Q ∧
                M.queryLen.eval x [] [0, (2 * s₀ + t % 2) / 2] = r % Q) := by
              rw [hdiv2]
              intro ⟨_, hs, hq⟩
              exact hneq ⟨hs, hq⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false hcondF)]
          · by_cases heq : r = rStar
            · subst heq
              have h1 : rStar ≤ rStar := le_rfl
              have h2 : ¬ (rStar + 1 ≤ rStar) := by omega
              simp only [h1, h2, ↓reduceIte]
              have hdiv2 : (2 * s₀ + t % 2) / 2 = s₀ := by omega
              have hmod2 : (2 * s₀ + t % 2) % 2 = t % 2 := by omega
              have hrDiv : rStar / Q = s₀ := by
                dsimp only [rStar]
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQpos, Nat.div_eq_of_lt hq₀,
                  Nat.zero_add]
              have hrMod : rStar % Q = q₀ := by
                dsimp only [rStar]
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq₀]
              have hcondT : (2 * s₀ + t % 2) % 2 = t % 2 ∧
                  (2 * s₀ + t % 2) / 2 = rStar / Q ∧
                  M.queryLen.eval x [] [0, (2 * s₀ + t % 2) / 2] = rStar % Q :=
                ⟨hmod2, by rw [hdiv2, hrDiv], by rw [hdiv2, hrMod]⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true hcondT), hdiv2, hmod2]
              have hflip : 1 - t % 2 = (t + 1) % 2 := by omega
              rw [hflip]
            · have h1 : ¬ (r ≤ rStar) := by omega
              have h2 : ¬ (r + 1 ≤ rStar) := by omega
              simp only [h1, h2, ↓reduceIte]
              have hphaseNe : (2 * M.step A x s₀ + (t + 1) % 2) % 2 ≠ t % 2 := by omega
              have hcondF : ¬ ((2 * M.step A x s₀ + (t + 1) % 2) % 2 = t % 2 ∧
                  (2 * M.step A x s₀ + (t + 1) % 2) / 2 = r / Q ∧
                  M.queryLen.eval x [] [0, (2 * M.step A x s₀ + (t + 1) % 2) / 2] = r % Q) :=
                fun h => hphaseNe h.1
              rw [ite_eq_right_of_eq_false _ _ (eq_false hcondF)]
      have hDone := hMicro K le_rfl
      have hNotLe : ¬ (K ≤ rStar) := by omega
      simp only [hNotLe, ↓reduceIte] at hDone
      have hEqIdx : (t + 1) * K = t * K + K := by ring
      have hRunEq : ∀ (a b : Nat) (ha : a ≤ F.stageBound.eval x.length)
          (hb : b ≤ F.stageBound.eval x.length),
          a = b → (F.circuit x.length).runBus A x a ha = (F.circuit x.length).runBus A x b hb := by
        intro a b ha hb hab; subst hab; rfl
      have htkLe : t * K + K ≤ F.stageBound.eval x.length := by
        rw [hStage]; have : (t + 1) * K ≤ D * K := Nat.mul_le_mul_right K ht; nlinarith
      rw [hRunEq _ _ _ htkLe hEqIdx, hDone]
      rfl
  unfold LayeredWidthCircuit.eval LogSpaceOracleProg.eval
  have hFinalBus : (F.circuit x.length).runBus A x (F.stageBound.eval x.length) le_rfl =
      2 * M.runSteps A x D + D % 2 := by
    have hRunEq : ∀ (a b : Nat) (ha : a ≤ F.stageBound.eval x.length)
        (hb : b ≤ F.stageBound.eval x.length),
        a = b → (F.circuit x.length).runBus A x a ha = (F.circuit x.length).runBus A x b hb := by
      intro a b ha hb hab; subst hab; rfl
    rw [hRunEq _ _ le_rfl (by rw [hStage]) hStage]
    exact hStepInv D le_rfl
  have hbusLt : (F.circuit x.length).runBus A x (F.stageBound.eval x.length) le_rfl < 2 ^ w' :=
    (F.circuit x.length).runBus_lt A x (F.stageBound.eval x.length) le_rfl
  rw [F.output_agree x _ hbusLt, hFinalBus]
  dsimp only [F, LogSpaceOracleProg.toAC0Width]
  rw [LocalExpr.eval_substAll]
  simp only [NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ]
  have hdiv : (2 * M.runSteps A x D + D % 2) / 2 = M.runSteps A x D := by omega
  rw [hdiv]
  rfl

/-- Inclusion 1: `L_{RST}^A ⊆ AC^0(A)_{O(log n)}`. -/
theorem inLRST_subset_inAC0LogWidth {A L : Lang} (hL : InLRST A L) : InAC0LogWidth A L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨M.widthBound.add (LogBound.const 1), M.toAC0Width, fun x => ?_⟩
  rw [M.toAC0Width_eval A x, hM x]

/-- Inclusion 2: `AC^0(A)_{O(log n)} ⊆ NC^1(A)_{O(log n)}`. -/
theorem inAC0LogWidth_subset_inNC1LogWidth {A L : Lang} (hL : InAC0LogWidth A L) :
    InNC1LogWidth A L := by
  rcases hL with ⟨wb, F, hF⟩
  refine ⟨wb, {
    stageBound := F.stageBound
    logLayerDepth := LogBound.const F.constLayerDepth
    circuit := F.circuit
    depth_le := fun n ℓ => by
      simpa [LogBound.eval, LogBound.const] using F.depth_le n ℓ
    initBusDesc := F.initBusDesc
    queryLenDesc := F.queryLenDesc
    askDesc := F.askDesc
    queryBitDesc := F.queryBitDesc
    nextBusBitDesc := F.nextBusBitDesc
    outputDesc := F.outputDesc
    init_agree := F.init_agree
    ask_agree := F.ask_agree
    query_agree := F.query_agree
    next_agree := F.next_agree
    output_agree := F.output_agree }, hF⟩

/-- Concrete `LogSpaceOracleProg` simulating a uniform `O(log n)`-width `NC^1` oracle circuit
family `F : NC1Width wb.eval` on a work tape storing `(stage ℓ + 1, bus)` in `O(log n)` bits.
Step `0` initializes `bus := F.initBusDesc % 2 ^ w` and sets `ℓ := 1`; each subsequent step
`t + 1` (`t < stageBound.eval n`) simulates layer `t` of `F.circuit n`. -/
def NC1Width.toLogSpaceOracleProg {wb : LogBound} (F : NC1Width wb.eval) : LogSpaceOracleProg :=
  let kBound : LogBound := wb.powPoly.logUpper
  let dBound : LogBound := (F.stageBound.add (PolyBound.const 2)).logUpper
  let kExpr : NatExpr := .log2 (.poly wb.powPoly .inLen)
  let bExpr : NatExpr := .pow2Log (.poly wb.powPoly .inLen)
  let busExpr : NatExpr := .mod (.var 1) bExpr
  let cntExpr : NatExpr := .div (.var 1) bExpr
  let ellExpr : NatExpr := .sub cntExpr (.const 1)
  let wExpr : NatExpr := .logBound wb .inLen
  { widthBound := kBound.add dBound
    stepBound := F.stageBound.add (PolyBound.const 1)
    initState := 0
    queryLen := F.queryLenDesc.subst01 ellExpr busExpr
    askQuery :=
      .ite (.and (.le (.const 1) cntExpr) (.le cntExpr (.poly F.stageBound .inLen)))
        (F.askDesc.substAll busExpr ellExpr (.const false))
        (.const false)
    queryBit :=
      F.queryBitDesc.substStatePair busExpr ellExpr (.var 0) (.const false)
    nextStateBit :=
      .ite (.eq cntExpr (.const 0))
        (.ite (.le (.add (.var 0) (.const 1)) wExpr)
          (.testBit (.const F.initBusDesc) (.var 0))
          (.ite (.eq (.var 0) kExpr) (.const true) (.const false)))
        (.ite (.le cntExpr (.poly F.stageBound .inLen))
          (.ite (.le (.add (.var 0) (.const 1)) wExpr)
            (F.nextBusBitDesc.substStatePair busExpr ellExpr (.var 0) .ansBit)
            (.ite (.le (.add (.var 0) (.const 1)) kExpr)
              (.const false)
              (.testBit (.add cntExpr (.const 1)) (.sub (.var 0) kExpr))))
          (.stateBit (.var 0)))
    acceptProg := F.outputDesc.substAll busExpr (.const 0) (.const false) }

/-- Exact simulation theorem: `F.toLogSpaceOracleProg` evaluates identically to `F.circuit`. -/
theorem NC1Width.toLogSpaceOracleProg_eval {wb : LogBound} (F : NC1Width wb.eval)
    (A : Lang) (x : Word) :
    F.toLogSpaceOracleProg.eval A x = (F.circuit x.length).eval A x := by
  let M := F.toLogSpaceOracleProg
  let w := wb.eval x.length
  let k := Nat.log 2 (wb.powPoly.eval x.length)
  let B := 2 ^ k
  let kCap := wb.powPoly.logUpper.eval x.length
  let dCap := (F.stageBound.add (PolyBound.const 2)).logUpper.eval x.length
  let D := F.stageBound.eval x.length
  let W := M.widthBound.eval x.length
  have hW : W = kCap + dCap := LogBound.eval_add wb.powPoly.logUpper _ x.length
  have hpow : 2 ^ w ≤ wb.powPoly.eval x.length := wb.pow2_le_poly x.length
  have hwk : w ≤ k := Nat.le_log_of_pow_le (by omega) hpow
  have hkCap : k < kCap := by
    have h1 := wb.powPoly.log2_eval_succ_le x.length
    have hmono : Nat.log 2 (wb.powPoly.eval x.length) ≤
        Nat.log 2 (wb.powPoly.eval x.length + 1) :=
      Nat.log_mono_right (Nat.le_succ _)
    dsimp only [k, kCap]
    omega
  have hdCap : D + 2 < 2 ^ dCap := by
    have hadd := PolyBound.le_add_eval F.stageBound (PolyBound.const 2) x.length
    simp only [PolyBound.eval_const] at hadd
    have h1 := (F.stageBound.add (PolyBound.const 2)).log2_eval_succ_le x.length
    have h2 : (F.stageBound.add (PolyBound.const 2)).eval x.length + 1 <
        2 ^ (Nat.log 2 ((F.stageBound.add (PolyBound.const 2)).eval x.length + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) _
    have h3 : 2 ^ (Nat.log 2 ((F.stageBound.add (PolyBound.const 2)).eval x.length + 1) + 1) ≤
        2 ^ dCap := Nat.pow_le_pow_right (by omega) h1
    dsimp only [D]
    omega
  have hBpos : 0 < B := Nat.two_pow_pos k
  have hPowWLeB : 2 ^ w ≤ B := Nat.pow_le_pow_right (by omega) hwk
  have hBitPack : ∀ (bus cnt j : Nat), bus < 2 ^ w →
      (bus + cnt * B).testBit j =
        if j < w then bus.testBit j
        else if j < k then false
        else cnt.testBit (j - k) := by
    intro bus cnt j hbus
    have hbusB : bus < B := lt_of_lt_of_le hbus hPowWLeB
    have hsplit : (bus + cnt * B).testBit j =
        if j < k then bus.testBit j else cnt.testBit (j - k) := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, B]
      by_cases hjk : j < k
      · simp only [hjk, ↓reduceIte]
        have hdecomp : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
          have : k = j + (1 + (k - j - 1)) := by omega
          conv_lhs => rw [this, pow_add, pow_add, pow_one]
        have hdiv : (bus + cnt * 2 ^ k) / 2 ^ j =
            bus / 2 ^ j + cnt * (2 * 2 ^ (k - j - 1)) := by
          rw [hdecomp, ← mul_assoc, mul_comm cnt (2 ^ j), mul_assoc,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
        rw [hdiv]
        have hmod : (bus / 2 ^ j + cnt * (2 * 2 ^ (k - j - 1))) % 2 = (bus / 2 ^ j) % 2 := by
          have : cnt * (2 * 2 ^ (k - j - 1)) = 2 * (cnt * 2 ^ (k - j - 1)) := by ring
          rw [this, Nat.add_mul_mod_self_left]
        rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
      · simp only [hjk, ↓reduceIte]
        have hdecomp : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hdecomp, ← Nat.div_div_eq_div_mul]
        have hdiv : (bus + cnt * 2 ^ k) / 2 ^ k = cnt := by
          rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hbusB, Nat.zero_add]
        rw [hdiv]
    rw [hsplit]
    by_cases hjw : j < w
    · have hjk : j < k := lt_of_lt_of_le hjw hwk
      simp [hjw, hjk]
    · by_cases hjk : j < k
      · simp only [hjw, hjk, ↓reduceIte]
        exact Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hbus (Nat.pow_le_pow_right (by omega) (by omega)))
      · simp [hjw, hjk]
  have hStep0 : M.runSteps A x 1 = (F.circuit x.length).runBus A x 0 (Nat.zero_le D) + 1 * B := by
    change M.step A x (M.initState % 2 ^ W) = _
    have h0mod : M.initState % 2 ^ W = 0 := by simp [M, NC1Width.toLogSpaceOracleProg]
    rw [h0mod]
    unfold LogSpaceOracleProg.step
    have hinitLt : (F.circuit x.length).runBus A x 0 (Nat.zero_le D) < 2 ^ w :=
      (F.circuit x.length).runBus_lt A x 0 (Nat.zero_le D)
    have hinitEq : (F.circuit x.length).runBus A x 0 (Nat.zero_le D) = F.initBusDesc % 2 ^ w := by
      simp [LayeredWidthCircuit.runBus, F.init_agree x.length, w]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_natOfBits, hBitPack _ 1 j hinitLt]
    by_cases hjW : j < W
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [W, hjW])]
      simp only [Option.getD_some, List.getElem_ofFn]
      dsimp only [M, NC1Width.toLogSpaceOracleProg]
      simp only [LocalExpr.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        Nat.zero_div, decide_true, ↓reduceIte]
      by_cases hjw : j < w
      · have hle : j + 1 ≤ w := hjw
        simp only [w, hle, decide_true, ↓reduceIte, hjw, hinitEq, Nat.testBit_mod_two_pow,
          Bool.true_and]
      · have hnle : ¬ (j + 1 ≤ w) := by omega
        simp only [w, hnle, decide_false, Bool.false_eq_true, ↓reduceIte, hjw]
        by_cases hjk : j = k
        · subst hjk
          simp [k]
        · by_cases hlt : j < k
          · simp [k, hjk, hlt]
          · simp only [k, hjk, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            symm
            apply Nat.testBit_eq_false_of_lt
            have hge : 1 ≤ j - k := by omega
            have h2 : 2 ≤ 2 ^ (j - k) := by
              calc 2 = 2 ^ 1 := by simp
                _ ≤ 2 ^ (j - k) := Nat.pow_le_pow_right (by omega) hge
            dsimp only [k] at h2
            omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      simp only [Option.getD_none]
      have hjw : ¬ (j < w) := by omega
      have hjk : ¬ (j < k) := by omega
      simp only [hjw, hjk, ↓reduceIte]
      symm
      apply Nat.testBit_eq_false_of_lt
      have hge : 1 ≤ j - k := by omega
      have h2 : 2 ≤ 2 ^ (j - k) := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (j - k) := Nat.pow_le_pow_right (by omega) hge
      omega
  have hStageInv : ∀ (t : Nat) (ht : t ≤ D),
      M.runSteps A x (t + 1) = (F.circuit x.length).runBus A x t ht + (t + 1) * B := by
    intro t
    induction t with
    | zero => intro _; exact hStep0
    | succ t ih =>
      intro ht
      have hprev := ih (Nat.le_of_succ_le ht)
      set sPrev := (F.circuit x.length).runBus A x t (Nat.le_of_succ_le ht)
      have hsPrevLt : sPrev < 2 ^ w := (F.circuit x.length).runBus_lt A x t (Nat.le_of_succ_le ht)
      have hsPrevB : sPrev < B := lt_of_lt_of_le hsPrevLt hPowWLeB
      set st := sPrev + (t + 1) * B
      have hstMod : st % B = sPrev := by
        dsimp only [st]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsPrevB]
      have hstDiv : st / B = t + 1 := by
        dsimp only [st]
        rw [Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hsPrevB, Nat.zero_add]
      have hNextLt : (F.circuit x.length).runBus A x (t + 1) ht < 2 ^ w :=
        (F.circuit x.length).runBus_lt A x (t + 1) ht
      change M.step A x (M.runSteps A x (t + 1)) = _
      rw [hprev]
      unfold LogSpaceOracleProg.step
      have haskM : M.askQuery.eval x st false 0 =
          ((F.circuit x.length).layers ⟨t, ht⟩).askGate.eval (fun _ => false)
            (layerWireWord w sPrev false x) := by
        dsimp only [M, NC1Width.toLogSpaceOracleProg]
        simp only [LocalExpr.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ]
        change (if (decide (1 ≤ st / B) && decide (st / B ≤ D)) = true then
            (F.askDesc.substAll _ _ _).eval x st false 0 else false) = _
        have h1le : 1 ≤ t + 1 := Nat.succ_pos t
        simp only [hstDiv, h1le, decide_true, Bool.true_and, ht, ↓reduceIte]
        rw [LocalExpr.eval_substAll]
        simp only [NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, LocalExpr.eval]
        change F.askDesc.eval x (st % B) false (st / B - 1) = _
        rw [hstMod, hstDiv, Nat.add_sub_cancel]
        exact (F.ask_agree x ⟨t, ht⟩ sPrev hsPrevLt).symm
      have hqryM : M.buildQuery x st =
          ((F.circuit x.length).layers ⟨t, ht⟩).queryBits.map
            (fun c => c.eval (fun _ => false) (layerWireWord w sPrev false x)) := by
        rw [F.query_agree x ⟨t, ht⟩ sPrev hsPrevLt]
        unfold LogSpaceOracleProg.buildQuery
        have hql : M.queryLen.eval x [] [0, st] = F.queryLenDesc.eval x [] [t, sPrev] := by
          dsimp only [M, NC1Width.toLogSpaceOracleProg]
          rw [F.queryLenDesc.eval_subst01 _ _ x [] [0, st] (by simp)]
          simp only [NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ]
          change F.queryLenDesc.eval x [] [st / B - 1, st % B] = _
          rw [hstDiv, hstMod, Nat.add_sub_cancel]
        apply List.ext_getElem
        · simp [hql]
        · intro j hj1 hj2
          simp only [List.getElem_ofFn]
          dsimp only [M, NC1Width.toLogSpaceOracleProg]
          rw [F.queryBitDesc.eval_substStatePair]
          simp only [NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, LocalExpr.eval]
          change F.queryBitDesc.eval x (st % B) false (Nat.pair (st / B - 1) j) = _
          rw [hstDiv, hstMod, Nat.add_sub_cancel]
      set ansVal := if ((F.circuit x.length).layers ⟨t, ht⟩).askGate.eval (fun _ => false)
          (layerWireWord w sPrev false x) = true then
          A (((F.circuit x.length).layers ⟨t, ht⟩).queryBits.map
            (fun c => c.eval (fun _ => false) (layerWireWord w sPrev false x)))
        else false
      have hansEq : (if M.askQuery.eval x st false 0 = true then A (M.buildQuery x st) else false) =
          ansVal := by
        rw [haskM, hqryM]
      rw [hansEq]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_natOfBits, hBitPack _ (t + 2) j hNextLt]
      by_cases hjW : j < W
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [W, hjW])]
        simp only [Option.getD_some, List.getElem_ofFn]
        dsimp only [M, NC1Width.toLogSpaceOracleProg]
        have hcntNe0 : ¬ (t + 1 = 0) := by omega
        have hcntLeD : t + 1 ≤ D := ht
        change (if decide (st / B = 0) = true then _
          else if decide (st / B ≤ D) = true then
            if decide (j + 1 ≤ w) = true then
              (F.nextBusBitDesc.substStatePair _ _ _ _).eval x st ansVal j
            else if decide (j + 1 ≤ k) = true then false
            else (st / B + 1).testBit (j - k)
          else st.testBit j) = _
        simp only [hstDiv, hcntNe0, decide_false, Bool.false_eq_true, ↓reduceIte, hcntLeD,
          decide_true]
        by_cases hjw : j < w
        · have hle : j + 1 ≤ w := hjw
          simp only [hle, decide_true, ↓reduceIte, hjw]
          rw [F.nextBusBitDesc.eval_substStatePair]
          simp only [NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, LocalExpr.eval]
          change F.nextBusBitDesc.eval x (st % B) ansVal (Nat.pair (st / B - 1) j) = _
          rw [hstMod, hstDiv, Nat.add_sub_cancel]
          rw [← F.next_agree x ⟨t, ht⟩ sPrev ansVal ⟨j, hjw⟩ hsPrevLt]
          change _ = (((F.circuit x.length).layers ⟨t, ht⟩).eval w A x sPrev).testBit j
          unfold WidthLayer.eval
          dsimp only
          rw [testBit_natOfBits, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [hjw])]
          simp [ansVal, w]
        · have hnle : ¬ (j + 1 ≤ w) := by omega
          simp only [hnle, decide_false, Bool.false_eq_true, ↓reduceIte, hjw]
          by_cases hjk : j < k
          · have hlek : j + 1 ≤ k := hjk
            simp [hlek, hjk]
          · have hnlek : ¬ (j + 1 ≤ k) := by omega
            simp [hnlek, hjk]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        simp only [Option.getD_none]
        have hjw : ¬ (j < w) := by omega
        have hjk : ¬ (j < k) := by omega
        simp only [hjw, hjk, ↓reduceIte]
        symm
        apply Nat.testBit_eq_false_of_lt
        have hdLe : dCap ≤ j - k := by omega
        exact lt_of_lt_of_le (by omega : t + 2 < 2 ^ dCap)
          (Nat.pow_le_pow_right (by omega) hdLe)
  have hStall : ∀ (m : Nat), D + 1 ≤ m →
      M.runSteps A x m = (F.circuit x.length).runBus A x D le_rfl + (D + 1) * B := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction r with
    | zero => simpa using hStageInv D le_rfl
    | succ r ihr =>
      have hprev := ihr (by omega)
      set sF := (F.circuit x.length).runBus A x D le_rfl
      have hsFLt : sF < 2 ^ w := (F.circuit x.length).runBus_lt A x D le_rfl
      have hsFB : sF < B := lt_of_lt_of_le hsFLt hPowWLeB
      set st := sF + (D + 1) * B
      have hstDiv : st / B = D + 1 := by
        dsimp only [st]
        rw [Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hsFB, Nat.zero_add]
      have hstLtW : st < 2 ^ W := by
        have h1 : st < (D + 2) * B := by dsimp only [st]; nlinarith
        have h2 : (D + 2) * B < 2 ^ dCap * 2 ^ k := Nat.mul_lt_mul_of_pos_right hdCap hBpos
        have h3 : 2 ^ dCap * 2 ^ k = 2 ^ (k + dCap) := by rw [← pow_add, add_comm]
        have h4 : 2 ^ (k + dCap) ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      change M.step A x (M.runSteps A x (D + 1 + r)) = st
      rw [hprev]
      unfold LogSpaceOracleProg.step
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_natOfBits]
      by_cases hjW : j < W
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [W, hjW])]
        simp only [Option.getD_some, List.getElem_ofFn]
        dsimp only [M, NC1Width.toLogSpaceOracleProg]
        have hne0 : ¬ (D + 1 = 0) := by omega
        have hnleD : ¬ (D + 1 ≤ D) := by omega
        change (if decide (st / B = 0) = true then _
          else if decide (st / B ≤ D) = true then _ else st.testBit j) = _
        simp [hstDiv, hnleD]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        simp only [Option.getD_none]
        symm
        exact Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hstLtW (Nat.pow_le_pow_right (by omega) (by omega)))
  have hStepGe : D + 1 ≤ M.stepBound.eval x.length := by
    dsimp only [M, NC1Width.toLogSpaceOracleProg, D]
    simpa using PolyBound.le_add_eval F.stageBound (PolyBound.const 1) x.length
  unfold LogSpaceOracleProg.eval LayeredWidthCircuit.eval
  rw [hStall (M.stepBound.eval x.length) hStepGe]
  set sF := (F.circuit x.length).runBus A x D le_rfl
  have hsFLt : sF < 2 ^ w := (F.circuit x.length).runBus_lt A x D le_rfl
  have hsFB : sF < B := lt_of_lt_of_le hsFLt hPowWLeB
  have hmodF : (sF + (D + 1) * B) % B = sF := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsFB]
  dsimp only [M, NC1Width.toLogSpaceOracleProg]
  rw [LocalExpr.eval_substAll]
  simp only [NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, LocalExpr.eval]
  change F.outputDesc.eval x ((sF + (D + 1) * B) % B) false 0 = _
  rw [hmodF]
  exact (F.output_agree x sF hsFLt).symm

/-- Inclusion 3: `NC^1(A)_{O(log n)} ⊆ L_{RST}^A`. -/
theorem inNC1LogWidth_subset_inLRST {A L : Lang} (hL : InNC1LogWidth A L) : InLRST A L := by
  rcases hL with ⟨wb, F, hF⟩
  refine ⟨F.toLogSpaceOracleProg, fun x => ?_⟩
  rw [F.toLogSpaceOracleProg_eval A x, hF x]

/-- **Flagship Theorem 1 (Allender–Wilson 1990):**
Width-bounded `O(log n)` uniform oracle circuits (`AC^0` and `NC^1`) are structurally equivalent to
Ruzzo–Simon–Tompa deterministic logspace oracle reductions `L_{RST}^A`. -/
theorem aw90_width_bounded_red_equiv_rst (A L : Lang) :
    (InLRST A L ↔ InAC0LogWidth A L) ∧ (InAC0LogWidth A L ↔ InNC1LogWidth A L) := by
  refine ⟨⟨inLRST_subset_inAC0LogWidth, fun h =>
      inNC1LogWidth_subset_inLRST (inAC0LogWidth_subset_inNC1LogWidth h)⟩,
    ⟨inAC0LogWidth_subset_inNC1LogWidth, fun h =>
      inLRST_subset_inAC0LogWidth (inNC1LogWidth_subset_inLRST h)⟩⟩

/-! ## Section 3: Flagship Theorem 2 — Binary Search Over Complexity Classes (`Θ_2^P`) -/

/-- Allender–Wilson width-bounded, constant-oracle-depth parallel query reduction: a concrete
parallel oracle program whose candidate query sweep is indexed by `O(log n)` width bits
(`numQueries.eval n ≤ 2 ^ indexWidth.eval n`). -/
structure WidthDepthOracleRed where
  -- Logarithmic index-width bound `w(n) = O(log n)` for the parallel query sweep.
  indexWidth : LogBound
  -- Concrete depth-1 parallel oracle program over the `≤ 2 ^ w(n)` indexed queries.
  prog : ParOracleWordProg
  -- Certificate that the parallel query sweep fits within the `O(log n)` index width.
  queries_le_pow : ∀ n : Nat, prog.numQueries.eval n ≤ 2 ^ indexWidth.eval n

/-- Language class decided by width-bounded, constant-oracle-depth reductions to oracle `A`. -/
def InWidthDepthRed (A : Lang) (L : Lang) : Prop :=
  ∃ R : WidthDepthOracleRed, ∀ x : Word, R.prog.eval A x = L x

/-- Language class decided by width-bounded, constant-oracle-depth reductions to an `NP` oracle. -/
def InWidthDepthRedNP (L : Lang) : Prop :=
  ∃ A : Lang, InNP A ∧ InWidthDepthRed A L

/-- Width-bounded depth-1 parallel oracle reductions coincide with `P_{||}^A` for every oracle. -/
theorem inWidthDepthRed_iff_inPParWith (A L : Lang) :
    InWidthDepthRed A L ↔ InPParWith A L := by
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨R.prog, hR⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨{
      indexWidth := Q.numQueries.logUpper
      prog := Q
      queries_le_pow := fun n => by
        have h1 := Q.numQueries.log2_eval_succ_le n
        have h2 : Q.numQueries.eval n + 1 <
            2 ^ (Nat.log 2 (Q.numQueries.eval n + 1) + 1) :=
          Nat.lt_pow_succ_log_self (by omega) _
        have h3 : 2 ^ (Nat.log 2 (Q.numQueries.eval n + 1) + 1) ≤
            2 ^ Q.numQueries.logUpper.eval n :=
          Nat.pow_le_pow_right (by omega) h1
        omega }, hQ⟩

/-- Width-bounded depth-1 oracle reductions to `NP` coincide with `P_{||}^{NP}`. -/
theorem inWidthDepthRedNP_iff_inPParNP (L : Lang) :
    InWidthDepthRedNP L ↔ InPParNP L := by
  constructor
  · rintro ⟨A, hA, hR⟩
    exact ⟨A, hA, (inWidthDepthRed_iff_inPParWith A L).mp hR⟩
  · rintro ⟨A, hA, hQ⟩
    exact ⟨A, hA, (inWidthDepthRed_iff_inPParWith A L).mpr hQ⟩

/-- Tree-query `NP` oracle associated with an adaptive oracle program `P` and oracle `A`:
decides `A (P.makeQuery x hist hist.length)` on `pairWord x hist`. -/
def treeOracle (A : Lang) (P : OracleWordProg) : Lang :=
  fun z =>
    let p := unpairWord z
    A (P.makeQuery p.1 p.2 p.2.length)

/-- `treeOracle A P` evaluates cleanly on `pairWord x hist`. -/
@[simp] theorem treeOracle_pairWord (A : Lang) (P : OracleWordProg) (x hist : Word) :
    treeOracle A P (pairWord x hist) = A (P.makeQuery x hist hist.length) := by
  simp [treeOracle, unpairWord_pairWord]

/-- Polynomial upper bound on `(P.makeQuery x hist hist.length).length` in terms of `z.length`
when `(x, hist) = unpairWord z`. -/
def OracleWordProg.treeQueryCap (P : OracleWordProg) : PolyBound :=
  P.queryLen.valBound.comp PolyBound.idPlusOne

/-- `(P.makeQuery (unpairWord z).1 (unpairWord z).2 (unpairWord z).2.length).length` is bounded
by `P.treeQueryCap.eval z.length`. -/
theorem OracleWordProg.treeQuery_length_le (P : OracleWordProg) (z : Word) :
    (P.makeQuery (unpairWord z).1 (unpairWord z).2 (unpairWord z).2.length).length ≤
      P.treeQueryCap.eval z.length := by
  unfold OracleWordProg.makeQuery OracleWordProg.treeQueryCap
  simp only [List.length_ofFn]
  set p := unpairWord z
  have hlen1 : p.1.length ≤ z.length := by
    dsimp only [p, unpairWord]
    simp only [List.length_take, List.length_drop]
    omega
  have hlen2 : p.2.length ≤ z.length := by
    dsimp only [p, unpairWord]
    simp only [List.length_drop]
    omega
  have hctx : ctxSize p.1 p.2 [p.2.length] ≤ PolyBound.idPlusOne.eval z.length := by
    unfold ctxSize
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_max, PolyBound.eval_idPlusOne]
    omega
  exact le_trans (P.queryLen.eval_le_valBound p.1 p.2 [p.2.length])
    (le_trans (P.queryLen.valBound.eval_mono hctx) (P.queryLen.valBound.eval_comp_le _ _))

/-- If `A ∈ NP`, then `treeOracle A P ∈ NP`. -/
theorem treeOracle_inNP {A : Lang} (hA : InNP A) (P : OracleWordProg) :
    InNP (treeOracle A P) := by
  rcases hA with ⟨vA, wbA, hvA⟩
  let wbTree : PolyBound := wbA.comp P.treeQueryCap
  let lenX : NatExpr := .firstFalseIn (.const 0)
  let histOff : NatExpr := .add (.mul (.const 2) lenX) (.const 1)
  let histLen : NatExpr := .sub .inLen histOff
  let qCapE : NatExpr := .poly P.treeQueryCap .inLen
  -- Given `(z, W, [qLen])`, check `qLen = P.queryLen.eval p.1 p.2 [p.2.length]`.
  let checkQLen : WordProg :=
    .buildWit .inLen (.inBit (.var 0))
      (.subSlice (.add lenX (.const 1)) lenX histOff histLen
        (.letNat .witLen
          (.eq (.var 1) (P.queryLen.clipEnv 1))))
  -- Given `(z, W, [j, qLen])`, compute bit `j` of `P.makeQuery p.1 p.2 p.2.length`.
  let bitOfQ : WordProg :=
    .buildWit .inLen (.inBit (.var 0))
      (.subSlice (.add lenX (.const 1)) lenX histOff histLen
        (.letNat .witLen
          (.letNat (.var 1) (P.queryBit.clipEnv 2))))
  -- Given `(z, W, [qLen])`, pack `y = q ++ W.take (wbA.eval qLen)`, then split and run `vA`.
  let runOnQ : WordProg :=
    .buildWit (.add (.var 0) (.poly wbA (.var 0)))
      (.ite (.le (.add (.var 0) (.const 1)) (.var 1))
        bitOfQ
        (.witBit (.sub (.var 0) (.var 1))))
      (.swapWords
        (.buildWit (.sub .inLen (.var 0))
          (.inBit (.add (.var 1) (.var 0)))
          (.subSlice (.const 0) (.var 0) (.const 0) .witLen (.withEnv0 vA))))
  let vTree : WordProg :=
    .anyRange (.add qCapE (.const 1)) (.conj checkQLen runOnQ)
  refine ⟨vTree, wbTree, fun z => ?_⟩
  set p := unpairWord z
  set q := P.makeQuery p.1 p.2 p.2.length
  have hqLen : q.length = P.queryLen.eval p.1 p.2 [p.2.length] := by
    simp [q, OracleWordProg.makeQuery]
  have hqCap : q.length ≤ P.treeQueryCap.eval z.length := P.treeQuery_length_le z
  have hwbLe : wbA.eval q.length ≤ wbTree.eval z.length :=
    le_trans (wbA.eval_mono hqCap) (wbA.eval_comp_le P.treeQueryCap z.length)
  have hcopy : List.ofFn (fun i : Fin z.length => z.getD i.val false) = z := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
      Option.getD_some]
  have hp1 : (z.drop (firstFalseIdx z + 1)).take (firstFalseIdx z) = p.1 := rfl
  have hp2 : (z.drop (2 * firstFalseIdx z + 1)).take
      (z.length - (2 * firstFalseIdx z + 1)) = p.2 := by
    have hlen : (z.drop (2 * firstFalseIdx z + 1)).length =
        z.length - (2 * firstFalseIdx z + 1) := List.length_drop
    rw [← hlen, List.take_length]
    rfl
  have hCheck : ∀ (W : Word) (ql : Nat),
      checkQLen.eval z W [ql] = decide (ql = q.length) := by
    intro W ql
    dsimp only [checkQLen, lenX, histOff, histLen]
    simp only [WordProg.eval, NatExpr.eval, List.drop_zero, List.getD_cons_zero,
      List.getD_cons_succ, hcopy, hp1, hp2]
    rw [P.queryLen.eval_clipEnv 1 p.1 p.2 [p.2.length] [p.2.length, ql] rfl
      (fun i hi => by cases i with | zero => rfl | succ _ => omega)]
    rw [← hqLen]
  have hBit : ∀ (W : Word) (j ql : Nat),
      bitOfQ.eval z W [j, ql] = P.queryBit.eval p.1 p.2 [j, p.2.length] := by
    intro W j ql
    dsimp only [bitOfQ, lenX, histOff, histLen]
    simp only [WordProg.eval, NatExpr.eval, List.drop_zero, List.getD_cons_zero,
      List.getD_cons_succ, hcopy, hp1, hp2]
    exact P.queryBit.eval_clipEnv 2 p.1 p.2 [j, p.2.length] [j, p.2.length, j, ql] rfl
      (fun i hi => by
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero => rfl
          | succ _ => omega)
  have hRun : ∀ (W : Word), W.length = wbTree.eval z.length →
      runOnQ.eval z W [q.length] = vA.eval q (W.take (wbA.eval q.length)) [] := by
    intro W hW
    dsimp only [runOnQ]
    simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, Fin.val_cast]
    let y := List.ofFn (fun i : Fin (q.length + wbA.eval q.length) =>
      (if decide (i.val + 1 ≤ q.length) = true then bitOfQ.eval z W [i.val, q.length]
       else W.getD (i.val - q.length) false))
    have hyEq : y = q ++ W.take (wbA.eval q.length) := by
      apply List.ext_getElem
      · simp [y, List.length_take, hW, hwbLe]
      · intro i hi1 hi2
        simp only [y, List.getElem_ofFn]
        by_cases hi : i < q.length
        · have hle : i + 1 ≤ q.length := hi
          simp only [hle, decide_true, ↓reduceIte, hBit]
          rw [List.getElem_append_left hi]
          simp [q, OracleWordProg.makeQuery]
        · have hnle : ¬ (i + 1 ≤ q.length) := by omega
          simp only [hnle, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [List.getElem_append_right (by omega), List.getElem_take]
          have hltW : i - q.length < W.length := by
            simp only [y, List.length_ofFn] at hi1; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltW]
          rfl
    have hyLen : y.length = q.length + wbA.eval q.length := by simp [y]
    have hsplitW : List.ofFn (fun i : Fin (y.length - q.length) =>
        y.getD (q.length + i.val) false) = W.take (wbA.eval q.length) := by
      apply List.ext_getElem
      · simp [hyLen, List.length_take, hW, hwbLe]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
        have hlt : q.length + i < y.length := by simp only [List.length_ofFn] at hi1; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        simp only [Option.getD_some, hyEq]
        rw [List.getElem_append_right (by omega)]
        simp
    change vA.eval ((y.drop 0).take q.length)
      ((List.ofFn (fun i : Fin (y.length - q.length) => y.getD (q.length + i.val) false)).drop 0
        |>.take (List.ofFn (fun i : Fin (y.length - q.length) =>
          y.getD (q.length + i.val) false)).length) [] = _
    rw [hsplitW, List.drop_zero, List.drop_zero, List.take_length, hyEq, List.take_left]
  have hvEval : ∀ (W : Word), W.length = wbTree.eval z.length →
      vTree.eval z W [] = vA.eval q (W.take (wbA.eval q.length)) [] := by
    intro W hW
    dsimp only [vTree, qCapE]
    simp only [WordProg.eval, NatExpr.eval]
    cases h : ((List.range (P.treeQueryCap.eval z.length + 1)).any
        (fun i => checkQLen.eval z W [i] && runOnQ.eval z W [i])) with
    | true =>
      rw [List.any_eq_true] at h
      rcases h with ⟨ql, _, hql⟩
      simp only [Bool.and_eq_true, hCheck, decide_eq_true_eq] at hql
      rcases hql with ⟨rfl, hrun⟩
      rw [hRun W hW] at hrun
      exact hrun.symm
    | false =>
      symm
      cases hv : vA.eval q (W.take (wbA.eval q.length)) [] with
      | false => rfl
      | true =>
        exfalso
        have hmem : q.length ∈ List.range (P.treeQueryCap.eval z.length + 1) := by
          rw [List.mem_range]; omega
        have htrue : (List.range (P.treeQueryCap.eval z.length + 1)).any
            (fun i => checkQLen.eval z W [i] && runOnQ.eval z W [i]) = true := by
          rw [List.any_eq_true]
          refine ⟨q.length, hmem, ?_⟩
          simp [hCheck, hRun W hW, hv]
        rw [htrue] at h
        cases h
  change A q = true ↔ ∃ W : Word, W.length = wbTree.eval z.length ∧ vTree.eval z W [] = true
  rw [hvA q]
  constructor
  · rintro ⟨wA, hwA, hv⟩
    let W := wA ++ List.replicate (wbTree.eval z.length - wbA.eval q.length) false
    have hWlen : W.length = wbTree.eval z.length := by
      simp [W, hwA]; omega
    refine ⟨W, hWlen, ?_⟩
    rw [hvEval W hWlen]
    have htake : W.take (wbA.eval q.length) = wA := by
      dsimp only [W]
      rw [← hwA, List.take_left]
    rw [htake]
    exact hv
  · rintro ⟨W, hWlen, hv⟩
    rw [hvEval W hWlen] at hv
    refine ⟨W.take (wbA.eval q.length), ?_, hv⟩
    simp [List.length_take, hWlen, hwbLe]

/-- Right inverse of `heapPrefix`: for every `v ≥ 1`, `heapNodeOfHist (heapPrefix v) = v`. -/
theorem heapNodeOfHist_heapPrefix : ∀ {v : Nat}, 1 ≤ v → heapNodeOfHist (heapPrefix v) = v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    by_cases h1 : v = 1
    · subst h1; simp [heapNodeOfHist]
    · have hge2 : 2 ≤ v := by omega
      have hdivPos : 1 ≤ v / 2 := by omega
      have hdivLt : v / 2 < v := Nat.div_lt_self (by omega) (by omega)
      have hrecon : v = 2 * (v / 2) + if v.testBit 0 then 1 else 0 := by
        simp only [Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
        · simp [h0]; omega
        · simp [h1]; omega
      conv_lhs => rw [hrecon]
      rw [heapPrefix_step hdivPos (v.testBit 0), heapNodeOfHist_append_singleton,
        ih (v / 2) hdivLt hdivPos, ← hrecon]

/-- `P^{NP[O(log n)]} ⊆ P_{||}^{NP}`: every `O(log n)`-adaptive polynomial-time oracle reduction
to `NP` compresses to a single parallel sweep of `2^{O(log n)} = poly(n)` queries to `treeOracle`. -/
theorem inPNPLog_subset_inPParNP {L : Lang} (hL : InPNPLog L) : InPParNP L := by
  rcases hL with ⟨A, hA, P, lb, hP⟩
  let A' := treeOracle A P
  have hA' : InNP A' := treeOracle_inNP hA P
  let kExpr : NatExpr := .logBound lb .inLen
  let mExpr : NatExpr := .poly lb.powPoly .inLen
  let uExpr : NatExpr := .add (.var 1) (.const 1)
  let dExpr : NatExpr := .log2 uExpr
  let qBitProg : WordProg :=
    .ite (.le (.add (.var 0) (.const 1)) .inLen)
      (.const true)
      (.ite (.eq (.var 0) .inLen)
        (.const false)
        (.ite (.le (.add (.var 0) (.const 1)) (.add (.mul (.const 2) .inLen) (.const 1)))
          (.inBit (.sub (.var 0) (.add .inLen (.const 1))))
          (.testBit uExpr
            (.sub (.sub dExpr (.const 1))
              (.sub (.var 0) (.add (.mul (.const 2) .inLen) (.const 1)))))))
  let boolEq (a b : WordProg) : WordProg := .neg (.xor a b)
  let prefixMatches' : WordProg :=
    .allRange (.log2 (.var 0))
      (boolEq
        (.testBit (.var 1) (.sub (.sub (.log2 (.var 1)) (.const 1)) (.var 0)))
        (.testBit (.var 2) (.sub (.sub kExpr (.const 1)) (.var 0))))
  let consistentLeaf : WordProg :=
    .conj (.conj (.le (.const 1) (.var 0)) (.eq (.log2 (.var 0)) kExpr))
      (.allRange mExpr
        (.disj (.neg (.conj (.le (.const 1) (.var 0))
            (.le (.add (.log2 (.var 0)) (.const 1)) kExpr)))
          (.disj (.neg prefixMatches')
            (boolEq
              (.witBit (.sub (.var 0) (.const 1)))
              (.testBit (.var 1) (.sub (.sub kExpr (.const 1)) (.log2 (.var 0))))))))
  let evalAtLeaf : WordProg :=
    .buildWit kExpr
      (.testBit (.var 1) (.sub (.sub kExpr (.const 1)) (.var 0)))
      (.withEnv0 P.finalize)
  let Q : ParOracleWordProg :=
    { numQueries := lb.powPoly
      queryLen := .add (.add (.mul (.const 2) .inLen) (.const 1)) (.log2 (.add (.var 0) (.const 1)))
      queryBit := qBitProg
      combine := .anyRange (.mul (.const 2) mExpr) (.conj consistentLeaf evalAtLeaf) }
  refine ⟨A', hA', Q, fun x => ?_⟩
  let k := lb.eval x.length
  let M := lb.powPoly.eval x.length
  have hPowLeM : 2 ^ k ≤ M := lb.pow2_le_poly x.length
  have hQmake : ∀ i : Nat, Q.makeQuery x i = pairWord x (heapPrefix (i + 1)) := by
    intro i
    unfold ParOracleWordProg.makeQuery
    apply List.ext_getElem
    · simp [Q, NatExpr.eval, pairWord_length, heapPrefix_length]
    · intro j hj1 hj2
      simp only [List.getElem_ofFn]
      have hget := getD_pairWord x (heapPrefix (i + 1)) j
      have hgetL : (pairWord x (heapPrefix (i + 1))).getD j false =
          (pairWord x (heapPrefix (i + 1)))[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]; rfl
      rw [← hgetL, hget]
      dsimp only [Q, qBitProg, uExpr, dExpr]
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ]
      by_cases h1 : j < x.length
      · have hle : j + 1 ≤ x.length := h1
        simp [h1, hle]
      · have hnle : ¬ (j + 1 ≤ x.length) := by omega
        simp only [h1, hnle, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : j = x.length
        · simp [h2]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : j < 2 * x.length + 1
          · have hle3 : j + 1 ≤ 2 * x.length + 1 := h3
            simp [h3, hle3]
          · have hnle3 : ¬ (j + 1 ≤ 2 * x.length + 1) := by omega
            simp only [h3, hnle3, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hjOff : j - (2 * x.length + 1) < Nat.log 2 (i + 1) := by
              simp only [pairWord_length, heapPrefix_length] at hj2; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjOff])]
            simp [heapPrefix]
  let ansVec := (Q.queryList x).map A'
  have hAns : ∀ {u : Nat}, 1 ≤ u → u ≤ M →
      ansVec.getD (u - 1) false = A (P.makeQuery x (heapPrefix u) (Nat.log 2 u)) := by
    intro u hu1 huM
    have hlt : u - 1 < ansVec.length := by simp [ansVec, ParOracleWordProg.queryList, Q]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some, ansVec, List.getElem_map, ParOracleWordProg.queryList,
      List.getElem_ofFn, hQmake]
    have huEq : u - 1 + 1 = u := by omega
    rw [huEq]
    simp [A']
  let histStar := P.evalAnswers A x k
  have hHistLen : histStar.length = k := P.evalAnswers_length A x k
  let vStar := heapNodeOfHist histStar
  have hvStar1 : 1 ≤ vStar := le_trans Nat.one_le_two_pow (heapNodeOfHist_bounds histStar).1
  have hvStarLog : Nat.log 2 vStar = k := by
    dsimp only [vStar]
    rw [log2_heapNodeOfHist, hHistLen]
  have hvStarLt : vStar < 2 * M := by
    have hb := (heapNodeOfHist_bounds histStar).2
    rw [hHistLen, pow_succ] at hb
    dsimp only [vStar]
    omega
  have hXorFalseIff : ∀ a b : Bool, ((a ^^ b) = false) ↔ a = b := by
    intro a b; cases a <;> cases b <;> decide
  have hPrefixEq : ∀ (u v : Nat),
      prefixMatches'.eval x ansVec [u, v] = true ↔
        ∀ j < Nat.log 2 u, u.testBit (Nat.log 2 u - 1 - j) = v.testBit (k - 1 - j) := by
    intro u v
    dsimp only [prefixMatches', boolEq, kExpr]
    simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
      List.all_eq_true, List.mem_range, Bool.not_eq_true', k, hXorFalseIff]
  have hEvalAnswersTake : ∀ (d : Nat), d ≤ k →
      histStar.take d = P.evalAnswers A x d := by
    intro d hd
    have hgen : ∀ (r : Nat), (P.evalAnswers A x (d + r)).take d = P.evalAnswers A x d := by
      intro r
      induction r with
      | zero =>
        simp only [Nat.add_zero]
        have hl : (P.evalAnswers A x d).length = d := P.evalAnswers_length A x d
        conv_lhs => arg 1; rw [← hl]
        exact List.take_length
      | succ r ihr =>
        change ((P.evalAnswers A x (d + r)) ++
            [A (P.makeQuery x (P.evalAnswers A x (d + r)) (d + r))]).take d = _
        rw [List.take_append_of_le_length (by rw [P.evalAnswers_length]; omega)]
        exact ihr
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
    dsimp only [histStar]
    rw [hr]
    exact hgen r
  have hConsIff : ∀ v : Nat, v < 2 * M →
      (consistentLeaf.eval x ansVec [v] = true ↔ v = vStar) := by
    intro v _
    have hConsTrue : consistentLeaf.eval x ansVec [v] = true ↔
        (1 ≤ v ∧ Nat.log 2 v = k) ∧
        ∀ u < M, 1 ≤ u → Nat.log 2 u < k →
          (∀ j < Nat.log 2 u, u.testBit (Nat.log 2 u - 1 - j) = v.testBit (k - 1 - j)) →
          ansVec.getD (u - 1) false = v.testBit (k - 1 - Nat.log 2 u) := by
      dsimp only [consistentLeaf, boolEq, kExpr, mExpr]
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        k, M]
      constructor
      · rintro ⟨⟨hv1, hlog⟩, hall⟩
        refine ⟨⟨hv1, hlog⟩, fun u huM hu1 hlogU hpre => ?_⟩
        have hstep := hall u huM
        rcases hstep with (hbad | hbad) | (hnp | heq)
        · omega
        · omega
        · exfalso
          have hpT := (hPrefixEq u v).mpr hpre
          rw [hpT] at hnp
          cases hnp
        · exact (hXorFalseIff _ _).mp heq
      · rintro ⟨⟨hv1, hlog⟩, hall⟩
        refine ⟨⟨hv1, hlog⟩, fun u huM => ?_⟩
        by_cases h1 : 1 ≤ u ∧ Nat.log 2 u + 1 ≤ k
        · by_cases hp : prefixMatches'.eval x ansVec [u, v] = true
          · right; right
            exact (hXorFalseIff _ _).mpr (hall u huM h1.1 (by omega) ((hPrefixEq u v).mp hp))
          · right; left
            cases hpm : prefixMatches'.eval x ansVec [u, v]
            · rfl
            · exact absurd hpm hp
        · left
          by_cases ha : 1 ≤ u
          · right; omega
          · left; exact ha
    rw [hConsTrue]
    have hTake : ∀ (v : Nat), Nat.log 2 v = k →
        (∀ u < M, 1 ≤ u → Nat.log 2 u < k →
          (∀ j < Nat.log 2 u, u.testBit (Nat.log 2 u - 1 - j) = v.testBit (k - 1 - j)) →
          ansVec.getD (u - 1) false = v.testBit (k - 1 - Nat.log 2 u)) →
        ∀ t ≤ k, (heapPrefix v).take t = P.evalAnswers A x t := by
      intro v hlog hall t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have hprev := ih (Nat.le_of_succ_le ht)
        set h_t := P.evalAnswers A x t
        set u := heapNodeOfHist h_t
        have huLen : h_t.length = t := P.evalAnswers_length A x t
        have huLog : Nat.log 2 u = t := by rw [log2_heapNodeOfHist, huLen]
        have hu1 : 1 ≤ u := le_trans Nat.one_le_two_pow (heapNodeOfHist_bounds h_t).1
        have huLtM : u < M := by
          have hb := (heapNodeOfHist_bounds h_t).2
          rw [huLen] at hb
          have hpow : 2 ^ (t + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) ht
          omega
        have huPre : ∀ j < Nat.log 2 u,
            u.testBit (Nat.log 2 u - 1 - j) = v.testBit (k - 1 - j) := by
          intro j hj
          rw [huLog] at hj ⊢
          have h1 : (heapPrefix u).getD j false = u.testBit (t - 1 - j) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [huLog, hj])]
            simp [heapPrefix, huLog]
          have h2 : (heapPrefix v).getD j false = v.testBit (k - 1 - j) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlog]; omega)]
            simp [heapPrefix, hlog]
          have h3 : ((heapPrefix v).take t).getD j false = (heapPrefix v).getD j false := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
            simp [hj]
          rw [← h1, ← h2, ← h3, heapPrefix_heapNodeOfHist, hprev]
        have hbit := hall u huLtM hu1 (by omega) huPre
        rw [hAns hu1 (Nat.le_of_lt huLtM), heapPrefix_heapNodeOfHist, huLog] at hbit
        have htakeSucc : (heapPrefix v).take (t + 1) =
            (heapPrefix v).take t ++ [(heapPrefix v)[t]'(by simp [hlog]; omega)] := by
          rw [List.take_succ_eq_append_getElem (by simp [hlog]; omega)]
        rw [htakeSucc, hprev]
        simp only [OracleWordProg.evalAnswers, h_t]
        congr 2
        simp only [heapPrefix, List.getElem_ofFn, hlog, Fin.val_cast]
        exact hbit.symm
    constructor
    · rintro ⟨⟨hv1, hlog⟩, hall⟩
      have hfull := hTake v hlog hall k le_rfl
      have hEqPref : heapPrefix v = histStar := by
        rw [← List.take_length (l := heapPrefix v), heapPrefix_length, hlog]
        exact hfull
      have := congrArg heapNodeOfHist hEqPref
      rwa [heapNodeOfHist_heapPrefix hv1] at this
    · rintro rfl
      refine ⟨⟨hvStar1, hvStarLog⟩, fun u huM hu1 hlogU hpre => ?_⟩
      rw [hAns hu1 (Nat.le_of_lt huM)]
      set d := Nat.log 2 u
      have hUeq : heapPrefix u = P.evalAnswers A x d := by
        rw [← hEvalAnswersTake d (Nat.le_of_lt hlogU)]
        apply List.ext_getElem
        · simp [hHistLen, d]; omega
        · intro j hj1 hj2
          have hjLtD : j < d := by simpa [heapPrefix_length, d] using hj1
          simp only [List.getElem_take]
          have h1 : (heapPrefix u)[j]'hj1 = u.testBit (d - 1 - j) := by
            simp [heapPrefix, d]
          have h2 : histStar[j]'(by omega) = (heapPrefix vStar)[j]'(by simp [hvStarLog]; omega) := by
            simp [vStar, heapPrefix_heapNodeOfHist]
          have h3 : (heapPrefix vStar)[j]'(by simp [hvStarLog]; omega) =
              vStar.testBit (k - 1 - j) := by
            simp [heapPrefix, hvStarLog]
          rw [h1, h2, h3]
          exact hpre j hjLtD
      rw [hUeq]
      have hStepTake : histStar.take (d + 1) = P.evalAnswers A x (d + 1) :=
        hEvalAnswersTake (d + 1) hlogU
      have hBitEq : histStar[d]'(by omega) = A (P.makeQuery x (P.evalAnswers A x d) d) := by
        have h1 : (histStar.take (d + 1))[d]? = histStar[d]? := by
          rw [List.getElem?_take]; simp
        have h2 : (P.evalAnswers A x (d + 1))[d]? =
            some (A (P.makeQuery x (P.evalAnswers A x d) d)) := by
          simp only [OracleWordProg.evalAnswers]
          rw [List.getElem?_append_right (by rw [P.evalAnswers_length])]
          simp [P.evalAnswers_length]
        rw [hStepTake, h2, List.getElem?_eq_getElem (by rw [hHistLen]; omega)] at h1
        exact (Option.some.inj h1).symm
      have hVbit : histStar[d]'(by omega) = vStar.testBit (k - 1 - d) := by
        have h2 : histStar[d]'(by omega) = (heapPrefix vStar)[d]'(by simp [hvStarLog]; omega) := by
          simp [vStar, heapPrefix_heapNodeOfHist]
        rw [h2]
        simp [heapPrefix, hvStarLog]
      rw [← hVbit, hBitEq]
  have hEvalVStar : evalAtLeaf.eval x ansVec [vStar] = P.eval A x k := by
    dsimp only [evalAtLeaf, kExpr]
    simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, k]
    have hbuilt : List.ofFn (fun i : Fin k => vStar.testBit (k - 1 - i.val)) = histStar := by
      have h1 : heapPrefix vStar = histStar := heapPrefix_heapNodeOfHist histStar
      rw [← h1]
      unfold heapPrefix
      apply List.ext_getElem
      · simp [hvStarLog]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, hvStarLog, Fin.val_cast]
    rw [hbuilt]
    rfl
  -- Combine Steps 3 & 4 to conclude `Q.eval A' x = L x`.
  rw [← hP x]
  unfold ParOracleWordProg.eval
  dsimp only [Q, mExpr]
  simp only [WordProg.eval, NatExpr.eval]
  cases h : ((List.range (2 * M)).any
      (fun v => consistentLeaf.eval x ansVec [v] && evalAtLeaf.eval x ansVec [v])) with
  | true =>
    rw [List.any_eq_true] at h
    rcases h with ⟨v, hvMem, hvAnd⟩
    rw [List.mem_range] at hvMem
    simp only [Bool.and_eq_true, hConsIff v hvMem] at hvAnd
    rcases hvAnd with ⟨rfl, hev⟩
    rw [hEvalVStar] at hev
    exact hev.symm
  | false =>
    symm
    cases hp : P.eval A x k with
    | false => rfl
    | true =>
      exfalso
      have htrue : (List.range (2 * M)).any
          (fun v => consistentLeaf.eval x ansVec [v] && evalAtLeaf.eval x ansVec [v]) = true := by
        rw [List.any_eq_true]
        refine ⟨vStar, List.mem_range.mpr hvStarLt, ?_⟩
        simp only [Bool.and_eq_true, hConsIff vStar hvStarLt, hEvalVStar, hp, and_self]
      rw [htrue] at h
      cases h

/-- Combined census and final-decision `NP` oracle for a parallel oracle program `Q` querying `A`:
- On `false :: pairWord x kBits`: returns `true` iff at least `natOfBits kBits` of `Q.queryList x`
  belong to `A`.
- On `true :: pairWord x kBits`: returns `true` iff there exists a length-`m` bit vector `flags`
  with `flags.count true ≥ natOfBits kBits`, `flags[i] = true → A (Q.makeQuery x i) = true`, and
  `Q.combine.eval x flags [] = true`. -/
def censusOracle (A : Lang) (Q : ParOracleWordProg) : Lang
  | [] => false
  | tag :: rest =>
      let lx := firstFalseIdx rest
      if 2 * lx + 1 ≤ rest.length then
        let p := unpairWord rest
        let x := p.1
        let k := natOfBits p.2
        let m := Q.numQueries.eval x.length
        let truth := (Q.queryList x).map A
        if !tag then
          decide (k ≤ truth.count true)
        else
          (allWordsOfLen m).any fun flags =>
            decide (k ≤ flags.count true) &&
            (List.range m).all (fun i => !(flags.getD i false) || truth.getD i false) &&
            Q.combine.eval x flags []
      else
        false

/-- `censusOracle` on tag `false` checks the exact threshold `k ≤ truth.count true`. -/
theorem censusOracle_false (A : Lang) (Q : ParOracleWordProg) (x kBits : Word) :
    censusOracle A Q (false :: pairWord x kBits) =
      decide (natOfBits kBits ≤ ((Q.queryList x).map A).count true) := by
  have hff : firstFalseIdx (pairWord x kBits) = x.length := by
    unfold pairWord; exact firstFalseIdx_unary x.length (x ++ kBits)
  simp [censusOracle, hff, unpairWord_pairWord]

/-- `censusOracle` on tag `true` at the exact census count `c* = truth.count true` agrees with
`Q.eval A x` by the census uniqueness lemma `subset_eq_of_count_ge`. -/
theorem censusOracle_true_exact (A : Lang) (Q : ParOracleWordProg) (x kBits : Word)
    (hk : natOfBits kBits = ((Q.queryList x).map A).count true) :
    censusOracle A Q (true :: pairWord x kBits) = Q.eval A x := by
  have hff : firstFalseIdx (pairWord x kBits) = x.length := by
    unfold pairWord; exact firstFalseIdx_unary x.length (x ++ kBits)
  have hlen : 2 * x.length + 1 ≤ (pairWord x kBits).length := by
    rw [pairWord_length]; omega
  simp only [censusOracle, hff, hlen, ↓reduceIte, unpairWord_pairWord, Bool.not_true,
    Bool.false_eq_true, hk]
  set truth := (Q.queryList x).map A
  set m := Q.numQueries.eval x.length
  have htruthLen : truth.length = m := by simp [truth, m]
  unfold ParOracleWordProg.eval
  cases h : ((allWordsOfLen m).any fun flags =>
      decide (truth.count true ≤ flags.count true) &&
      (List.range m).all (fun i => !(flags.getD i false) || truth.getD i false) &&
      Q.combine.eval x flags []) with
  | true =>
    rw [List.any_eq_true] at h
    rcases h with ⟨flags, hmem, hcond⟩
    have hflen : flags.length = m := length_of_mem_allWordsOfLen hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨hcnt, hsub⟩, hcomb⟩
    have hpt : ∀ i : Nat, flags.getD i false = true → truth.getD i false = true := by
      intro i hi
      have hilt : i < m := by
        by_contra hge
        have hnone : flags[i]? = none := List.getElem?_eq_none (by omega)
        rw [List.getD_eq_getElem?_getD, hnone] at hi
        cases hi
      rcases hsub i hilt with hf | ht
      · rw [hf] at hi; cases hi
      · exact ht
    have heq : flags = truth := subset_eq_of_count_ge (by omega) hpt hcnt
    rw [heq] at hcomb
    exact hcomb.symm
  | false =>
    symm
    cases hcomb : Q.combine.eval x truth [] with
    | false => rfl
    | true =>
      exfalso
      have htrue : (allWordsOfLen m).any (fun flags =>
          decide (truth.count true ≤ flags.count true) &&
          (List.range m).all (fun i => !(flags.getD i false) || truth.getD i false) &&
          Q.combine.eval x flags []) = true := by
        rw [List.any_eq_true]
        refine ⟨truth, ?_, ?_⟩
        · rw [← htruthLen]; exact mem_allWordsOfLen
        · simp only [Bool.and_eq_true, decide_eq_true_eq, le_rfl, true_and, List.all_eq_true,
            List.mem_range, Bool.or_eq_true, Bool.not_eq_true', hcomb, and_true]
          intro i _
          cases truth.getD i false <;> simp
      rw [htrue] at h
      cases h

/-- Uniform polynomial upper bound on the length of any parallel query `Q.makeQuery x i`
for `i < Q.numQueries.eval x.length` in terms of `n ≥ x.length`. -/
def ParOracleWordProg.queryLenCap (Q : ParOracleWordProg) : PolyBound :=
  Q.queryLen.valBound.comp (PolyBound.idPlusOne.add Q.numQueries)

/-- Every parallel query `Q.makeQuery x i` (`i < Q.numQueries.eval x.length`) has length bounded
by `Q.queryLenCap.eval N` for any `N ≥ x.length`. -/
theorem ParOracleWordProg.makeQuery_length_le (Q : ParOracleWordProg) (x : Word) {i N : Nat}
    (hi : i < Q.numQueries.eval x.length) (hN : x.length ≤ N) :
    (Q.makeQuery x i).length ≤ Q.queryLenCap.eval N := by
  unfold ParOracleWordProg.makeQuery ParOracleWordProg.queryLenCap
  simp only [List.length_ofFn]
  have hm : Q.numQueries.eval x.length ≤ Q.numQueries.eval N := Q.numQueries.eval_mono hN
  have hctx : ctxSize x [] [i] ≤ (PolyBound.idPlusOne.add Q.numQueries).eval N := by
    have hadd := PolyBound.le_add_eval PolyBound.idPlusOne Q.numQueries N
    simp only [PolyBound.eval_idPlusOne] at hadd
    unfold ctxSize
    simp only [List.length_nil, List.foldl_cons, List.foldl_nil, Nat.zero_max]
    omega
  exact le_trans (Q.queryLen.eval_le_valBound x [] [i])
    (le_trans (Q.queryLen.valBound.eval_mono hctx) (Q.queryLen.valBound.eval_comp_le _ N))

/-- Helper: counting `true` entries in `flags` equals the filter length over `List.range flags.length`. -/
theorem count_true_eq_filter_range (flags : Word) :
    flags.count true = ((List.range flags.length).filter (fun i => flags.getD i false)).length := by
  induction flags with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.getD_cons_zero]
    have hmap : ((List.range bs.length).map Nat.succ).filter
        (fun i => (b :: bs).getD i false) =
      ((List.range bs.length).filter (fun i => bs.getD i false)).map Nat.succ := by
      rw [List.filter_map]
      rfl
    rw [hmap]
    cases b with
    | false => simp [ih]
    | true => simp [ih]

/-- If `A ∈ NP`, then `censusOracle A Q ∈ NP`. -/
theorem censusOracle_inNP {A : Lang} (hA : InNP A) (Q : ParOracleWordProg) :
    InNP (censusOracle A Q) := by
  rcases hA with ⟨vA, wbA, hvA⟩
  let wbBlk : PolyBound := wbA.comp Q.queryLenCap
  let wbTotal : PolyBound := Q.numQueries.add (Q.numQueries.mul wbBlk)
  let lenX : NatExpr := .firstFalseIn (.const 1)
  let xOff : NatExpr := .add lenX (.const 2)
  let kOff : NatExpr := .add (.mul (.const 2) lenX) (.const 2)
  let kLen : NatExpr := .sub .inLen kOff
  let mExpr : NatExpr := .poly Q.numQueries lenX
  let blkExpr : NatExpr := .poly wbBlk .inLen
  let qCapE : NatExpr := .poly Q.queryLenCap .inLen
  let boolEq (a b : WordProg) : WordProg := .neg (.xor a b)
  let checkCount : WordProg :=
    .anyRange (.add mExpr (.const 1)) (
      .conj
        (.countGe mExpr (.var 0) (.witBit (.var 0)))
        (.allRange (.add (.add (.log2 (.add mExpr (.const 1))) (.const 1)) kLen)
          (boolEq
            (.testBit (.var 1) (.var 0))
            (.ite (.le (.add (.var 0) (.const 1)) kLen)
              (.inBit (.add kOff (.var 0)))
              (.const false)))))
  let checkQiLen : WordProg :=
    .subSlice xOff lenX (.const 0) (.const 0)
      (.letNat (.var 1)
        (.eq (.var 1) (Q.queryLen.clipEnv 1)))
  let bitOfQi : WordProg :=
    .subSlice xOff lenX (.const 0) (.const 0)
      (.letNat (.var 2)
        (.letNat (.var 1) (Q.queryBit.clipEnv 2)))
  let runOnQi : WordProg :=
    .buildWit (.add (.var 0) (.poly wbA (.var 0)))
      (.ite (.le (.add (.var 0) (.const 1)) (.var 1))
        bitOfQi
        (.witBit (.add (.add mExpr (.mul (.var 2) blkExpr)) (.sub (.var 0) (.var 1)))))
      (.swapWords
        (.buildWit (.sub .inLen (.var 0))
          (.inBit (.add (.var 1) (.var 0)))
          (.subSlice (.const 0) (.var 0) (.const 0) .witLen (.withEnv0 vA))))
  let checkAllWit : WordProg :=
    .allRange mExpr (
      .disj (.neg (.witBit (.var 0)))
        (.anyRange (.add qCapE (.const 1)) (.conj checkQiLen runOnQi)))
  let checkTag : WordProg :=
    .disj (.neg (.inBit (.const 0)))
      (.subSlice xOff lenX (.const 0) mExpr (.withEnv0 Q.combine))
  let vCensus : WordProg :=
    .conj (.conj (.le (.const 1) .inLen) (.le kOff .inLen))
      (.conj checkCount (.conj checkAllWit checkTag))
  refine ⟨vCensus, wbTotal, fun z => ?_⟩
  cases z with
  | nil =>
    simp [censusOracle, vCensus, WordProg.eval, NatExpr.eval]
  | cons tag rest =>
    let z := tag :: rest
    let lx := firstFalseIdx rest
    by_cases hwf : 2 * lx + 1 ≤ rest.length
    · have hkOffLe : 2 * lx + 2 ≤ z.length := by simp [z]; omega
      let p := unpairWord rest
      let x := p.1
      let kBits := p.2
      have hxLen : x.length = lx := by
        dsimp only [x, p, unpairWord, lx]
        simp only [List.length_take, List.length_drop]
        omega
      have hxLeZ : x.length ≤ z.length := by simp [z, hxLen]; omega
      let m := Q.numQueries.eval x.length
      let blk := wbBlk.eval z.length
      have hmLeM : m ≤ Q.numQueries.eval z.length := Q.numQueries.eval_mono hxLeZ
      have hWSize : m + m * blk ≤ wbTotal.eval z.length := by
        have h1 := PolyBound.le_add_eval Q.numQueries (Q.numQueries.mul wbBlk) z.length
        rw [PolyBound.eval_mul] at h1
        have h2 : m * blk ≤ Q.numQueries.eval z.length * blk := Nat.mul_le_mul_right blk hmLeM
        dsimp only [wbTotal, blk] at *
        omega
      have hxSlice : (z.drop (lx + 2)).take lx = x := by
        dsimp only [z, x, p, unpairWord, lx]
        simp [List.drop_succ_cons]
      have hkBitsEq : z.drop (2 * lx + 2) = kBits := by
        dsimp only [z, kBits, p, unpairWord, lx]
        simp [List.drop_succ_cons]
      have hkBitsLen : kBits.length = z.length - (2 * lx + 2) := by
        rw [← hkBitsEq, List.length_drop]
      have hkBitAt : ∀ r : Nat,
          (if r + 1 ≤ kBits.length then z.getD (2 * lx + 2 + r) false else false) =
            kBits.getD r false := by
        intro r
        by_cases hr : r < kBits.length
        · have hle : r + 1 ≤ kBits.length := hr
          rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ← hkBitsEq,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
        · have hnle : ¬ (r + 1 ≤ kBits.length) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnle),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
      have hXorFalseIff : ∀ a b : Bool, ((a ^^ b) = false) ↔ a = b := by
        intro a b; cases a <;> cases b <;> decide
      have hzDrop1 : z.drop 1 = rest := rfl
      have hffZ : firstFalseIdx (z.drop 1) = lx := rfl
      have hCheckCount : ∀ (W : Word), W.length = wbTotal.eval z.length →
          (checkCount.eval z W [] = true ↔ natOfBits kBits ≤ (W.take m).count true) := by
        intro W hW
        have hWlenM : (W.take m).length = m := by simp [List.length_take, hW]; omega
        have hCntEq : ((List.range m).filter (fun i => W.getD i false)).length =
            (W.take m).count true := by
          rw [count_true_eq_filter_range, hWlenM]
          congr 1
          apply List.filter_congr
          intro i hi
          rw [List.mem_range] at hi
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
          simp [hi]
        dsimp only [checkCount, boolEq, mExpr, kLen, kOff, lenX]
        simp only [WordProg.eval, NatExpr.eval, hffZ,
          List.getD_cons_zero, List.getD_cons_succ, List.any_eq_true, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
          hXorFalseIff]
        have hmEq : Q.numQueries.eval lx = m := by simp [m, hxLen]
        rw [hmEq]
        change (∃ c < m + 1, c ≤ ((List.range m).filter (fun i => W.getD i false)).length ∧
            ∀ r < Nat.log 2 (m + 1) + 1 + (z.length - (2 * lx + 2)),
              c.testBit r =
                (if r + 1 ≤ z.length - (2 * lx + 2) then
                  z.getD (2 * lx + 2 + r) false else false)) ↔ _
        rw [hCntEq, ← hkBitsLen]
        constructor
        · rintro ⟨c, hcLt, hcLe, hbits⟩
          have hcEq : c = natOfBits kBits := by
            apply Nat.eq_of_testBit_eq
            intro r
            rw [testBit_natOfBits]
            by_cases hr : r < Nat.log 2 (m + 1) + 1 + kBits.length
            · have hb := hbits r hr
              rw [hkBitAt r] at hb
              exact hb
            · have hc2 : c < 2 ^ (Nat.log 2 (m + 1) + 1) :=
                lt_trans hcLt (Nat.lt_pow_succ_log_self (by omega) (m + 1))
              have hcZero : c.testBit r = false := Nat.testBit_eq_false_of_lt
                (lt_of_lt_of_le hc2 (Nat.pow_le_pow_right (by omega) (by omega)))
              have hkZero : kBits.getD r false = false := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
              rw [hcZero, hkZero]
          rw [← hcEq]
          exact hcLe
        · intro hkLe
          have hcntLeM : (W.take m).count true ≤ m := by
            have h1 := List.count_le_length (a := true) (l := W.take m)
            omega
          refine ⟨natOfBits kBits, by omega, hkLe, fun r _ => ?_⟩
          rw [testBit_natOfBits]
          exact (hkBitAt r).symm
      have hCheckQiLen : ∀ (W : Word) (ql i : Nat),
          checkQiLen.eval z W [ql, i] = decide (ql = (Q.makeQuery x i).length) := by
        intro W ql i
        dsimp only [checkQiLen, xOff, lenX]
        simp only [WordProg.eval, NatExpr.eval, hffZ,
          List.getD_cons_zero, List.getD_cons_succ, List.take_zero]
        rw [hxSlice, Q.queryLen.eval_clipEnv 1 x [] [i] [i, ql, i] rfl
          (fun k hk => by cases k with | zero => rfl | succ _ => omega)]
        simp [ParOracleWordProg.makeQuery]
      have hBitQi : ∀ (W : Word) (j ql i : Nat),
          bitOfQi.eval z W [j, ql, i] = Q.queryBit.eval x [] [j, i] := by
        intro W j ql i
        dsimp only [bitOfQi, xOff, lenX]
        simp only [WordProg.eval, NatExpr.eval, hffZ,
          List.getD_cons_zero, List.getD_cons_succ, List.take_zero]
        rw [hxSlice]
        exact Q.queryBit.eval_clipEnv 2 x [] [j, i] [j, i, j, ql, i] rfl
          (fun k hk => by
            cases k with
            | zero => rfl
            | succ k => cases k with | zero => rfl | succ _ => omega)
      have hRunQi : ∀ (W : Word) (i : Nat),
          W.length = wbTotal.eval z.length → i < m →
          let qi := Q.makeQuery x i
          runOnQi.eval z W [qi.length, i] =
            vA.eval qi ((W.drop (m + i * blk)).take (wbA.eval qi.length)) [] := by
        intro W i hW hi
        let qi := Q.makeQuery x i
        have hqiCap : qi.length ≤ Q.queryLenCap.eval z.length :=
          Q.makeQuery_length_le x hi hxLeZ
        have hwbLe : wbA.eval qi.length ≤ blk :=
          le_trans (wbA.eval_mono hqiCap) (wbA.eval_comp_le Q.queryLenCap z.length)
        have hoffBound : m + i * blk + wbA.eval qi.length ≤ W.length := by
          have h1 : (i + 1) * blk ≤ m * blk := Nat.mul_le_mul_right blk hi
          nlinarith
        dsimp only [runOnQi, mExpr, blkExpr, lenX]
        simp only [WordProg.eval, NatExpr.eval, hffZ,
          List.getD_cons_zero, List.getD_cons_succ, Fin.val_cast]
        have hmEq : Q.numQueries.eval lx = m := by simp [m, hxLen]
        simp only [hmEq]
        let y := List.ofFn (fun j : Fin (qi.length + wbA.eval qi.length) =>
          (if decide (j.val + 1 ≤ qi.length) = true then bitOfQi.eval z W [j.val, qi.length, i]
           else W.getD (m + i * blk + (j.val - qi.length)) false))
        have hyEq : y = qi ++ (W.drop (m + i * blk)).take (wbA.eval qi.length) := by
          apply List.ext_getElem
          · simp [y, List.length_take, List.length_drop]; omega
          · intro j hj1 hj2
            simp only [y, List.getElem_ofFn]
            by_cases hj : j < qi.length
            · have hle : j + 1 ≤ qi.length := hj
              simp only [hle, decide_true, ↓reduceIte, hBitQi]
              rw [List.getElem_append_left hj]
              simp [qi, ParOracleWordProg.makeQuery]
            · have hnle : ¬ (j + 1 ≤ qi.length) := by omega
              simp only [hnle, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_drop]
              have hltW : m + i * blk + (j - qi.length) < W.length := by
                simp only [y, List.length_ofFn] at hj1; omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltW]
              rfl
        have hyLen : y.length = qi.length + wbA.eval qi.length := by simp [y]
        have hsplitW : List.ofFn (fun j : Fin (y.length - qi.length) =>
            y.getD (qi.length + j.val) false) =
            (W.drop (m + i * blk)).take (wbA.eval qi.length) := by
          apply List.ext_getElem
          · simp [hyLen, List.length_take, List.length_drop]; omega
          · intro j hj1 hj2
            simp only [List.getElem_ofFn]
            have hlt : qi.length + j < y.length := by simp only [List.length_ofFn] at hj1; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            simp only [Option.getD_some, hyEq]
            rw [List.getElem_append_right (by omega)]
            simp
        change vA.eval ((y.drop 0).take qi.length)
          ((List.ofFn (fun j : Fin (y.length - qi.length) =>
            y.getD (qi.length + j.val) false)).drop 0 |>.take
            (List.ofFn (fun j : Fin (y.length - qi.length) =>
              y.getD (qi.length + j.val) false)).length) [] = _
        rw [hsplitW, List.drop_zero, List.drop_zero, List.take_length, hyEq, List.take_left]
      have hCheckAllWit : ∀ (W : Word), W.length = wbTotal.eval z.length →
          (checkAllWit.eval z W [] = true ↔
            ∀ i < m, W.getD i false = true →
              vA.eval (Q.makeQuery x i)
                ((W.drop (m + i * blk)).take (wbA.eval (Q.makeQuery x i).length)) [] = true) := by
        intro W hW
        dsimp only [checkAllWit, mExpr, qCapE, lenX]
        simp only [WordProg.eval, NatExpr.eval, hffZ,
          List.getD_cons_zero, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true]
        have hmEq : Q.numQueries.eval lx = m := by simp [m, hxLen]
        rw [hmEq]
        change (∀ i < m, W.getD i false = false ∨
            ∃ ql < Q.queryLenCap.eval z.length + 1,
              checkQiLen.eval z W [ql, i] = true ∧ runOnQi.eval z W [ql, i] = true) ↔ _
        constructor
        · intro h i hi hflag
          rcases h i hi with hf | ⟨ql, _, hql, hrun⟩
          · rw [hf] at hflag; cases hflag
          · rw [hCheckQiLen, decide_eq_true_eq] at hql
            subst hql
            rwa [hRunQi W i hW hi] at hrun
        · intro h i hi
          cases hflag : W.getD i false with
          | false => left; rfl
          | true =>
            right
            have hqiCap := Q.makeQuery_length_le x hi hxLeZ
            refine ⟨(Q.makeQuery x i).length, by omega, ?_, ?_⟩
            · rw [hCheckQiLen]; simp
            · rw [hRunQi W i hW hi]; exact h i hi hflag
      have hCheckTag : ∀ (W : Word),
          (checkTag.eval z W [] = true ↔ (tag = true → Q.combine.eval x (W.take m) [] = true)) := by
        intro W
        dsimp only [checkTag, xOff, mExpr, lenX]
        simp only [WordProg.eval, NatExpr.eval, hffZ, Bool.or_eq_true, Bool.not_eq_true']
        have hmEq : Q.numQueries.eval lx = m := by simp [m, hxLen]
        rw [hmEq]
        change (tag = false ∨ Q.combine.eval ((z.drop (lx + 2)).take lx) (W.take m) [] = true) ↔ _
        rw [hxSlice]
        cases tag <;> simp
      have hvCensusIff : ∀ (W : Word), W.length = wbTotal.eval z.length →
          (vCensus.eval z W [] = true ↔
            natOfBits kBits ≤ (W.take m).count true ∧
            (∀ i < m, W.getD i false = true →
              vA.eval (Q.makeQuery x i)
                ((W.drop (m + i * blk)).take (wbA.eval (Q.makeQuery x i).length)) [] = true) ∧
            (tag = true → Q.combine.eval x (W.take m) [] = true)) := by
        intro W hW
        dsimp only [vCensus, kOff, lenX]
        simp only [WordProg.eval, NatExpr.eval, hffZ, Bool.and_eq_true]
        have h1 : 1 ≤ z.length := by simp [z]
        rw [hCheckCount W hW, hCheckAllWit W hW, hCheckTag W]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨decide_eq_true h1, decide_eq_true hkOffLe⟩, h⟩⟩
      let truth := (Q.queryList x).map A
      have hTruthAt : ∀ i < m, truth.getD i false = A (Q.makeQuery x i) := by
        intro i hi
        have hlt : i < truth.length := by simp [truth]; exact hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        simp [truth, ParOracleWordProg.queryList]
      -- Finish `censusOracle A Q z = true ↔ ∃ W, W.length = wbTotal.eval z.length ∧ vCensus.eval z W [] = true`.
      change (if 2 * lx + 1 ≤ rest.length then
        if !tag then decide (natOfBits kBits ≤ truth.count true)
        else (allWordsOfLen m).any fun flags =>
          decide (natOfBits kBits ≤ flags.count true) &&
          (List.range m).all (fun i => !(flags.getD i false) || truth.getD i false) &&
          Q.combine.eval x flags []
        else false) = true ↔ _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hwf)]
      constructor
      · intro hLHS
        -- Extract `flags` of length `m` with `flags ⊆ truth`, `natOfBits kBits ≤ flags.count true`,
        -- and `tag = true → Q.combine.eval x flags [] = true`.
        have hExFlags : ∃ flags : Word, flags.length = m ∧
            natOfBits kBits ≤ flags.count true ∧
            (∀ i < m, flags.getD i false = true → A (Q.makeQuery x i) = true) ∧
            (tag = true → Q.combine.eval x flags [] = true) := by
          cases tag with
          | false =>
            simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hLHS
            refine ⟨truth, by simp [truth, m], hLHS, fun i hi hti => ?_, fun h => by cases h⟩
            rwa [hTruthAt i hi] at hti
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
              Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
              Bool.or_eq_true, Bool.not_eq_true'] at hLHS
            rcases hLHS with ⟨flags, hmem, ⟨⟨hcnt, hsub⟩, hcomb⟩⟩
            refine ⟨flags, length_of_mem_allWordsOfLen hmem, hcnt, fun i hi hfi => ?_, fun _ => hcomb⟩
            rcases hsub i hi with hf | ht
            · rw [hf] at hfi; cases hfi
            · rwa [hTruthAt i hi] at ht
        rcases hExFlags with ⟨flags, hflen, hcnt, hsub, hcomb⟩
        -- Build packed witness `W` from `flags` and per-index witnesses via `Classical.choose`.
        let blockFor (i : Fin m) : Word :=
          if hfi : flags.getD i.val false = true then
            let wA := Classical.choose ((hvA (Q.makeQuery x i.val)).mp (hsub i.val i.isLt hfi))
            wA ++ List.replicate (blk - wbA.eval (Q.makeQuery x i.val).length) false
          else
            List.replicate blk false
        have hBlkLen : ∀ i : Fin m, (blockFor i).length = blk := by
          intro i
          dsimp only [blockFor]
          split_ifs with hfi
          · have hspec := Classical.choose_spec
              ((hvA (Q.makeQuery x i.val)).mp (hsub i.val i.isLt hfi))
            have hqiCap := Q.makeQuery_length_le x i.isLt hxLeZ
            have hwbLe : wbA.eval (Q.makeQuery x i.val).length ≤ blk :=
              le_trans (wbA.eval_mono hqiCap) (wbA.eval_comp_le Q.queryLenCap z.length)
            simp [hspec.1]; omega
          · simp
        have hsumRep : ∀ a b : Nat, (List.replicate a b).sum = a * b := by
          intro a b
          induction a with
          | zero => simp
          | succ a iha => simp [List.replicate_succ, iha, Nat.succ_mul]; omega
        let blocks := (List.ofFn blockFor).flatten
        have hBlocksLen : blocks.length = m * blk := by
          dsimp only [blocks]
          rw [List.length_flatten]
          have hmap : (List.ofFn blockFor).map List.length = List.replicate m blk := by
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp [hBlkLen]
          rw [hmap, hsumRep]
        let W := flags ++ blocks ++ List.replicate (wbTotal.eval z.length - (m + m * blk)) false
        have hWlen : W.length = wbTotal.eval z.length := by
          simp [W, hflen, hBlocksLen]; omega
        have hWtake : W.take m = flags := by
          dsimp only [W]
          rw [List.append_assoc, ← hflen, List.take_left]
        have hWblk : ∀ (i : Fin m), (W.drop (m + i.val * blk)).take blk = blockFor i := by
          intro i
          have hdropM : W.drop m =
              blocks ++ List.replicate (wbTotal.eval z.length - (m + m * blk)) false := by
            dsimp only [W]
            rw [List.append_assoc, ← hflen, List.drop_left]
          rw [← List.drop_drop, hdropM]
          have hSplit : blocks = (List.ofFn (fun j : Fin i.val =>
              blockFor ⟨j.val, lt_trans j.isLt i.isLt⟩)).flatten ++
              blockFor i ++
              (List.ofFn (fun j : Fin (m - i.val - 1) =>
                blockFor ⟨i.val + 1 + j.val, by omega⟩)).flatten := by
            dsimp only [blocks]
            have hList : List.ofFn blockFor =
                List.ofFn (fun j : Fin i.val => blockFor ⟨j.val, lt_trans j.isLt i.isLt⟩) ++
                [blockFor i] ++
                List.ofFn (fun j : Fin (m - i.val - 1) =>
                  blockFor ⟨i.val + 1 + j.val, by omega⟩) := by
              apply List.ext_getElem
              · simp; omega
              · intro j hj1 hj2
                simp only [List.getElem_ofFn]
                by_cases h1 : j < i.val
                · rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_left (by simp [h1])]
                  simp
                · by_cases h2 : j = i.val
                  · subst h2
                    rw [List.getElem_append_left (by simp),
                      List.getElem_append_right (by simp)]
                    simp
                  · rw [List.getElem_append_right (by simp; omega)]
                    simp only [List.length_append, List.length_ofFn, List.length_singleton,
                      List.getElem_ofFn]
                    congr 1; apply Fin.ext; dsimp; omega
            rw [hList, List.flatten_append, List.flatten_append, List.flatten_singleton]
          have hPreLen : (List.ofFn (fun j : Fin i.val =>
              blockFor ⟨j.val, lt_trans j.isLt i.isLt⟩)).flatten.length = i.val * blk := by
            rw [List.length_flatten]
            have hm : (List.ofFn (fun j : Fin i.val =>
                blockFor ⟨j.val, lt_trans j.isLt i.isLt⟩)).map List.length =
                List.replicate i.val blk := by
              apply List.ext_getElem (by simp)
              intro j _ _; simp [hBlkLen]
            rw [hm, hsumRep]
          rw [hSplit, List.append_assoc, List.append_assoc, ← hPreLen, List.drop_left,
            ← hBlkLen i, List.take_left]
        refine ⟨W, hWlen, (hvCensusIff W hWlen).mpr ?_⟩
        refine ⟨by rw [hWtake]; exact hcnt, fun i hi hWi => ?_, by rw [hWtake]; exact hcomb⟩
        have hfi : flags.getD i false = true := by
          have h1 : (W.take m).getD i false = W.getD i false := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
            simp [hi]
          rwa [← hWtake, h1]
        have hqiCap := Q.makeQuery_length_le x hi hxLeZ
        have hwbLe : wbA.eval (Q.makeQuery x i).length ≤ blk :=
          le_trans (wbA.eval_mono hqiCap) (wbA.eval_comp_le Q.queryLenCap z.length)
        have htakeBlk : (W.drop (m + i * blk)).take (wbA.eval (Q.makeQuery x i).length) =
            ((W.drop (m + i * blk)).take blk).take (wbA.eval (Q.makeQuery x i).length) := by
          rw [List.take_take, Nat.min_eq_left hwbLe]
        rw [htakeBlk, hWblk ⟨i, hi⟩]
        dsimp only [blockFor]
        split_ifs
        have hspec := Classical.choose_spec ((hvA (Q.makeQuery x i)).mp (hsub i hi hfi))
        have htake : (Classical.choose ((hvA (Q.makeQuery x i)).mp (hsub i hi hfi)) ++
            List.replicate (blk - wbA.eval (Q.makeQuery x i).length) false).take
            (wbA.eval (Q.makeQuery x i).length) =
            Classical.choose ((hvA (Q.makeQuery x i)).mp (hsub i hi hfi)) := by
          conv_lhs => arg 1; rw [← hspec.1]
          exact List.take_left
        rw [htake]
        exact hspec.2
      · rintro ⟨W, hWlen, hv⟩
        obtain ⟨hcnt, hwits, hcomb⟩ := (hvCensusIff W hWlen).mp hv
        let flags := W.take m
        have hflen : flags.length = m := by
          simp only [flags, List.length_take, hWlen]
          have hmLe : m ≤ wbTotal.eval (tag :: rest).length := by
            change m ≤ wbTotal.eval z.length; omega
          omega
        have hsub : ∀ i < m, flags.getD i false = true → truth.getD i false = true := by
          intro i hi hfi
          have hWi : W.getD i false = true := by
            have h1 : (W.take m).getD i false = W.getD i false := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
              simp [hi]
            rwa [← h1]
          rw [hTruthAt i hi, hvA (Q.makeQuery x i)]
          have hqiCap := Q.makeQuery_length_le x hi hxLeZ
          have hwbLe : wbA.eval (Q.makeQuery x i).length ≤ blk :=
            le_trans (wbA.eval_mono hqiCap) (wbA.eval_comp_le Q.queryLenCap z.length)
          have hbound : m + i * blk + wbA.eval (Q.makeQuery x i).length ≤ W.length := by
            have h1 : (i + 1) * blk ≤ m * blk := Nat.mul_le_mul_right blk hi
            nlinarith
          refine ⟨(W.drop (m + i * blk)).take (wbA.eval (Q.makeQuery x i).length), ?_,
            hwits i hi hWi⟩
          simp [List.length_take, List.length_drop]; omega
        cases tag with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq]
          have hle : flags.count true ≤ truth.count true := by
            have hpt : ∀ i : Nat, flags.getD i false = true → truth.getD i false = true := by
              intro i hi
              have hilt : i < m := by
                by_contra hge
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
                cases hi
              exact hsub i hilt hi
            rw [count_true_eq_filter_range flags, count_true_eq_filter_range truth, hflen]
            have htl : truth.length = m := by simp [truth]; rfl
            rw [htl]
            have hmono : ∀ (l : List Nat),
                (l.filter (fun i => flags.getD i false)).length ≤
                  (l.filter (fun i => truth.getD i false)).length := by
              intro l
              induction l with
              | nil => simp
              | cons a as ihl =>
                simp only [List.filter_cons]
                cases hf : flags.getD a false with
                | false =>
                  cases truth.getD a false with
                  | false => exact ihl
                  | true =>
                    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                    omega
                | true =>
                  rw [hpt a hf]
                  simp only [↓reduceIte, List.length_cons]
                  omega
            exact hmono (List.range m)
          exact le_trans hcnt hle
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
            Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
            Bool.or_eq_true, Bool.not_eq_true']
          refine ⟨flags, ?_, ⟨⟨hcnt, fun i hi => ?_⟩, hcomb rfl⟩⟩
          · rw [← hflen]; exact mem_allWordsOfLen
          · cases hfi : flags.getD i false with
            | false => left; rfl
            | true => right; exact hsub i hi hfi
    · have hkOffGt : ¬ (2 * lx + 2 ≤ z.length) := by simp [z]; omega
      change (if 2 * lx + 1 ≤ rest.length then _ else false) = true ↔ _
      rw [ite_eq_right_of_eq_false _ _ (eq_false hwf)]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro W _
      dsimp only [vCensus, kOff, lenX]
      simp only [WordProg.eval, NatExpr.eval, Bool.and_eq_true]
      intro ⟨⟨_, hbad⟩, _⟩
      exact hkOffGt (of_decide_eq_true hbad)

/-- MSB-first binary search key lemma: for `c < 2 ^ R` and `t < R`, the probe value formed by
copying bits above `p = R - 1 - t` from `c`, setting bit `p` to `1`, and zeroing bits below `p`
is `≤ c` iff `c.testBit p = true`. -/
theorem msb_probe_le_iff_testBit {R c t : Nat} (hc : c < 2 ^ R) (ht : t < R) :
    let p := R - 1 - t
    let probe := natOfBits (List.ofFn fun r : Fin R =>
      if p < r.val then c.testBit r.val else if r.val = p then true else false)
    probe ≤ c ↔ c.testBit p = true := by
  intro p probe
  have hp : p < R := by omega
  let hi := (c / 2 ^ (p + 1)) * 2 ^ (p + 1)
  have hprobeEq : probe = hi + 2 ^ p := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_natOfBits]
    have hhiBit : (hi + 2 ^ p).testBit j =
        if j < p then false else if j = p then true else c.testBit j := by
      have hdecomp : hi + 2 ^ p = 2 ^ p + (c / 2 ^ (p + 1)) * 2 ^ (p + 1) := by ring
      rw [hdecomp]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hjp : j < p
      · simp only [hjp, ↓reduceIte]
        have h1 : 2 ^ p = 2 ^ j * (2 * 2 ^ (p - j - 1)) := by
          have : p = j + (1 + (p - j - 1)) := by omega
          conv_lhs => rw [this, pow_add, pow_add, pow_one]
        have h2 : 2 ^ (p + 1) = 2 ^ j * (2 * 2 ^ (p - j)) := by
          have : p + 1 = j + (1 + (p - j)) := by omega
          conv_lhs => rw [this, pow_add, pow_add, pow_one]
        have hdiv : (2 ^ p + c / 2 ^ (p + 1) * 2 ^ (p + 1)) / 2 ^ j =
            2 * (2 ^ (p - j - 1) + c / 2 ^ (p + 1) * 2 ^ (p - j)) := by
          have hfact : 2 ^ p + c / 2 ^ (p + 1) * 2 ^ (p + 1) =
              2 ^ j * (2 * (2 ^ (p - j - 1) + c / 2 ^ (p + 1) * 2 ^ (p - j))) := by
            rw [h1, h2]; ring
          rw [hfact, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
        rw [hdiv, Nat.and_comm 1, Nat.and_one_is_mod, Nat.mul_mod_right]
        rfl
      · by_cases hjeq : j = p
        · rw [hjeq]
          simp only [Nat.lt_irrefl, ↓reduceIte]
          have hfact : 2 ^ p + c / 2 ^ (p + 1) * 2 ^ (p + 1) =
              2 ^ p * (1 + 2 * (c / 2 ^ (p + 1))) := by
            rw [pow_succ]; ring
          rw [hfact, Nat.mul_div_cancel_left _ (Nat.two_pow_pos p), Nat.and_comm 1,
            Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
          rfl
        · have hjgt : p + 1 ≤ j := by omega
          simp only [hjp, hjeq, ↓reduceIte]
          have hpow : 2 ^ j = 2 ^ (p + 1) * 2 ^ (j - (p + 1)) := by
            rw [← pow_add, Nat.add_sub_of_le hjgt]
          rw [hpow, ← Nat.div_div_eq_div_mul]
          have hdiv1 : (2 ^ p + c / 2 ^ (p + 1) * 2 ^ (p + 1)) / 2 ^ (p + 1) =
              c / 2 ^ (p + 1) := by
            have hlt : 2 ^ p < 2 ^ (p + 1) := by rw [pow_succ]; have := Nat.two_pow_pos p; omega
            rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos (p + 1)), Nat.div_eq_of_lt hlt,
              Nat.zero_add]
          rw [hdiv1, Nat.div_div_eq_div_mul]
    rw [hhiBit]
    by_cases hjR : j < R
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjR])]
      simp only [Option.getD_some, List.getElem_ofFn]
      by_cases h1 : j < p
      · have h2 : ¬ (p < j) := by omega
        have h3 : j ≠ p := by omega
        simp [h1, h2, h3]
      · by_cases h2 : j = p
        · subst h2; simp
        · have h3 : p < j := by omega
          simp [h1, h2, h3]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      simp only [Option.getD_none]
      have h1 : ¬ (j < p) := by omega
      have h2 : j ≠ p := by omega
      simp only [h1, h2, ↓reduceIte]
      symm
      exact Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hprobeEq]
  have hModDecomp : c = hi + c % 2 ^ (p + 1) := by
    dsimp only [hi]
    rw [mul_comm, Nat.div_add_mod]
  have hModLt : c % 2 ^ (p + 1) < 2 * 2 ^ p := by
    have := Nat.mod_lt c (Nat.two_pow_pos (p + 1))
    rw [pow_succ] at this
    omega
  have hTestBitIff : c.testBit p = true ↔ 2 ^ p ≤ c % 2 ^ (p + 1) := by
    have hdiv : c / 2 ^ p = 2 * (c / 2 ^ (p + 1)) + (c % 2 ^ (p + 1)) / 2 ^ p := by
      have h2p : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
      have h1 : c = (c % 2 ^ (p + 1)) + (c / 2 ^ (p + 1)) * (2 * 2 ^ p) := by
        rw [← h2p, mul_comm (c / 2 ^ (p + 1)), add_comm]
        exact (Nat.div_add_mod c (2 ^ (p + 1))).symm
      conv_lhs => rw [h1]
      have h2 : (c / 2 ^ (p + 1)) * (2 * 2 ^ p) = (2 * (c / 2 ^ (p + 1))) * 2 ^ p := by ring
      rw [h2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos p)]
      omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm 1, Nat.and_one_is_mod,
      Nat.mul_add_mod_self_left, bne_iff_ne, ne_eq]
    by_cases hge : 2 ^ p ≤ c % 2 ^ (p + 1)
    · have hq : (c % 2 ^ (p + 1)) / 2 ^ p = 1 := by
        have hlt2 : (c % 2 ^ (p + 1)) / 2 ^ p < 2 :=
          Nat.div_lt_of_lt_mul (by linarith)
        have hge1 : 1 ≤ (c % 2 ^ (p + 1)) / 2 ^ p :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos p)).mpr (by simpa using hge)
        omega
      simp [hge, hq]
    · have hq : (c % 2 ^ (p + 1)) / 2 ^ p = 0 := Nat.div_eq_of_lt (by omega)
      simp [hge, hq]
  rw [hTestBitIff]
  omega

/-- `P_{||}^{NP} ⊆ P^{NP[O(log n)]}`: every polynomial parallel sweep of `NP` queries reduces to
`O(log n)` adaptive binary-search queries to `censusOracle A Q ∈ NP`. -/
theorem inPParNP_subset_inPNPLog {L : Lang} (hL : InPParNP L) : InPNPLog L := by
  rcases hL with ⟨A, hA, Q, hQ⟩
  let A' := censusOracle A Q
  have hA' : InNP A' := censusOracle_inNP hA Q
  let RBound : LogBound := Q.numQueries.logUpper
  let lb : LogBound := RBound.add (LogBound.const 1)
  let rExpr : NatExpr := .logBound RBound .inLen
  -- Query `t` (`0 ≤ t ≤ R`) has length `1 + (2 * n + 1 + R)`.
  -- env in `queryBit` is `[j, t]`.
  let jInPair : NatExpr := .sub (.var 0) (.const 1)
  let rIdx : NatExpr := .sub jInPair (.add (.mul (.const 2) .inLen) (.const 1))
  let pivotExpr : NatExpr := .sub (.sub rExpr (.const 1)) (.var 1)
  let qBitProg : WordProg :=
    .ite (.eq (.var 0) (.const 0))
      (.eq (.var 1) rExpr)
      (.ite (.le (.add jInPair (.const 1)) .inLen)
        (.const true)
        (.ite (.eq jInPair .inLen)
          (.const false)
          (.ite (.le (.add jInPair (.const 1)) (.add (.mul (.const 2) .inLen) (.const 1)))
            (.inBit (.sub jInPair (.add .inLen (.const 1))))
            (.ite (.eq (.var 1) rExpr)
              (.witBit (.sub (.sub rExpr (.const 1)) rIdx))
              (.ite (.le (.add pivotExpr (.const 1)) rIdx)
                (.witBit (.sub (.sub rExpr (.const 1)) rIdx))
                (.eq rIdx pivotExpr))))))
  let P_bs : OracleWordProg :=
    { queryLen := .add (.const 1) (.add (.add (.mul (.const 2) .inLen) (.const 1)) rExpr)
      queryBit := qBitProg
      finalize := .witBit rExpr }
  refine ⟨A', hA', P_bs, lb, fun x => ?_⟩
  let m := Q.numQueries.eval x.length
  let R := RBound.eval x.length
  let truth := (Q.queryList x).map A
  let cStar := truth.count true
  have hRPos : m < 2 ^ R := by
    have h1 := Q.numQueries.log2_eval_succ_le x.length
    have h2 : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have h3 : 2 ^ (Nat.log 2 (m + 1) + 1) ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) h1
    omega
  have hcStarLt : cStar < 2 ^ R := by
    have h1 : cStar ≤ truth.length := List.count_le_length
    have h2 : truth.length = m := by simp [truth, m]
    omega
  have hlbEq : lb.eval x.length = R + 1 := by
    dsimp only [lb, R]
    rw [LogBound.eval_add]
    simp [LogBound.eval, LogBound.const]
  -- Helper: shape of `P_bs.makeQuery x hist t` for `t < R` and `t = R`.
  have hMakeQuery : ∀ (hist : Word) (t : Nat), t ≤ R →
      P_bs.makeQuery x hist t =
        (decide (t = R)) :: pairWord x (List.ofFn fun r : Fin R =>
          if t = R then hist.getD (R - 1 - r.val) false
          else if R - 1 - t < r.val then hist.getD (R - 1 - r.val) false
          else decide (r.val = R - 1 - t)) := by
    intro hist t _
    unfold OracleWordProg.makeQuery
    apply List.ext_getElem
    · simp [P_bs, NatExpr.eval, rExpr, R, pairWord_length]; omega
    · intro j hj1 hj2
      simp only [List.getElem_ofFn]
      cases j with
      | zero =>
        simp [P_bs, qBitProg, WordProg.eval, NatExpr.eval, rExpr, R]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        let kBits := List.ofFn fun r : Fin R =>
          if t = R then hist.getD (R - 1 - r.val) false
          else if R - 1 - t < r.val then hist.getD (R - 1 - r.val) false
          else decide (r.val = R - 1 - t)
        have hgetL : (pairWord x kBits).getD j' false =
            (pairWord x kBits)[j']'(by
              simp only [List.length_cons] at hj2; dsimp only [kBits]; omega) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by
              simp only [List.length_cons] at hj2; dsimp only [kBits]; omega)]
          rfl
        rw [← hgetL, getD_pairWord]
        dsimp only [P_bs, qBitProg, jInPair, rIdx, pivotExpr, rExpr]
        simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, Nat.add_sub_cancel]
        by_cases h1 : j' < x.length
        · have hle : j' + 1 ≤ x.length := h1
          simp [h1, hle]
        · have hnle : ¬ (j' + 1 ≤ x.length) := by omega
          simp only [h1, hnle, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : j' = x.length
          · simp [h2]
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : j' < 2 * x.length + 1
            · have hle3 : j' + 1 ≤ 2 * x.length + 1 := h3
              simp [h3, hle3]
            · have hnle3 : ¬ (j' + 1 ≤ 2 * x.length + 1) := by omega
              simp only [h3, hnle3, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hrLt : j' - (2 * x.length + 1) < R := by
                simp only [List.length_cons, pairWord_length, List.length_ofFn] at hj2
                omega
              conv_rhs =>
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by simp [kBits, hrLt])]
                simp only [Option.getD_some, kBits, List.getElem_ofFn]
              dsimp only [R] at hrLt ⊢
              by_cases htR : t = RBound.eval x.length
              · simp [htR]
              · simp only [htR, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases hgt : RBound.eval x.length - 1 - t < j' - (2 * x.length + 1)
                · have hleP : RBound.eval x.length - 1 - t + 1 ≤ j' - (2 * x.length + 1) := hgt
                  simp [hgt, hleP]
                · have hnleP : ¬ (RBound.eval x.length - 1 - t + 1 ≤ j' - (2 * x.length + 1)) := by
                    omega
                  simp [hgt, hnleP]
  -- MSB-first induction: after `t ≤ R` queries, `evalAnswers` equals top `t` bits of `cStar`.
  have hInv : ∀ (t : Nat), t ≤ R →
      P_bs.evalAnswers A' x t = List.ofFn (fun i : Fin t => cStar.testBit (R - 1 - i.val)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hprev := ih (Nat.le_of_succ_le ht)
      simp only [OracleWordProg.evalAnswers, hprev]
      have hne : t ≠ R := by omega
      rw [hMakeQuery _ t (Nat.le_of_succ_le ht)]
      simp only [hne, decide_false, ↓reduceIte]
      have hBitsEq : (List.ofFn fun r : Fin R =>
          if R - 1 - t < r.val then
            (List.ofFn fun i : Fin t => cStar.testBit (R - 1 - i.val)).getD (R - 1 - r.val) false
          else decide (r.val = R - 1 - t)) =
        (List.ofFn fun r : Fin R =>
          if R - 1 - t < r.val then cStar.testBit r.val
          else if r.val = R - 1 - t then true else false) := by
        apply List.ext_getElem (by simp)
        intro r hr1 hr2
        simp only [List.getElem_ofFn]
        by_cases hgt : R - 1 - t < r
        · simp only [hgt, ↓reduceIte]
          have hltT : R - 1 - r < t := by
            simp only [List.length_ofFn] at hr1; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hltT])]
          simp only [Option.getD_some, List.getElem_ofFn]
          have hidx : R - 1 - (R - 1 - r) = r := by
            simp only [List.length_ofFn] at hr1; omega
          rw [hidx]
        · simp only [hgt, ↓reduceIte]
          by_cases heq : r = R - 1 - t <;> simp [heq]
      rw [hBitsEq]
      dsimp only [A']
      rw [censusOracle_false]
      have hProbe := msb_probe_le_iff_testBit hcStarLt ht
      have hAnsBit : decide (natOfBits (List.ofFn fun r : Fin R =>
            if R - 1 - t < r.val then cStar.testBit r.val
            else if r.val = R - 1 - t then true else false) ≤ truth.count true) =
          cStar.testBit (R - 1 - t) := by
        cases hcb : cStar.testBit (R - 1 - t) with
        | true => exact decide_eq_true (hProbe.mpr hcb)
        | false =>
          rw [decide_eq_false_iff_not]
          intro hle
          have := hProbe.mp hle
          rw [hcb] at this
          cases this
      rw [hAnsBit]
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_ofFn]
      by_cases hi : i < t
      · rw [List.getElem_append_left (by simp [hi])]
        simp
      · have hieq : i = t := by simp only [List.length_ofFn] at hi2; omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        simp
  -- Final step `t = R`: query `true :: pairWord x (bitsOfNat R cStar)` returns `Q.eval A x = L x`.
  unfold OracleWordProg.eval
  rw [hlbEq]
  simp only [OracleWordProg.evalAnswers, hInv R le_rfl]
  rw [hMakeQuery _ R le_rfl]
  simp only [decide_true, ↓reduceIte]
  have hFullBits : (List.ofFn fun r : Fin R =>
      (List.ofFn fun i : Fin R => cStar.testBit (R - 1 - i.val)).getD (R - 1 - r.val) false) =
      bitsOfNat R cStar := by
    apply List.ext_getElem (by simp)
    intro r hr1 hr2
    simp only [List.getElem_ofFn, bitsOfNat]
    have hltR : R - 1 - r < R := by simp only [List.length_ofFn] at hr1; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hltR])]
    simp only [Option.getD_some, List.getElem_ofFn]
    have hidx : R - 1 - (R - 1 - r) = r := by simp only [List.length_ofFn] at hr1; omega
    rw [hidx]
  rw [hFullBits]
  have hNatEq : natOfBits (bitsOfNat R cStar) = truth.count true := natOfBits_bitsOfNat hcStarLt
  dsimp only [A']
  rw [censusOracle_true_exact A Q x (bitsOfNat R cStar) hNatEq, hQ x]
  dsimp only [P_bs, rExpr]
  simp only [WordProg.eval, NatExpr.eval, R]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

/-- **Flagship Theorem 2 (Allender–Wilson 1990):**
Width-bounded, constant-oracle-depth reductions to `NP` (`InWidthDepthRedNP`), parallel `NP`
queries (`P_{||}^{NP}`), and logarithmic-query binary search over `NP` (`P^{NP[O(log n)]}`,
`Θ_2^P`) coincide identically, with exact `Nat.log 2 (m + 1) + 1` binary-search threshold
convergence. -/
theorem aw90_binary_search_width_depth_char (L : Lang) :
    (InWidthDepthRedNP L ↔ InPNPLog L) ∧ (InPNPLog L ↔ InPParNP L) := by
  have hPar : InPNPLog L ↔ InPParNP L := ⟨inPNPLog_subset_inPParNP, inPParNP_subset_inPNPLog⟩
  exact ⟨(inWidthDepthRedNP_iff_inPParNP L).trans hPar.symm, hPar⟩

/-! ## Section 4: Flagship Theorem 3 — Strict Width Hierarchy and Adaptive Separation -/

/-- `P^{A[O(1)]} ⊆ P^{A[O(log n)]}` for every oracle `A`. -/
theorem inPWithConst_subset_inPWithLog {A L : Lang} (hL : InPWithConst A L) :
    InPWithLog A L := by
  rcases hL with ⟨P, k, hP⟩
  exact ⟨P, LogBound.const k, fun x => by simpa [LogBound.eval, LogBound.const] using hP x⟩

/-- Transport an `AC0Width` circuit family along an extensional equality of width functions. -/
def AC0Width.castWidth {w₁ w₂ : Nat → Nat} (h : w₁ = w₂) (F : AC0Width w₁) : AC0Width w₂ :=
  h ▸ F

/-- Evaluating a width-transported `AC0Width` circuit agrees with the original circuit. -/
theorem AC0Width.castWidth_eval {w₁ w₂ : Nat → Nat} (h : w₁ = w₂) (F : AC0Width w₁)
    (A : Lang) (x : Word) :
    ((F.castWidth h).circuit x.length).eval A x = (F.circuit x.length).eval A x := by
  subst h; rfl

/-- `AC^0(A)_{O(1)} ⊆ AC^0(A)_{O(log n)}` for every oracle `A`. -/
theorem inAC0ConstWidth_subset_inAC0LogWidth {A L : Lang} (hL : InAC0ConstWidth A L) :
    InAC0LogWidth A L := by
  rcases hL with ⟨w0, F, hF⟩
  have hfn : (fun _ : Nat => w0) = (LogBound.const w0).eval := by
    funext n; simp [LogBound.eval, LogBound.const]
  exact ⟨LogBound.const w0, F.castWidth hfn, fun x => by rw [F.castWidth_eval hfn, hF x]⟩

/-- Concrete `(n + 1)`-query adaptive pointer-chasing program: on input `x` of length `n`,
rounds `0..n-1` query `false :: pairWord (replicate n false) hist`, and round `n` queries
`true :: pairWord (replicate n false) hist` and outputs its answer bit. -/
def chainProg : OracleWordProg :=
  let jInPair : NatExpr := .sub (.var 0) (.const 1)
  { queryLen := .add (.const 1) (.add (.add (.mul (.const 2) .inLen) (.const 1)) .witLen)
    queryBit :=
      .ite (.eq (.var 0) (.const 0))
        (.eq (.var 1) .inLen)
        (.ite (.le (.add jInPair (.const 1)) .inLen)
          (.const true)
          (.ite (.eq jInPair .inLen)
            (.const false)
            (.ite (.le (.add jInPair (.const 1)) (.add (.mul (.const 2) .inLen) (.const 1)))
              (.const false)
              (.witBit (.sub jInPair (.add (.mul (.const 2) .inLen) (.const 1)))))))
    finalize := .witBit .inLen }

/-- Adaptive pointer-chasing language relative to oracle `A`. -/
def adaptiveChain (A : Lang) : Lang :=
  fun x => chainProg.eval A x (x.length + 1)

/-- `adaptiveChain A ∈ P^A` (`InPWith A`) for every oracle `A`. -/
theorem adaptiveChain_inPWith (A : Lang) : InPWith A (adaptiveChain A) :=
  ⟨chainProg, PolyBound.idPlusOne, fun x => by simp [adaptiveChain, PolyBound.eval_idPlusOne]⟩

/-- Exact query shape of `chainProg.makeQuery x hist t`. -/
theorem chainProg_makeQuery (x hist : Word) (t : Nat) :
    chainProg.makeQuery x hist t =
      decide (t = x.length) :: pairWord (List.replicate x.length false) hist := by
  unfold OracleWordProg.makeQuery
  apply List.ext_getElem
  · simp [chainProg, NatExpr.eval, pairWord_length]; omega
  · intro j hj1 hj2
    simp only [List.getElem_ofFn]
    cases j with
    | zero => simp [chainProg, WordProg.eval, NatExpr.eval]
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have hj'Lt : j' < (pairWord (List.replicate x.length false) hist).length := by
        simp only [List.length_cons] at hj2; omega
      have hgetL : (pairWord (List.replicate x.length false) hist).getD j' false =
          (pairWord (List.replicate x.length false) hist)[j']'hj'Lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'Lt]; rfl
      rw [← hgetL, getD_pairWord]
      simp only [chainProg, WordProg.eval, NatExpr.eval, List.getD_cons_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_sub_cancel, List.length_replicate]
      by_cases h1 : j' < x.length
      · have hle : j' + 1 ≤ x.length := h1; simp [h1, hle]
      · have hnle : ¬ (j' + 1 ≤ x.length) := by omega
        simp only [h1, hnle, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : j' = x.length
        · simp [h2]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : j' < 2 * x.length + 1
          · have hle3 : j' + 1 ≤ 2 * x.length + 1 := h3
            simp only [h3, hle3, decide_true, ↓reduceIte]
            rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
            split_ifs <;> rfl
          · have hnle3 : ¬ (j' + 1 ≤ 2 * x.length + 1) := by omega
            simp [h3, hnle3]

/-- If `A` answers every prefix query `false :: pairWord (replicate n false) (h.take t)` (`t < n`)
with `h.getD t false`, then `adaptiveChain A (replicate n false) = A (true :: pairWord (replicate n false) h)`. -/
theorem adaptiveChain_follow (A : Lang) {n : Nat} {h : Word} (hh : h.length = n)
    (hpre : ∀ t < n, A (false :: pairWord (List.replicate n false) (h.take t)) = h.getD t false) :
    adaptiveChain A (List.replicate n false) =
      A (true :: pairWord (List.replicate n false) h) := by
  let x := List.replicate n false
  have hxLen : x.length = n := List.length_replicate
  have hInv : ∀ t ≤ n, chainProg.evalAnswers A x t = h.take t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hprev := ih (Nat.le_of_succ_le ht)
      simp only [OracleWordProg.evalAnswers, hprev, chainProg_makeQuery, hxLen]
      have hne : t ≠ n := by omega
      simp only [hne, decide_false, hpre t ht]
      rw [List.take_succ_eq_append_getElem (by omega)]
      congr 2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  unfold adaptiveChain OracleWordProg.eval
  change chainProg.finalize.eval x (chainProg.evalAnswers A x (x.length + 1)) [] = _
  rw [hxLen]
  simp only [OracleWordProg.evalAnswers, hInv n le_rfl, chainProg_makeQuery, hxLen, decide_true]
  have htake : h.take n = h := by rw [← hh, List.take_length]
  rw [htake]
  simp only [chainProg, WordProg.eval, NatExpr.eval, hxLen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hh])]
  simp [hh]

/-- Unified target type for simultaneous diagonalization against all `L_{RST}`,
`P^{A[O(log n)]}`, and `P_{||}^A` machines. -/
inductive WidthTarget where
  -- Deterministic logspace RST machine.
  | rst (M : LogSpaceOracleProg)
  -- Logarithmic-query adaptive polynomial-time oracle machine.
  | logAd (P : OracleWordProg) (lb : LogBound)
  -- Parallel polynomial-time oracle machine.
  | par (Q : ParOracleWordProg)
  deriving DecidableEq

/-- Oracle-independent polynomial query pool of a `WidthTarget`. -/
def WidthTarget.pool : WidthTarget → Word → List Word
  | .rst M, x => M.rstQueryPool x
  | .logAd P lb, x => P.queryTree x (lb.eval x.length)
  | .par Q, x => Q.queryList x

/-- Polynomial upper bound on `(T.pool x).length`. -/
def WidthTarget.poolBound : WidthTarget → PolyBound
  | .rst M => M.widthBound.powPoly
  | .logAd _ lb => lb.powPoly
  | .par Q => Q.numQueries

/-- Cardinality of `T.pool x` is bounded by `T.poolBound.eval x.length`. -/
theorem WidthTarget.pool_length_le (T : WidthTarget) (x : Word) :
    (T.pool x).length ≤ T.poolBound.eval x.length := by
  cases T with
  | rst M => exact (M.rstQueryPool_length x).2
  | logAd P lb => exact (adaptive_log_queryTree_poly P lb x).2
  | par Q => simp [WidthTarget.pool, WidthTarget.poolBound]

/-- Evaluate a `WidthTarget` on `(A, x)`. -/
def WidthTarget.eval : WidthTarget → Lang → Word → Bool
  | .rst M, A, x => M.eval A x
  | .logAd P lb, A, x => P.eval A x (lb.eval x.length)
  | .par Q, A, x => Q.eval A x

/-- Oracle congruence for `WidthTarget` on its oracle-independent `pool`. -/
theorem WidthTarget.eval_congr (T : WidthTarget) (A B : Lang) (x : Word)
    (h : ∀ q ∈ T.pool x, A q = B q) : T.eval A x = T.eval B x := by
  cases T with
  | rst M => exact M.eval_congr A B x h
  | logAd P lb => exact P.eval_congr A B x (lb.eval x.length) h
  | par Q => exact Q.eval_congr A B x h

/-- Injectively encode `WidthTarget` into `Nat`. -/
def encWidthTarget : WidthTarget → Nat
  | .rst M =>
      Nat.pair 0 (Nat.pair (encLog M.widthBound) (Nat.pair (encPoly M.stepBound)
        (Nat.pair M.initState (Nat.pair (encNatExpr M.queryLen) (Nat.pair (encLocalExpr M.askQuery)
          (Nat.pair (encLocalExpr M.queryBit) (Nat.pair (encLocalExpr M.nextStateBit)
            (encLocalExpr M.acceptProg))))))))
  | .logAd P lb =>
      Nat.pair 1 (Nat.pair (encNatExpr P.queryLen) (Nat.pair (encWordProg P.queryBit)
        (Nat.pair (encWordProg P.finalize) (encLog lb))))
  | .par Q =>
      Nat.pair 2 (Nat.pair (encPoly Q.numQueries) (Nat.pair (encNatExpr Q.queryLen)
        (Nat.pair (encWordProg Q.queryBit) (encWordProg Q.combine))))

/-- `encWidthTarget` is injective. -/
theorem encWidthTarget_inj : Function.Injective encWidthTarget := by
  intro a b h
  cases a with
  | rst M1 =>
    cases b with
    | rst M2 =>
      cases M1; cases M2
      simp only [encWidthTarget, Nat.pair_eq_pair, true_and] at h
      rcases h with ⟨hw, hs, rfl, hq, ha, hqb, hn, hac⟩
      rw [encLog_inj hw, encPoly_inj hs, encNatExpr_inj hq, encLocalExpr_inj ha,
        encLocalExpr_inj hqb, encLocalExpr_inj hn, encLocalExpr_inj hac]
    | logAd _ _ => simp [encWidthTarget, Nat.pair_eq_pair] at h
    | par _ => simp [encWidthTarget, Nat.pair_eq_pair] at h
  | logAd P1 l1 =>
    cases b with
    | rst _ => simp [encWidthTarget, Nat.pair_eq_pair] at h
    | logAd P2 l2 =>
      cases P1; cases P2
      simp only [encWidthTarget, Nat.pair_eq_pair, true_and] at h
      rcases h with ⟨hq, hqb, hf, hl⟩
      rw [encNatExpr_inj hq, encWordProg_inj hqb, encWordProg_inj hf, encLog_inj hl]
    | par _ => simp [encWidthTarget, Nat.pair_eq_pair] at h
  | par Q1 =>
    cases b with
    | rst _ => simp [encWidthTarget, Nat.pair_eq_pair] at h
    | logAd _ _ => simp [encWidthTarget, Nat.pair_eq_pair] at h
    | par Q2 =>
      cases Q1; cases Q2
      simp only [encWidthTarget, Nat.pair_eq_pair, true_and] at h
      rcases h with ⟨hn, hq, hqb, hc⟩
      rw [encPoly_inj hn, encNatExpr_inj hq, encWordProg_inj hqb, encWordProg_inj hc]

/-- Fixed surjection enumerating all `WidthTarget`s via the inverse of `encWidthTarget`. -/
noncomputable def enumWidthTarget (k : Nat) : WidthTarget :=
  letI := Classical.propDecidable (∃ t : WidthTarget, encWidthTarget t = k)
  if h : ∃ t : WidthTarget, encWidthTarget t = k then
    Classical.choose h
  else
    .logAd chainProg (LogBound.const 0)

/-- Surjectivity of `enumWidthTarget`. -/
theorem enumWidthTarget_surj : Function.Surjective enumWidthTarget := by
  intro t
  refine ⟨encWidthTarget t, ?_⟩
  unfold enumWidthTarget
  split_ifs with h
  · exact encWidthTarget_inj (Classical.choose_spec h)
  · exact absurd ⟨t, rfl⟩ h

/-- Explicit witness length `pickDiagLen p N ≥ N` such that `p.eval n < 2 ^ n`. -/
def pickDiagLen (p : PolyBound) (N : Nat) : Nat :=
  2 ^ (max (N + 2) (p.coeff + 2 * p.deg + 4)) - 1

/-- `pickDiagLen p N ≥ N` and `p.eval (pickDiagLen p N) < 2 ^ pickDiagLen p N`. -/
theorem pickDiagLen_spec (p : PolyBound) (N : Nat) :
    N ≤ pickDiagLen p N ∧ p.eval (pickDiagLen p N) < 2 ^ pickDiagLen p N := by
  let k := max (N + 2) (p.coeff + 2 * p.deg + 4)
  have hk4 : 4 ≤ k := by omega
  have hsq : ∀ m : Nat, 4 ≤ m → m * m ≤ 2 ^ m := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction r with
    | zero => decide
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 : (4 + (r + 1)) * (4 + (r + 1)) ≤ 2 * ((4 + r) * (4 + r)) := by nlinarith
      have h3 : 2 ^ (4 + (r + 1)) = 2 * 2 ^ (4 + r) := by
        rw [← Nat.add_assoc, pow_succ, mul_comm]
      omega
  have hkSq : k * k ≤ 2 ^ k := hsq k hk4
  have hpowPos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hkLeSq : k ≤ k * k := Nat.le_mul_self k
  have hnGeN : N ≤ 2 ^ k - 1 := by
    have : N + 2 ≤ k := le_max_left _ _
    omega
  have hltPow : p.coeff + k * p.deg ≤ 2 ^ k - 1 := by
    have h1 : p.coeff + 2 * p.deg + 4 ≤ k := le_max_right _ _
    have h2 : p.coeff + k * p.deg < k * k := by nlinarith
    omega
  refine ⟨hnGeN, ?_⟩
  unfold PolyBound.eval pickDiagLen
  have hsucc : 2 ^ k - 1 + 1 = 2 ^ k := by omega
  rw [hsucc, ← pow_mul]
  have hcLt : p.coeff < 2 ^ p.coeff := Nat.lt_two_pow_self
  have hmul : p.coeff * 2 ^ (k * p.deg) < 2 ^ p.coeff * 2 ^ (k * p.deg) :=
    Nat.mul_lt_mul_of_pos_right hcLt (Nat.two_pow_pos _)
  rw [← pow_add] at hmul
  exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) hltPow)

/-- All words in `allWordsOfLen n` are pairwise distinct. -/
theorem allWordsOfLen_nodup (n : Nat) : (allWordsOfLen n).Nodup := by
  induction n with
  | zero => simp [allWordsOfLen]
  | succ n ih =>
    simp only [allWordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb
    rw [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    simp

/-- Pigeonhole witness: if `pool.length < 2 ^ n`, there exists `h ∈ allWordsOfLen n` whose
terminal query `true :: pairWord (replicate n false) h` is outside `pool`. -/
theorem exists_unqueried_path (n : Nat) (pool : List Word) (hpool : pool.length < 2 ^ n) :
    ∃ h : Word, h.length = n ∧
      (true :: pairWord (List.replicate n false) h) ∉ pool := by
  by_contra hall
  push Not at hall
  let f : Word → Word := fun h => true :: pairWord (List.replicate n false) h
  have hfInj : Function.Injective f := by
    intro a b hab
    have h1 : pairWord (List.replicate n false) a = pairWord (List.replicate n false) b :=
      (List.cons.inj hab).2
    exact (pairWord_inj h1).2
  have hNodup : ((allWordsOfLen n).map f).Nodup := (allWordsOfLen_nodup n).map hfInj
  have hSub : ((allWordsOfLen n).map f) ⊆ pool := by
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨h, hh, rfl⟩
    exact hall h (length_of_mem_allWordsOfLen hh)
  have hCard : ((allWordsOfLen n).map f).toFinset.card ≤ pool.toFinset.card :=
    Finset.card_le_card (fun q hq => List.mem_toFinset.mpr (hSub (List.mem_toFinset.mp hq)))
  rw [List.toFinset_card_of_nodup hNodup, List.length_map, allWordsOfLen_length] at hCard
  have hPoolCard : pool.toFinset.card ≤ pool.length := List.toFinset_card_le pool
  omega

/-- Maximum word length in a list of words. -/
def maxWordLen (qs : List Word) : Nat :=
  qs.foldl (fun acc q => max acc q.length) 0

/-- Every word `q ∈ qs` has `q.length ≤ maxWordLen qs`. -/
theorem length_le_maxWordLen {qs : List Word} {q : Word} (hq : q ∈ qs) :
    q.length ≤ maxWordLen qs := by
  have hgen : ∀ (l : List Word) (acc : Nat), q ∈ l →
      q.length ≤ l.foldl (fun a w => max a w.length) acc := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons w ws ih =>
      intro acc h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · have hmono : ∀ (ls : List Word) (u : Nat), u ≤ ls.foldl (fun a x => max a x.length) u := by
          intro ls; induction ls with
          | nil => intro _; exact le_rfl
          | cons _ _ ihs =>
            intro u; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihs _)
        exact le_trans (le_max_right acc q.length) (hmono ws _)
      · exact ih (max acc w.length) hmem
  exact hgen qs 0 hq

/-- Rapidly growing stage lengths for diagonalization against `enumWidthTarget`. -/
noncomputable def diagStageLen : Nat → Nat
  | 0 => pickDiagLen (enumWidthTarget 0).poolBound 1
  | e + 1 =>
      let prevN := diagStageLen e
      let prevMax := maxWordLen ((enumWidthTarget e).pool (List.replicate prevN false))
      pickDiagLen (enumWidthTarget (e + 1)).poolBound (max (3 * prevN + 3) (prevMax + 1))

/-- `diagStageLen` grows by `> 3 * prevN + 2` and exceeds every prior pool query length. -/
theorem diagStageLen_step (e : Nat) :
    3 * diagStageLen e + 2 < diagStageLen (e + 1) ∧
    maxWordLen ((enumWidthTarget e).pool (List.replicate (diagStageLen e) false)) <
      diagStageLen (e + 1) ∧
    ((enumWidthTarget e).pool (List.replicate (diagStageLen e) false)).length <
      2 ^ diagStageLen e := by
  have hgt : ∀ k, ((enumWidthTarget k).pool (List.replicate (diagStageLen k) false)).length <
      2 ^ diagStageLen k := by
    intro k
    have hle := (enumWidthTarget k).pool_length_le (List.replicate (diagStageLen k) false)
    rw [List.length_replicate] at hle
    cases k with
    | zero =>
      have hspec := pickDiagLen_spec (enumWidthTarget 0).poolBound 1
      exact lt_of_le_of_lt hle hspec.2
    | succ k =>
      let prevN := diagStageLen k
      let prevMax := maxWordLen ((enumWidthTarget k).pool (List.replicate prevN false))
      have hspec := pickDiagLen_spec (enumWidthTarget (k + 1)).poolBound
        (max (3 * prevN + 3) (prevMax + 1))
      exact lt_of_le_of_lt hle hspec.2
  have hnext := (pickDiagLen_spec (enumWidthTarget (e + 1)).poolBound
    (max (3 * diagStageLen e + 3)
      (maxWordLen ((enumWidthTarget e).pool (List.replicate (diagStageLen e) false)) + 1))).1
  exact ⟨by dsimp only [diagStageLen]; omega, by dsimp only [diagStageLen]; omega, hgt e⟩

/-- `diagStageLen` is strictly monotone in `e`. -/
theorem diagStageLen_strictMono {a b : Nat} (h : a < b) : diagStageLen a < diagStageLen b := by
  have hstep : ∀ k, diagStageLen k < diagStageLen (k + 1) := by
    intro k; have := (diagStageLen_step k).1; omega
  have hadd : ∀ r, diagStageLen a < diagStageLen (a + 1 + r) := by
    intro r
    induction r with
    | zero => simpa using hstep a
    | succ r ih =>
      have hnext := hstep (a + 1 + r)
      rw [show a + 1 + (r + 1) = (a + 1 + r) + 1 by omega]
      omega
  have hb : b = a + 1 + (b - a - 1) := by omega
  rw [hb]
  exact hadd (b - a - 1)

/-- Stage-`e` unqueried terminal path `diagPath e` of length `diagStageLen e`. -/
noncomputable def diagPath (e : Nat) : Word :=
  Classical.choose (exists_unqueried_path (diagStageLen e)
    ((enumWidthTarget e).pool (List.replicate (diagStageLen e) false))
    (diagStageLen_step e).2.2)

/-- Specification of `diagPath e`. -/
theorem diagPath_spec (e : Nat) :
    (diagPath e).length = diagStageLen e ∧
    (true :: pairWord (List.replicate (diagStageLen e) false) (diagPath e)) ∉
      (enumWidthTarget e).pool (List.replicate (diagStageLen e) false) :=
  Classical.choose_spec (exists_unqueried_path (diagStageLen e)
    ((enumWidthTarget e).pool (List.replicate (diagStageLen e) false))
    (diagStageLen_step e).2.2)

/-- Prefix-overlay helper at diagonalization stage `e`: answers prefix queries for
`diagPath e` on top of `base`. -/
noncomputable def diagPreOverlay (e : Nat) (base : Lang) : Lang
  | false :: rest =>
      let n := diagStageLen e
      let p := unpairWord rest
      if rest = pairWord (List.replicate n false) p.2 ∧ p.2.length < n then
        (diagPath e).getD p.2.length false
      else base (false :: rest)
  | q => base q

/-- Recursive stage oracle `diagOracleAt k` incorporating stages `0 .. k - 1`. -/
noncomputable def diagOracleAt : Nat → Lang
  | 0 => fun _ => false
  | e + 1 =>
      let x := List.replicate (diagStageLen e) false
      let withPre := diagPreOverlay e (diagOracleAt e)
      let flipBit := !((enumWidthTarget e).eval withPre x)
      fun q => if q = true :: pairWord x (diagPath e) then flipBit else withPre q

/-- Explicit relativized diagonal oracle `aw90WidthOracle` separating `P^A` from all
`O(log n)`-width, `L_{RST}^A`, `P^{A[O(log n)]}`, and `P_{||}^A` classes simultaneously. -/
noncomputable def aw90WidthOracle : Lang :=
  fun q => diagOracleAt (q.length + 1) q

/-- Any word modified at stage `e` has length strictly above `diagStageLen e`. -/
theorem diagOracleAt_stable {e : Nat} {q : Word} (hq : q.length ≤ diagStageLen e) :
    diagOracleAt (e + 1) q = diagOracleAt e q := by
  conv_lhs => unfold diagOracleAt
  dsimp only
  have hneTerm : q ≠ true :: pairWord (List.replicate (diagStageLen e) false) (diagPath e) := by
    intro heq
    have hlen := congrArg List.length heq
    simp only [List.length_cons, pairWord_length, List.length_replicate] at hlen
    omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hneTerm)]
  cases q with
  | nil => rfl
  | cons tag rest =>
    cases tag with
    | true => rfl
    | false =>
      unfold diagPreOverlay
      dsimp only
      have hnePre : ¬ (rest = pairWord (List.replicate (diagStageLen e) false) (unpairWord rest).2 ∧
          (unpairWord rest).2.length < diagStageLen e) := by
        intro ⟨hrest, _⟩
        have hlen := congrArg List.length hrest
        simp only [pairWord_length, List.length_replicate] at hlen
        simp only [List.length_cons] at hq
        omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnePre)]

/-- `diagOracleAt` stabilizes at `e + 1` for every word of length `≤ diagStageLen (e + 1)`. -/
theorem diagOracleAt_ge_eq {e k : Nat} (hk : e + 1 ≤ k) {q : Word}
    (hq : q.length ≤ diagStageLen (e + 1)) :
    diagOracleAt k q = diagOracleAt (e + 1) q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero => rfl
  | succ r ihr =>
    have hle : diagStageLen (e + 1) ≤ diagStageLen (e + 1 + r) := by
      by_cases h0 : r = 0
      · subst h0; exact le_rfl
      · exact Nat.le_of_lt (diagStageLen_strictMono (by omega))
    rw [← Nat.add_assoc, diagOracleAt_stable (le_trans hq hle), ihr (by omega)]

/-- `aw90WidthOracle` agrees with `diagOracleAt (e + 1)` on every word of length `≤ diagStageLen (e + 1)`. -/
theorem aw90WidthOracle_agree {e : Nat} {q : Word} (hq : q.length ≤ diagStageLen (e + 1)) :
    aw90WidthOracle q = diagOracleAt (e + 1) q := by
  unfold aw90WidthOracle
  by_cases hle : e + 1 ≤ q.length + 1
  · exact diagOracleAt_ge_eq hle hq
  · have h1 : diagStageLen (q.length + 1) ≥ q.length + 1 := by
      have hgen : ∀ k, k ≤ diagStageLen k := by
        intro k; induction k with
        | zero => exact Nat.zero_le _
        | succ k ihk => have := (diagStageLen_step k).1; omega
      exact hgen (q.length + 1)
    exact (diagOracleAt_ge_eq (e := q.length) (k := e + 1) (by omega) (by omega)).symm

/-- `adaptiveChain aw90WidthOracle` differs from every `WidthTarget` on its stage input. -/
theorem adaptiveChain_diag_ne (T : WidthTarget) :
    ∃ x : Word, adaptiveChain aw90WidthOracle x ≠ T.eval aw90WidthOracle x := by
  rcases enumWidthTarget_surj T with ⟨e, rfl⟩
  let n := diagStageLen e
  let x := List.replicate n false
  let h := diagPath e
  have hhLen : h.length = n := (diagPath_spec e).1
  have hNotMem := (diagPath_spec e).2
  have hStep := diagStageLen_step e
  have hPre : ∀ t < n,
      aw90WidthOracle (false :: pairWord x (h.take t)) = h.getD t false := by
    intro t ht
    have hlen : (false :: pairWord x (h.take t)).length ≤ diagStageLen (e + 1) := by
      simp only [List.length_cons, pairWord_length, List.length_take, hhLen, x,
        List.length_replicate]
      omega
    rw [aw90WidthOracle_agree hlen]
    unfold diagOracleAt
    dsimp only
    have hneT : false :: pairWord x (h.take t) ≠ true :: pairWord x h := by simp
    rw [ite_eq_right_of_eq_false _ _ (eq_false hneT)]
    unfold diagPreOverlay
    dsimp only
    have hcond : pairWord x (h.take t) = pairWord x (unpairWord (pairWord x (h.take t))).2 ∧
        (unpairWord (pairWord x (h.take t))).2.length < n := by
      simp [unpairWord_pairWord, List.length_take, hhLen, ht]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    simp [unpairWord_pairWord, List.length_take, hhLen, Nat.le_of_lt ht, h]
  have hTermLen : (true :: pairWord x h).length ≤ diagStageLen (e + 1) := by
    simp only [List.length_cons, pairWord_length, hhLen, x, List.length_replicate]
    omega
  have hChainVal : adaptiveChain aw90WidthOracle x = diagOracleAt (e + 1) (true :: pairWord x h) := by
    rw [adaptiveChain_follow aw90WidthOracle hhLen hPre, aw90WidthOracle_agree hTermLen]
  let withPre : Lang := diagPreOverlay e (diagOracleAt e)
  have hTermVal : diagOracleAt (e + 1) (true :: pairWord x h) =
      !((enumWidthTarget e).eval withPre x) := by
    unfold diagOracleAt; simp [withPre, x, h, n]
  have hEvalEq : (enumWidthTarget e).eval aw90WidthOracle x =
      (enumWidthTarget e).eval withPre x := by
    apply WidthTarget.eval_congr
    intro q hq
    have hqLen : q.length ≤ diagStageLen (e + 1) :=
      le_trans (length_le_maxWordLen hq) (Nat.le_of_lt hStep.2.1)
    rw [aw90WidthOracle_agree hqLen]
    have hne : q ≠ true :: pairWord x h := fun heq => hNotMem (heq ▸ hq)
    unfold diagOracleAt
    exact ite_eq_right_of_eq_false _ _ (eq_false hne)
  refine ⟨x, ?_⟩
  rw [hChainVal, hTermVal, hEvalEq]
  cases (enumWidthTarget e).eval withPre x <;> decide

/-- **Flagship Theorem 3 (Allender–Wilson 1990):**
Relativized against `aw90WidthOracle`, `adaptiveChain aw90WidthOracle` belongs to unrestricted
adaptive `P^A` (`InPWith`) yet lies outside `L_{RST}^A`, `AC^0(A)_{O(log n)}`,
`NC^1(A)_{O(log n)}`, `AC^0(A)_{O(1)}`, `P^{A[O(log n)]}`, `P^{A[O(1)]}`, `P_{||}^A`, and
`InWidthDepthRed A`. -/
theorem aw90_width_log_vs_poly_separation :
    let A := aw90WidthOracle
    let L := adaptiveChain A
    InPWith A L ∧
    ¬ InLRST A L ∧
    ¬ InAC0LogWidth A L ∧
    ¬ InNC1LogWidth A L ∧
    ¬ InAC0ConstWidth A L ∧
    ¬ InPWithLog A L ∧
    ¬ InPWithConst A L ∧
    ¬ InPParWith A L ∧
    ¬ InWidthDepthRed A L := by
  intro A L
  refine ⟨adaptiveChain_inPWith A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨M, hM⟩
    rcases adaptiveChain_diag_ne (.rst M) with ⟨x, hne⟩
    exact hne (hM x).symm
  · intro hAC0
    have hRST : InLRST A L := (aw90_width_bounded_red_equiv_rst A L).1.mpr hAC0
    rcases hRST with ⟨M, hM⟩
    rcases adaptiveChain_diag_ne (.rst M) with ⟨x, hne⟩
    exact hne (hM x).symm
  · intro hNC1
    have hRST : InLRST A L := inNC1LogWidth_subset_inLRST hNC1
    rcases hRST with ⟨M, hM⟩
    rcases adaptiveChain_diag_ne (.rst M) with ⟨x, hne⟩
    exact hne (hM x).symm
  · intro hConst
    have hRST : InLRST A L :=
      (aw90_width_bounded_red_equiv_rst A L).1.mpr (inAC0ConstWidth_subset_inAC0LogWidth hConst)
    rcases hRST with ⟨M, hM⟩
    rcases adaptiveChain_diag_ne (.rst M) with ⟨x, hne⟩
    exact hne (hM x).symm
  · rintro ⟨P, lb, hP⟩
    rcases adaptiveChain_diag_ne (.logAd P lb) with ⟨x, hne⟩
    exact hne (hP x).symm
  · intro hC
    rcases inPWithConst_subset_inPWithLog hC with ⟨P, lb, hP⟩
    rcases adaptiveChain_diag_ne (.logAd P lb) with ⟨x, hne⟩
    exact hne (hP x).symm
  · rintro ⟨Q, hQ⟩
    rcases adaptiveChain_diag_ne (.par Q) with ⟨x, hne⟩
    exact hne (hQ x).symm
  · intro hWD
    rcases (inWidthDepthRed_iff_inPParWith A L).mp hWD with ⟨Q, hQ⟩
    rcases adaptiveChain_diag_ne (.par Q) with ⟨x, hne⟩
    exact hne (hQ x).symm

end PNP.AW90
