/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SSWX19BooleanEnergyCore
import PNP.SSWX19DecisionTreeEnergyUB
import PNP.SSWX19CircuitEnergyLowerBound
import PNP.BinaryMachine
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Tight Boolean Energy Bounds, Co-Isomorphic Separation, & Barriers (`SSWX19` §4.1)

This module completes the formalization of Sun, Sun, Wu, and Xia (*COCOON '19* / *J. Comb. Optim. '22*,
`arXiv:1810.03811`, `doi:10.48550/arXiv.1810.03811`, with zero `Mathlib` imports):

1. **`[SSWX19-E4]` `OR_n` Switch Circuit (`orSwitchCircuit`, `sswx19_prop1_or_tightness`):**
   - Partitions `[n]` into blocks of size `b = max 1 (Nat.sqrt n)` (covering non-square inputs such
     as `n = 5` without undercoverage) and proves both
     `energyComplexity (orBool n) ≤ 3 * Nat.sqrt n + 1` and `n ≤ (energyComplexity (orBool n) + 1) ^ 2`.
   - Proves the quadratic co-isomorphic separation **`sswx19_coisomorphic_and_or_separation`**:
     `andBool n` and `orBool n` are co-isomorphic, yet
     `energyComplexity (orBool 49) ≤ 20 < 24 ≤ energyComplexity (andBool 49)`.
2. **`[SSWX19-E5]` `ADDR_k` (`Lemma 3`) & `EADDR_{k,g}` (`Proposition 2`):**
   - Proves `energyComplexity (addrFn k) ≤ 3 * k` (`sswx19_lem3_addr_ub`).
   - Proves `k ≤ 2 * energyComplexity (eaddrFn k g)`,
     `energyComplexity (eaddrFn k g) ≤ 5 * k + 2`, and `2 * energyComplexity (eaddrFn k g) ≤ 10 * k + 4`
     for every `k : Nat` and every `g : Assignment k → Bool` (`sswx19_prop2_eaddr_tightness`),
     explicitly guarding empty `g = 0` support via `.const false`.
3. **Executable Witnesses, `BinaryMachine.Program` Link, & Four Barriers:**
   - Concrete `decide` witnesses for constant `Theorem 3` (`(1 : Int) - 2 + 2 * 0 = -1`),
     double-negation normalization (`cDoubleNot`), and `[SSWX19-E3]` `c_e3` (`n = 6, EC = 8`).
   - Explicit `Type 0` `BinaryMachine.Program` evaluator link (`or2Prog`, `evaluate_actual_transitions`).
   - Bridges to `NaturalProofsBarrier`, `AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and
     an isolated `[Entailment.Consistent Peano]` `GrandBarrierSynthesis` capstone.
-/

namespace PNP.SSWX19EnergyTightnessAtlas

open PNP.FiniteSearch (Assignment)
open PNP.BinaryMachine (Word)
open PNP.NearMaxCircuitAndLinearBounds hiding Word
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth)
open PNP.CriticalBlockSensitivityCore (eval_eq_of_agree card_queried_le queried)
open PNP.BBCMWQuantumVsDetQueryTheorem (detDepth hasDTDepth_detDepth)
open PNP.SSWX19BooleanEnergyCore
open PNP.SSWX19DecisionTreeEnergyUB (clog2 clog2_le_iff_le_pow clog2_two_pow clog2_mono
  wireTrueCount balancedOrAux balancedOrAux_spec sswx19_thm3_energy_le_n_plus_two_dt)
open PNP.SSWX19CircuitEnergyLowerBound (sswx19_thm5_dt_le_ec_sq sswx19_thm6_log_n_le_two_ec)

private theorem energyOnAux_singleton_le (op : StdGateOp) (vals : List Bool) :
    energyOnAux [op] vals ≤ 1 := by
  dsimp only [energyOnAux]; split_ifs <;> omega

private theorem chainOr_step_nat_le (bacc bw br : Bool) (en len : Nat)
    (hnot : ¬(bacc = false ∧ (bw || br) = false))
    (he : en ≤ if (bacc || bw) = false ∧ br = false then 0 else len) :
    (if (true && (bacc || bw)) = true then 1 else 0) + en ≤
      if bacc = false ∧ (bw || br) = false then 0 else len + 1 := by
  cases bacc <;> cases bw <;> cases br <;> simp at hnot he ⊢ <;> omega

private theorem gateAnd_step_nat_le (bsw bw br : Bool) (en len : Nat)
    (he : en ≤ if bsw = true ∧ br = true then len else 0) :
    (if (true && (bsw && bw)) = true then 1 else 0) + en ≤
      if bsw = true ∧ (bw || br) = true then len + 1 else 0 := by
  cases bsw <;> cases bw <;> cases br <;> simp at he ⊢ <;> omega

private theorem orSwitch_step_nat_le (hp hb hr : Bool)
    (gLen b rLen eNot eGate eBlk eOr eTail : Nat) (hgb : gLen ≤ b)
    (heNot : eNot ≤ if (!hp) = true then 1 else 0)
    (heOr : eOr ≤ if (hp || !hp && hb) = true then 1 else 0)
    (heGate : eGate ≤ if (!hp) = true ∧ hb = true then gLen else 0)
    (heBlk0 : (!hp) = false ∨ hb = false → eBlk ≤ 0)
    (heBlk1 : eBlk + 1 ≤ gLen)
    (heTail : eTail ≤ if (hp || !hp && hb) = false ∧ hr = true then 2 * b + rLen else rLen) :
    eNot + eGate + eBlk + eOr + eTail ≤
      if hp = false ∧ (hb || hr) = true then 2 * b + (1 + rLen) else 1 + rLen := by
  cases hp <;> cases hb <;> cases hr <;> simp at heNot heOr heGate heTail ⊢
  · have := heBlk0 (Or.inr rfl); omega
  · have := heBlk0 (Or.inr rfl); omega
  · omega
  · omega
  · have := heBlk0 (Or.inl rfl); omega
  · have := heBlk0 (Or.inl rfl); omega
  · have := heBlk0 (Or.inl rfl); omega
  · have := heBlk0 (Or.inl rfl); omega

private theorem orSwitchCircuit_step_le (ba bbs br : Bool) (b bsLen rLen r e0 e1 : Nat)
    (hbs : bsLen + 1 ≤ b) (hr : 1 + rLen ≤ r)
    (he0 : e0 ≤ if ba = false ∧ bbs = false then 0 else bsLen)
    (he1 : e1 ≤ if (ba || bbs) = false ∧ br = true then 2 * b + rLen else rLen) :
    e0 + e1 ≤ 2 * b + r - 1 := by
  cases ba <;> cases bbs <;> cases br <;> simp at he0 he1 <;> omega

private theorem pathSelect_step_le (isSome ha0 hp : Bool) (m eSF eL eST eR : Nat)
    (hSF : eSF ≤ if hp && !ha0 then 1 else 0)
    (hST : eST ≤ if hp && ha0 then 1 else 0)
    (hL : eL ≤ if hp && !ha0 then m else 0)
    (hR : eR ≤ if hp && ha0 then m else 0)
    (hN : isSome = false → eSF = 0 ∧ eST = 0) :
    eSF + eL + eST + eR ≤ if hp = true then (if isSome = true then m + 1 else m) else 0 := by
  cases isSome <;> cases ha0 <;> cases hp <;> simp at hSF hST hL hR hN ⊢ <;> omega

private theorem atlas_wireAny_congr {vals₁ vals₂ : List Bool} {ws : List Nat}
    (h : ∀ w ∈ ws, OracleCircuit.lookup vals₁ w = OracleCircuit.lookup vals₂ w) :
    (ws.any fun w => OracleCircuit.lookup vals₁ w) =
      (ws.any fun w => OracleCircuit.lookup vals₂ w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨w, hw, hv⟩ => ⟨w, hw, (h w hw).symm.trans hv⟩,
    fun ⟨w, hw, hv⟩ => ⟨w, hw, (h w hw).trans hv⟩⟩

/-! ## Section 1: `[SSWX19-E4]` Proposition 1 (`OR_n` Switch Circuit & Co-Isomorphic Gap) -/

/-- Partition `[start, n)` into nonempty blocks of length at most `b`. -/
def splitBlocksAux (n b start : Nat) : Nat → List (List Nat)
  | 0 => []
  | r + 1 =>
      if start < n then
        let len := min b (n - start)
        ((List.range len).map (start + ·)) :: splitBlocksAux n b (start + len) r
      else []

private theorem splitBlocksAux_spec (n b start r : Nat) (hb : 0 < b) (hs : start ≤ n)
    (hcov : n ≤ start + r * b) :
    let blks := splitBlocksAux n b start r
    blks.length ≤ r ∧
    (start < n → blks ≠ []) ∧
    (∀ B ∈ blks, B ≠ [] ∧ B.length ≤ b ∧ ∀ w ∈ B, w < n) ∧
    (∀ (x : Assignment n) (vals : List Bool),
      (∀ i : Fin n, OracleCircuit.lookup vals i.val = x i) →
      (blks.any fun B => B.any fun w => OracleCircuit.lookup vals w) =
        decide (∃ i : Fin n, start ≤ i.val ∧ x i = true)) := by
  induction r generalizing start with
  | zero =>
      simp only [Nat.zero_mul, Nat.add_zero] at hcov
      have hst : start = n := by omega
      refine ⟨le_rfl, (fun hlt => by omega), (fun _ h => by cases h), fun x vals _ => ?_⟩
      simp only [splitBlocksAux, List.any_nil]
      rw [eq_comm, decide_eq_false_iff_not]
      rintro ⟨i, hi, _⟩
      exact absurd (hst ▸ hi) (Nat.not_le_of_gt i.isLt)
  | succ r ih =>
      by_cases hlt : start < n
      · let len := min b (n - start)
        have hlen_pos : 0 < len := Nat.lt_min.mpr ⟨hb, by omega⟩
        have hlen_le_b : len ≤ b := Nat.min_le_left _ _
        have hst_len : start + len ≤ n := by dsimp only [len]; omega
        have hcov' : n ≤ (start + len) + r * b := by
          dsimp only [len]
          by_cases hmb : b ≤ n - start
          · rw [Nat.min_eq_left hmb, Nat.add_assoc, Nat.add_comm b (r * b), ← Nat.succ_mul]
            exact hcov
          · rw [Nat.min_eq_right (Nat.le_of_not_le hmb)]; omega
        have ihr := ih (start + len) hst_len hcov'
        let b0 := (List.range len).map (start + ·)
        have hb0_ne : b0 ≠ [] := by
          intro heq
          have h0 : b0.length = 0 := by rw [heq]; rfl
          simp only [b0, List.length_map, List.length_range] at h0; omega
        have hb0_len : b0.length ≤ b := by
          simp only [b0, List.length_map, List.length_range]; exact hlen_le_b
        have hb0_mem : ∀ w ∈ b0, w < n := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj; dsimp only [len] at hj; omega
        have hdef : splitBlocksAux n b start (r + 1) =
            b0 :: splitBlocksAux n b (start + len) r := by
          simp only [splitBlocksAux, hlt, ↓reduceIte]; rfl
        refine ⟨?_, ?_, ?_, fun x vals hlits => ?_⟩
        · rw [hdef, List.length_cons]; exact Nat.succ_le_succ ihr.1
        · intro _; rw [hdef]; exact List.cons_ne_nil _ _
        · intro B hB
          rw [hdef] at hB
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact ⟨hb0_ne, hb0_len, hb0_mem⟩
          · exact ihr.2.2.1 B hB'
        · rw [hdef, List.any_cons, ihr.2.2.2 x vals hlits]
          have hb0_any : (b0.any fun w => OracleCircuit.lookup vals w) =
              decide (∃ i : Fin n, start ≤ i.val ∧ i.val < start + len ∧ x i = true) := by
            apply Bool.eq_iff_iff.mpr
            simp only [b0, List.any_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
            constructor
            · rintro ⟨w, ⟨j, hj, rfl⟩, hval⟩
              dsimp only [len] at hj
              have hj_lt : start + j < n := by omega
              refine ⟨⟨start + j, hj_lt⟩, Nat.le_add_right _ _, by dsimp only [len]; omega, ?_⟩
              rw [← hlits ⟨start + j, hj_lt⟩]; exact hval
            · rintro ⟨i, hi_ge, hi_lt, hxi⟩
              refine ⟨i.val, ⟨i.val - start, by dsimp only [len]; omega, by omega⟩, ?_⟩
              rw [hlits i]; exact hxi
          rw [hb0_any]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (⟨i, h1, _, h3⟩ | ⟨i, h1, h2⟩)
            · exact ⟨i, h1, h3⟩
            · exact ⟨i, by omega, h2⟩
          · rintro ⟨i, h1, h2⟩
            by_cases hlt2 : i.val < start + len
            · left; exact ⟨i, h1, hlt2, h2⟩
            · right; exact ⟨i, by omega, h2⟩
      · have hst : start = n := by omega
        have hnil : splitBlocksAux n b start (r + 1) = [] := by
          simp only [splitBlocksAux, hlt, ↓reduceIte]
        rw [hnil]
        refine ⟨Nat.zero_le _, (fun h => absurd h hlt), (fun _ h => by cases h),
          fun x vals _ => ?_⟩
        simp only [List.any_nil]
        rw [eq_comm, decide_eq_false_iff_not]
        rintro ⟨i, hi, _⟩
        exact absurd (hst ▸ hi) (Nat.not_le_of_gt i.isLt)

/-- Sequential `OR`-chain connecting accumulator wire `acc` with remaining wires `ws`. -/
def chainOrAux (acc : Nat) : List Nat → Nat → Nat × List StdGateOp
  | [], _ => (acc, [])
  | w :: rest, base =>
      let tl := chainOrAux base rest (base + 1)
      (tl.1, StdGateOp.or acc w :: tl.2)

private theorem chainOrAux_spec (acc : Nat) (ws : List Nat) (base : Nat)
    (hacc : acc < base) (hws : ∀ w ∈ ws, w < base) :
    let res := chainOrAux acc ws base
    res.1 < base + res.2.length ∧
    res.2.length = ws.length ∧
    (∀ (i : Nat) (_hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
    ∀ (vals : List Bool) (_hv : vals.length = base),
      let vals' := evalStdGates res.2 vals
      OracleCircuit.lookup vals' res.1 =
        (OracleCircuit.lookup vals acc || ws.any fun w => OracleCircuit.lookup vals w) ∧
      energyOnAux res.2 vals ≤
        if OracleCircuit.lookup vals acc = false ∧
            (ws.any fun w => OracleCircuit.lookup vals w) = false
        then 0 else ws.length := by
  induction ws generalizing acc base with
  | nil =>
      simp only [chainOrAux, List.length_nil, Nat.add_zero]
      refine ⟨hacc, trivial, (fun _ hi => by cases hi), fun vals _ => ?_⟩
      simp [evalStdGates, energyOnAux]
  | cons w rest ih =>
      have hws' : ∀ u ∈ rest, u < base + 1 := fun u hu =>
        lt_of_lt_of_le (hws u (List.mem_cons_of_mem _ hu)) (Nat.le_succ _)
      have ih' := ih base (base + 1) (Nat.lt_succ_self base) hws'
      dsimp only [chainOrAux]
      let tl := chainOrAux base rest (base + 1)
      change tl.1 < base + (StdGateOp.or acc w :: tl.2).length ∧ _
      refine ⟨?_, ?_, ?_, fun vals hv => ?_⟩
      · dsimp only [tl]; rw [List.length_cons]; have := ih'.1; omega
      · rw [List.length_cons, List.length_cons, ih'.2.1]
      · intro i hi
        rcases i with _ | i
        · simp [StdGateOp.inputsLt, hacc, hws w List.mem_cons_self]
        · simp only [List.getElem_cons_succ]
          have hwf := ih'.2.2.1 i (by rw [List.length_cons] at hi; omega)
          have hid : base + 1 + i = base + (i + 1) := by omega
          exact hid ▸ hwf
      · let v0 := OracleCircuit.lookup vals acc || OracleCircuit.lookup vals w
        let vals1 := vals ++ [v0]
        have hv1 : vals1.length = base + 1 := by simp [vals1, hv]
        have hstep : StdGateOp.eval vals (StdGateOp.or acc w) = v0 := rfl
        have ihv := ih'.2.2.2 vals1 hv1
        have hrest_agree : ∀ u ∈ rest, OracleCircuit.lookup vals1 u = OracleCircuit.lookup vals u :=
          fun u hu => lookup_append_left_lt (hv.symm ▸ hws u (List.mem_cons_of_mem _ hu))
        have hrest_any : ((rest.any fun u => OracleCircuit.lookup vals1 u)) =
            (rest.any fun u => OracleCircuit.lookup vals u) := atlas_wireAny_congr hrest_agree
        have hacc1 : OracleCircuit.lookup vals1 base = v0 := lookup_append_singleton_eq hv
        refine ⟨?_, ?_⟩
        · dsimp only [evalStdGates]
          rw [hstep]
          change OracleCircuit.lookup (evalStdGates tl.2 vals1) tl.1 = _
          rw [ihv.1, hacc1, hrest_any, List.any_cons, Bool.or_assoc]
        · dsimp only [energyOnAux, StdGateOp.isInnerGate]
          rw [hstep]
          change (if (true && v0) = true then 1 else 0) + energyOnAux tl.2 vals1 ≤ _
          have he := ihv.2
          rw [hacc1, hrest_any] at he
          simp only [List.any_cons, List.length_cons]
          by_cases ha : OracleCircuit.lookup vals acc = false ∧
              (OracleCircuit.lookup vals w || rest.any fun u => OracleCircuit.lookup vals u) = false
          · obtain ⟨ha0, hwr0⟩ := ha
            have hw0 : OracleCircuit.lookup vals w = false := by
              cases hwv : OracleCircuit.lookup vals w <;> simp_all
            have hr0 : (rest.any fun u => OracleCircuit.lookup vals u) = false := by
              cases hwv : OracleCircuit.lookup vals w <;> simp_all
            have hv0 : v0 = false := by simp [v0, ha0, hw0]
            simp [ha0, hw0, hr0, hv0] at he ⊢; omega
          · exact chainOr_step_nat_le _ _ _ _ _ ha he

/-- Gate each wire `w` in `ws` against switch wire `sw` via `.and sw w`. -/
def gateAndList (sw : Nat) : List Nat → Nat → List Nat × List StdGateOp
  | [], _ => ([], [])
  | w :: rest, base =>
      let tl := gateAndList sw rest (base + 1)
      (base :: tl.1, StdGateOp.and sw w :: tl.2)

private theorem gateAndList_spec (sw : Nat) (ws : List Nat) (base : Nat)
    (hsw : sw < base) (hws : ∀ w ∈ ws, w < base) :
    let res := gateAndList sw ws base
    res.1.length = ws.length ∧
    res.2.length = ws.length ∧
    (∀ w ∈ res.1, w < base + res.2.length) ∧
    (∀ (i : Nat) (_hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
    ∀ (vals : List Bool) (_hv : vals.length = base),
      let vals' := evalStdGates res.2 vals
      (∀ u < base, OracleCircuit.lookup vals' u = OracleCircuit.lookup vals u) ∧
      (res.1.any fun u => OracleCircuit.lookup vals' u) =
        (OracleCircuit.lookup vals sw && ws.any fun w => OracleCircuit.lookup vals w) ∧
      energyOnAux res.2 vals ≤
        if OracleCircuit.lookup vals sw = true ∧ (ws.any fun w => OracleCircuit.lookup vals w) = true
        then ws.length else 0 := by
  induction ws generalizing base with
  | nil =>
      simp only [gateAndList, List.length_nil, Nat.add_zero]
      refine ⟨trivial, trivial, (fun _ h => by cases h), (fun _ hi => by cases hi), fun vals _ => ?_⟩
      simp [evalStdGates, energyOnAux]
  | cons w rest ih =>
      have ih' := ih (base + 1) (Nat.lt_succ_of_lt hsw)
        (fun u hu => lt_of_lt_of_le (hws u (List.mem_cons_of_mem _ hu)) (Nat.le_succ _))
      dsimp only [gateAndList]
      let tl := gateAndList sw rest (base + 1)
      refine ⟨by rw [List.length_cons, List.length_cons, ih'.1],
        by rw [List.length_cons, List.length_cons, ih'.2.1], ?_, ?_, fun vals hv => ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · rw [List.length_cons]; omega
        · exact lt_of_lt_of_le (ih'.2.2.1 u hu') (by rw [List.length_cons]; omega)
      · intro i hi
        rcases i with _ | i
        · simp [StdGateOp.inputsLt, hsw, hws w List.mem_cons_self]
        · simp only [List.getElem_cons_succ]
          have hwf := ih'.2.2.2.1 i (by rw [List.length_cons] at hi; omega)
          have hid : base + 1 + i = base + (i + 1) := by omega
          exact hid ▸ hwf
      · let v0 := OracleCircuit.lookup vals sw && OracleCircuit.lookup vals w
        let vals1 := vals ++ [v0]
        have hv1 : vals1.length = base + 1 := by simp [vals1, hv]
        have hstep : StdGateOp.eval vals (StdGateOp.and sw w) = v0 := rfl
        have ihv := ih'.2.2.2.2 vals1 hv1
        have hagree1 : ∀ u < base, OracleCircuit.lookup vals1 u = OracleCircuit.lookup vals u :=
          fun u hu => lookup_append_left_lt (hv.symm ▸ hu)
        have hsw1 : OracleCircuit.lookup vals1 sw = OracleCircuit.lookup vals sw :=
          hagree1 sw hsw
        have hrest_any : (rest.any fun u => OracleCircuit.lookup vals1 u) =
            (rest.any fun u => OracleCircuit.lookup vals u) :=
          atlas_wireAny_congr fun u hu => hagree1 u (hws u (List.mem_cons_of_mem _ hu))
        have hb_eq : OracleCircuit.lookup (evalStdGates tl.2 vals1) base = v0 := by
          rw [evalStdGates_prefix tl.2 vals1 (by rw [hv1]; omega)]
          exact lookup_append_singleton_eq hv
        refine ⟨?_, ?_, ?_⟩
        · intro u hu
          dsimp only [evalStdGates]
          rw [hstep]
          exact (ihv.1 u (Nat.lt_succ_of_lt hu)).trans (hagree1 u hu)
        · dsimp only [evalStdGates]
          rw [hstep]
          change ((base :: tl.1).any fun u => OracleCircuit.lookup (evalStdGates tl.2 vals1) u) = _
          rw [List.any_cons, hb_eq, ihv.2.1, hsw1, hrest_any, List.any_cons, Bool.and_or_distrib_left]
        · dsimp only [energyOnAux, StdGateOp.isInnerGate]
          rw [hstep]
          change (if (true && v0) = true then 1 else 0) + energyOnAux tl.2 vals1 ≤ _
          have he := ihv.2.2
          dsimp only [tl, v0] at he ⊢
          rw [hsw1, hrest_any] at he
          rw [List.length_cons, List.any_cons]
          exact gateAnd_step_nat_le _ _ _ _ _ he

/-- Switch-gated block chain `orSwitchBlocks`: each block turns off all later blocks once `prevG = 1`. -/
def orSwitchBlocks (prevG : Nat) : List (List Nat) → Nat → Nat × List StdGateOp
  | [], _ => (prevG, [])
  | [] :: rest, base => orSwitchBlocks prevG rest base
  | (a :: bs) :: rest, base =>
      let hW := base
      let gated := gateAndList hW (a :: bs) (base + 1)
      let b2 := base + 1 + gated.2.length
      match gated.1 with
      | [] => (prevG, [])
      | ga :: gbs =>
          let blkOr := chainOrAux ga gbs b2
          let b3 := b2 + blkOr.2.length
          let newG := b3
          let tail := orSwitchBlocks newG rest (b3 + 1)
          (tail.1, StdGateOp.not prevG :: (gated.2 ++ blkOr.2 ++ [StdGateOp.or prevG blkOr.1]) ++
            tail.2)

private theorem orSwitchBlocks_spec (b : Nat) :
    ∀ (blocks : List (List Nat)) (prevG base : Nat),
      prevG < base →
      (∀ B ∈ blocks, B ≠ [] ∧ B.length ≤ b ∧ ∀ w ∈ B, w < base) →
      let res := orSwitchBlocks prevG blocks base
      res.1 < base + res.2.length ∧
      (∀ (i : Nat) (_hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
      ∀ (vals : List Bool) (_hv : vals.length = base),
        let vals' := evalStdGates res.2 vals
        OracleCircuit.lookup vals' res.1 =
          (OracleCircuit.lookup vals prevG ||
            blocks.any fun B => B.any fun w => OracleCircuit.lookup vals w) ∧
        energyOnAux res.2 vals ≤
          if OracleCircuit.lookup vals prevG = false ∧
              (blocks.any fun B => B.any fun w => OracleCircuit.lookup vals w) = true
          then 2 * b + blocks.length
          else blocks.length
  | [], prevG, base, hprev, _ => by
      simp only [orSwitchBlocks, List.length_nil, Nat.add_zero]
      refine ⟨hprev, (fun _ hi => by cases hi), fun vals _ => ?_⟩
      simp [evalStdGates, energyOnAux]
  | [] :: rest, prevG, base, hprev, hblks => by
      exfalso; exact (hblks [] List.mem_cons_self).1 rfl
  | (a :: bs) :: rest, prevG, base, hprev, hblks => by
      have hB := hblks (a :: bs) List.mem_cons_self
      let hW := base
      let gated := gateAndList hW (a :: bs) (base + 1)
      have hgate := gateAndList_spec hW (a :: bs) (base + 1) (Nat.lt_succ_self base)
        (fun w hw => lt_of_lt_of_le (hB.2.2 w hw) (Nat.le_succ _))
      have hne_gt : gated.1 ≠ [] := by
        intro heq
        have hlen := hgate.1
        rw [heq, List.length_nil, List.length_cons] at hlen; omega
      cases hgt : gated.1 with
      | nil => exact absurd hgt hne_gt
      | cons ga gbs =>
          let b2 := base + 1 + gated.2.length
          let blkOr := chainOrAux ga gbs b2
          have hga_lt : ga < b2 := hgate.2.2.1 ga (by rw [hgt]; exact List.mem_cons_self)
          have hgbs_lt : ∀ u ∈ gbs, u < b2 := fun u hu =>
            hgate.2.2.1 u (by rw [hgt]; exact List.mem_cons_of_mem _ hu)
          have hblk := chainOrAux_spec ga gbs b2 hga_lt hgbs_lt
          let b3 := b2 + blkOr.2.length
          let newG := b3
          let tail := orSwitchBlocks newG rest (b3 + 1)
          have hrest_bd : ∀ B ∈ rest, B ≠ [] ∧ B.length ≤ b ∧ ∀ w ∈ B, w < b3 + 1 := fun B hBm =>
            let hBi := hblks B (List.mem_cons_of_mem _ hBm)
            ⟨hBi.1, hBi.2.1, fun w hw => lt_of_lt_of_le (hBi.2.2 w hw) (by dsimp only [b3, b2]; omega)⟩
          have iht := orSwitchBlocks_spec b rest newG (b3 + 1) (Nat.lt_succ_self b3) hrest_bd
          have hgt' : (gateAndList base (a :: bs) (base + 1)).1 = ga :: gbs := hgt
          have hdef : orSwitchBlocks prevG ((a :: bs) :: rest) base =
              (tail.1, StdGateOp.not prevG ::
                (gated.2 ++ blkOr.2 ++ [StdGateOp.or prevG blkOr.1]) ++ tail.2) := by
            simp only [orSwitchBlocks, hgt', hW, gated, b2, blkOr, b3, newG, tail]
          let midGs := gated.2 ++ blkOr.2 ++ [StdGateOp.or prevG blkOr.1]
          have hmid_len : midGs.length = gated.2.length + blkOr.2.length + 1 := by
            simp only [midGs, List.length_append, List.length_singleton]
          have hfull_len : (StdGateOp.not prevG :: midGs ++ tail.2).length =
              1 + midGs.length + tail.2.length := by
            simp only [List.length_cons, List.length_append]; omega
          refine ⟨?_, ?_, fun vals hv => ?_⟩
          · rw [hdef]
            change tail.1 < base + (StdGateOp.not prevG :: midGs ++ tail.2).length
            rw [hfull_len, hmid_len]
            have ht := iht.1
            dsimp only [tail, b3, b2] at ht ⊢
            omega
          · rw [hdef]
            intro i hi
            change i < (StdGateOp.not prevG :: midGs ++ tail.2).length at hi
            simp only [List.cons_append] at hi ⊢
            rcases i with _ | i
            · simp [StdGateOp.inputsLt, hprev]
            · rw [List.getElem_cons_succ]
              by_cases hm : i < midGs.length
              · rw [List.getElem_append_left hm]
                by_cases hg1 : i < gated.2.length
                · rw [List.getElem_append_left (by simp [List.length_append]; omega),
                    List.getElem_append_left hg1]
                  have hwf := hgate.2.2.2.1 i hg1
                  have hid : base + 1 + i = base + (i + 1) := by omega
                  exact hid ▸ hwf
                · by_cases hg2 : i < gated.2.length + blkOr.2.length
                  · rw [List.getElem_append_left (by simp [List.length_append]; omega),
                      List.getElem_append_right (Nat.le_of_not_lt hg1)]
                    have hwf := hblk.2.2.1 (i - gated.2.length)
                      (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hg1) hg2)
                    have hid : b2 + (i - gated.2.length) = base + (i + 1) := by
                      dsimp only [b2]; omega
                    exact hid ▸ hwf
                  · have hi_eq : i = gated.2.length + blkOr.2.length := by
                      simp only [midGs, List.length_append, List.length_singleton] at hm
                      omega
                    subst hi_eq
                    dsimp only [midGs]
                    rw [List.getElem_append_right (by simp)]
                    simp only [List.length_append, Nat.sub_self, List.getElem_cons_zero]
                    have hp_lt : prevG < base + (gated.2.length + blkOr.2.length + 1) := by omega
                    have hb_lt : blkOr.1 < base + (gated.2.length + blkOr.2.length + 1) := by
                      have := hblk.1; dsimp only [blkOr, b2] at this ⊢; omega
                    simp [StdGateOp.inputsLt, hp_lt, hb_lt]
              · rw [List.getElem_append_right (Nat.le_of_not_lt hm)]
                have hi' : i - midGs.length < tail.2.length := by
                  simp only [List.length_cons, List.length_append] at hi; omega
                have hwf := iht.2.1 (i - midGs.length) (by exact hi')
                have hid : b3 + 1 + (i - midGs.length) = base + (i + 1) := by
                  dsimp only [b3, b2]; rw [hmid_len]; omega
                exact hid ▸ hwf
          · let pVal := OracleCircuit.lookup vals prevG
            let hVal := !pVal
            let vals1 := vals ++ [hVal]
            have hv1 : vals1.length = base + 1 := by simp [vals1, hv]
            let vals2 := evalStdGates gated.2 vals1
            have hv2 : vals2.length = b2 := by
              dsimp only [vals2, b2]; rw [evalStdGates_length, hv1]
            let vals3 := evalStdGates blkOr.2 vals2
            have hv3 : vals3.length = b3 := by
              dsimp only [vals3, b3]; rw [evalStdGates_length, hv2]
            have hstep1 : evalStdGates [StdGateOp.not prevG] vals = vals1 := rfl
            have hgate_v := hgate.2.2.2.2 vals1 hv1
            have hblk_v := hblk.2.2.2 vals2 hv2
            have hagree1 : ∀ u < base, OracleCircuit.lookup vals1 u = OracleCircuit.lookup vals u :=
              fun u hu => lookup_append_left_lt (hv.symm ▸ hu)
            have hagree2 : ∀ u < base + 1,
                OracleCircuit.lookup vals2 u = OracleCircuit.lookup vals1 u := hgate_v.1
            have hh_eq : OracleCircuit.lookup vals1 hW = hVal := lookup_append_singleton_eq hv
            have hB_any1 : ((a :: bs).any fun w => OracleCircuit.lookup vals1 w) =
                ((a :: bs).any fun w => OracleCircuit.lookup vals w) :=
              atlas_wireAny_congr fun w hw => hagree1 w (hB.2.2 w hw)
            have hB_any2 : ((a :: bs).any fun w => OracleCircuit.lookup vals2 w) =
                ((a :: bs).any fun w => OracleCircuit.lookup vals w) :=
              (atlas_wireAny_congr fun w hw =>
                hagree2 w (Nat.lt_succ_of_lt (hB.2.2 w hw))).trans hB_any1
            have hga_all : (OracleCircuit.lookup vals2 ga ||
                gbs.any fun u => OracleCircuit.lookup vals2 u) =
                (hVal && ((a :: bs).any fun w => OracleCircuit.lookup vals w)) := by
              have hga2 := hgate_v.2.1
              rw [hgt, List.any_cons] at hga2
              rw [hga2, hh_eq, hB_any1]
            have hp_eq3 : OracleCircuit.lookup vals3 prevG = pVal := by
              dsimp only [vals3]
              rw [evalStdGates_prefix blkOr.2 vals2 (by rw [hv2]; dsimp only [b2]; omega),
                hagree2 prevG (Nat.lt_succ_of_lt hprev), hagree1 prevG hprev]
            let newGVal := pVal || (hVal && ((a :: bs).any fun w => OracleCircuit.lookup vals w))
            let vals4 := vals3 ++ [newGVal]
            have hv4 : vals4.length = b3 + 1 := by simp [vals4, hv3]
            have hstep_or : StdGateOp.eval vals3 (StdGateOp.or prevG blkOr.1) = newGVal := by
              dsimp only [StdGateOp.eval, vals3]
              rw [hp_eq3, hblk_v.1, hga_all]
            have heval_pfx : evalStdGates (StdGateOp.not prevG :: midGs) vals = vals4 := by
              dsimp only [evalStdGates]
              change evalStdGates (gated.2 ++ blkOr.2 ++ [StdGateOp.or prevG blkOr.1]) vals1 = vals4
              rw [evalStdGates_append, evalStdGates_append]
              dsimp only [evalStdGates, vals2, vals3]
              rw [hstep_or]
            have hnewG_eq : OracleCircuit.lookup vals4 newG = newGVal :=
              lookup_append_singleton_eq hv3
            have hrest_agree4 : ∀ B ∈ rest, ∀ w ∈ B,
                OracleCircuit.lookup vals4 w = OracleCircuit.lookup vals w := fun B hBm w hw => by
              have hw_lt : w < base := (hblks B (List.mem_cons_of_mem _ hBm)).2.2 w hw
              dsimp only [vals4, vals3]
              rw [lookup_append_left_lt (by rw [hv3]; dsimp only [b3, b2]; omega),
                evalStdGates_prefix blkOr.2 vals2 (by rw [hv2]; dsimp only [b2]; omega),
                hagree2 w (Nat.lt_succ_of_lt hw_lt), hagree1 w hw_lt]
            have hrest_any4 :
                (rest.any fun B => B.any fun w => OracleCircuit.lookup vals4 w) =
                (rest.any fun B => B.any fun w => OracleCircuit.lookup vals w) := by
              apply Bool.eq_iff_iff.mpr
              simp only [List.any_eq_true]
              exact ⟨fun ⟨B, hBm, w, hw, hv'⟩ => ⟨B, hBm, w, hw, (hrest_agree4 B hBm w hw).symm.trans hv'⟩,
                fun ⟨B, hBm, w, hw, hv'⟩ => ⟨B, hBm, w, hw, (hrest_agree4 B hBm w hw).trans hv'⟩⟩
            have ihtv := iht.2.2 vals4 hv4
            rw [hdef]
            change OracleCircuit.lookup (evalStdGates ((StdGateOp.not prevG :: midGs) ++ tail.2) vals)
                tail.1 = _ ∧
              energyOnAux ((StdGateOp.not prevG :: midGs) ++ tail.2) vals ≤ _
            rw [evalStdGates_append, heval_pfx, ihtv.1, hnewG_eq, hrest_any4]
            refine ⟨?_, ?_⟩
            · dsimp only [newGVal, hVal, pVal, List.any_cons]
              cases OracleCircuit.lookup vals prevG <;>
                cases (a :: bs).any (fun w => OracleCircuit.lookup vals w) <;>
                cases rest.any (fun B => B.any fun w => OracleCircuit.lookup vals w) <;> rfl
            · rw [energyOnAux_append, heval_pfx]
              have hmid_en : energyOnAux (StdGateOp.not prevG :: midGs) vals =
                  (if hVal = true then 1 else 0) +
                  energyOnAux gated.2 vals1 + energyOnAux blkOr.2 vals2 +
                  (if newGVal = true then 1 else 0) := by
                dsimp only [energyOnAux, midGs, StdGateOp.isInnerGate]
                rw [energyOnAux_append, energyOnAux_append, evalStdGates_append]
                dsimp only [energyOnAux, StdGateOp.isInnerGate]
                have hnot_v : StdGateOp.eval vals (StdGateOp.not prevG) = hVal := rfl
                rw [hnot_v]
                change (if (true && hVal) = true then 1 else 0) +
                    (energyOnAux gated.2 vals1 + energyOnAux blkOr.2 vals2 +
                      ((if (true && StdGateOp.eval vals3 (StdGateOp.or prevG blkOr.1)) = true
                        then 1 else 0) + 0)) = _
                rw [hstep_or]
                simp only [Bool.true_and, Nat.add_zero, Nat.add_assoc]
              rw [hmid_en]
              have he_tail := ihtv.2
              rw [hnewG_eq, hrest_any4] at he_tail
              have he_gate := hgate_v.2.2
              rw [hh_eq, hB_any1] at he_gate
              have he_blk := hblk_v.2
              have hga_eq2 := hgate_v.2.1
              rw [hgt, List.any_cons] at hga_eq2
              have hga_false_iff : (OracleCircuit.lookup vals2 ga = false ∧
                  (gbs.any fun u => OracleCircuit.lookup vals2 u) = false) ↔
                  (hVal && ((a :: bs).any fun w => OracleCircuit.lookup vals w)) = false := by
                dsimp only [vals2]
                rw [← Bool.or_eq_false_iff, hga_eq2, hh_eq, hB_any1]
              have hB_len : (a :: bs).length ≤ b := hB.2.1
              have h_len_congr : 1 + rest.length = ((a :: bs) :: rest).length := by simp; omega
              dsimp only [newGVal] at he_tail
              have hblk0_of : hVal = false ∨
                  ((a :: bs).any fun w => OracleCircuit.lookup vals w) = false →
                  energyOnAux blkOr.2 vals2 ≤ 0 := fun hcond => by
                have hga0 : OracleCircuit.lookup vals2 ga = false ∧
                    (gbs.any fun u => OracleCircuit.lookup vals2 u) = false := by
                  rw [hga_false_iff]
                  rcases hcond with h | h <;> simp [h]
                simpa [hga0] using he_blk
              have he_blk' : energyOnAux blkOr.2 vals2 ≤ gbs.length := by
                dsimp only [blkOr]; split_ifs at he_blk <;> omega
              have hgbs_len : gbs.length + 1 = (a :: bs).length := by
                have := hgate.1; rw [hgt, List.length_cons] at this; exact this
              have hblk_sum : energyOnAux blkOr.2 vals2 + 1 ≤ (a :: bs).length :=
                Nat.add_le_add_right he_blk' 1 |>.trans_eq hgbs_len
              rw [h_len_congr.symm]
              dsimp only [newGVal, hVal, pVal] at he_tail he_gate ⊢
              exact orSwitch_step_nat_le (OracleCircuit.lookup vals prevG)
                ((a :: bs).any fun w => OracleCircuit.lookup vals w)
                (rest.any fun B => B.any fun w => OracleCircuit.lookup vals w)
                (a :: bs).length b rest.length _ _ _ _ _ hB_len le_rfl le_rfl
                he_gate hblk0_of hblk_sum he_tail

/-- **`[SSWX19-E4]` `OR_n` Switch Circuit (`orSwitchCircuit`):**
Block-switch circuit using block width `b = max 1 (Nat.sqrt n)`. -/
def orSwitchCircuit (n : Nat) : StdCircuit n :=
  if n = 0 then ⟨[.const false], 0⟩
  else
    let b := max 1 (Nat.sqrt n)
    let r := (n + b - 1) / b
    match splitBlocksAux n b 0 r with
    | [] => ⟨[.const false], n⟩
    | [] :: _ => ⟨[.const false], n⟩
    | (a :: bs) :: rest =>
        let blk0 := chainOrAux a bs n
        let sw := orSwitchBlocks blk0.1 rest (n + blk0.2.length)
        ⟨blk0.2 ++ sw.2, sw.1⟩

private theorem orSwitchCircuit_spec (n : Nat) (hn : 1 ≤ n) :
    let b := max 1 (Nat.sqrt n)
    let C := orSwitchCircuit n
    C.WellFormed ∧
    C.Computes (orBool n) ∧
    C.energy ≤ 2 * b + (n + b - 1) / b - 1 := by
  let b := max 1 (Nat.sqrt n)
  let r := (n + b - 1) / b
  have hb_pos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have hcov : n ≤ 0 + r * b := by
    have hmod := Nat.mod_lt (n + b - 1) hb_pos
    have hdm := Nat.div_add_mod (n + b - 1) b
    dsimp only [r]
    rw [Nat.zero_add, Nat.mul_comm]
    omega
  have hsb := splitBlocksAux_spec n b 0 r hb_pos (Nat.zero_le n) hcov
  have hne : splitBlocksAux n b 0 r ≠ [] := hsb.2.1 hn
  cases hblks : splitBlocksAux n b 0 r with
  | nil => exact absurd hblks hne
  | cons B0 rest =>
      cases B0 with
      | nil =>
          exfalso
          exact (hsb.2.2.1 [] (hblks ▸ List.mem_cons_self)).1 rfl
      | cons a bs =>
          have hB0 := hsb.2.2.1 (a :: bs) (hblks ▸ List.mem_cons_self)
          let blk0 := chainOrAux a bs n
          have hblk0 := chainOrAux_spec a bs n (hB0.2.2 a List.mem_cons_self)
            (fun w hw => hB0.2.2 w (List.mem_cons_of_mem _ hw))
          let b1 := n + blk0.2.length
          let sw := orSwitchBlocks blk0.1 rest b1
          have hrest_bd : ∀ B ∈ rest, B ≠ [] ∧ B.length ≤ b ∧ ∀ w ∈ B, w < b1 := fun B hB =>
            let hBi := hsb.2.2.1 B (hblks ▸ List.mem_cons_of_mem _ hB)
            ⟨hBi.1, hBi.2.1, fun w hw => lt_of_lt_of_le (hBi.2.2 w hw) (Nat.le_add_right _ _)⟩
          have hsw := orSwitchBlocks_spec b rest blk0.1 b1 hblk0.1 hrest_bd
          have hC_eq : orSwitchCircuit n = ⟨blk0.2 ++ sw.2, sw.1⟩ := by
            have hblks' : splitBlocksAux n (max 1 (Nat.sqrt n)) 0
                ((n + max 1 (Nat.sqrt n) - 1) / max 1 (Nat.sqrt n)) = (a :: bs) :: rest := hblks
            simp only [orSwitchCircuit, show n ≠ 0 by omega, ↓reduceIte, hblks', blk0, sw, b1]
          have hlen_r : 1 + rest.length ≤ r := by
            have := hsb.1; rw [hblks, List.length_cons] at this; omega
          refine ⟨?_, ?_, ?_⟩
          · rw [hC_eq]
            refine StdCircuit.wellFormed_of_forall ?_ ?_
            · rw [List.length_append, ← Nat.add_assoc]; exact hsw.1
            · intro i hi
              rw [List.length_append] at hi
              by_cases h1 : i < blk0.2.length
              · rw [List.getElem_append_left h1]; exact hblk0.2.2.1 i h1
              · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
                have hwf := hsw.2.1 (i - blk0.2.length) (by dsimp only [sw] at hi ⊢; omega)
                have hid : b1 + (i - blk0.2.length) = n + i := by dsimp only [b1]; omega
                exact hid ▸ hwf
          · intro x
            rw [hC_eq]
            dsimp only [StdCircuit.eval, StdCircuit.evalWire]
            rw [evalStdGates_append]
            let vals1 := evalStdGates blk0.2 (List.ofFn x)
            have hv1 : vals1.length = b1 := by
              dsimp only [vals1, b1]; rw [evalStdGates_length, List.length_ofFn]
            have hsw_v := hsw.2.2 vals1 hv1
            have hblk0_v := hblk0.2.2.2 (List.ofFn x) (List.length_ofFn)
            have hx_l : ∀ i : Fin n, OracleCircuit.lookup (List.ofFn x) i.val = x i := fun i =>
              lookup_ofFn x i.isLt
            have hrest_agree : ∀ B ∈ rest, ∀ w ∈ B,
                OracleCircuit.lookup vals1 w = OracleCircuit.lookup (List.ofFn x) w :=
              fun B hB w hw => evalStdGates_prefix blk0.2 _ (by
                rw [List.length_ofFn]; exact (hsb.2.2.1 B (hblks ▸ List.mem_cons_of_mem _ hB)).2.2 w hw)
            have hrest_any :
                (rest.any fun B => B.any fun w => OracleCircuit.lookup vals1 w) =
                (rest.any fun B => B.any fun w => OracleCircuit.lookup (List.ofFn x) w) := by
              apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
              exact ⟨fun ⟨B, hBm, w, hw, hv⟩ => ⟨B, hBm, w, hw, (hrest_agree B hBm w hw).symm.trans hv⟩,
                fun ⟨B, hBm, w, hw, hv⟩ => ⟨B, hBm, w, hw, (hrest_agree B hBm w hw).trans hv⟩⟩
            have hsplit_any := hsb.2.2.2 x (List.ofFn x) hx_l
            rw [hblks, List.any_cons] at hsplit_any
            have hb0_any : ((a :: bs).any fun w => OracleCircuit.lookup (List.ofFn x) w) =
                (OracleCircuit.lookup (List.ofFn x) a ||
                  bs.any fun w => OracleCircuit.lookup (List.ofFn x) w) := List.any_cons
            rw [hsw_v.1, hblk0_v.1, hrest_any, ← hb0_any, hsplit_any]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq, orBool]
            exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, Nat.zero_le _, hi⟩⟩
          · rw [hC_eq]
            refine StdCircuit.energy_le_of_forall fun x => ?_
            dsimp only [StdCircuit.energyOn]
            rw [energyOnAux_append]
            let vals1 := evalStdGates blk0.2 (List.ofFn x)
            have hv1 : vals1.length = b1 := by
              dsimp only [vals1, b1]; rw [evalStdGates_length, List.length_ofFn]
            have hblk0_v := hblk0.2.2.2 (List.ofFn x) (List.length_ofFn)
            have hsw_v := hsw.2.2 vals1 hv1
            have hb0_len : bs.length + 1 ≤ b := by
              have := hB0.2.1; rw [List.length_cons] at this; exact this
            have he0 : energyOnAux blk0.2 (List.ofFn x) ≤
                if OracleCircuit.lookup (List.ofFn x) a = false ∧
                    (bs.any fun w => OracleCircuit.lookup (List.ofFn x) w) = false
                then 0 else bs.length := hblk0_v.2
            have he1 : energyOnAux sw.2 vals1 ≤
                if (OracleCircuit.lookup (List.ofFn x) a ||
                      bs.any fun w => OracleCircuit.lookup (List.ofFn x) w) = false ∧
                    (rest.any fun B => B.any fun w => OracleCircuit.lookup vals1 w) = true
                then 2 * b + rest.length else rest.length := by
              have h := hsw_v.2; rw [hblk0_v.1] at h; exact h
            change energyOnAux blk0.2 (List.ofFn x) + energyOnAux sw.2 vals1 ≤ 2 * b + r - 1
            exact orSwitchCircuit_step_le _ _ _ _ _ _ _ _ _ hb0_len hlen_r he0 he1

/-- Decision-tree depth lower bound `n ≤ D(OR_n)` via direct adversarial sensitivity on `0^n`. -/
theorem orBool_detDepth_ge (n : Nat) : n ≤ detDepth (orBool n) := by
  obtain ⟨t, ht_dep, ht_eval⟩ := hasDTDepth_detDepth (orBool n)
  let x0 : Assignment n := fun _ => false
  have hmem : ∀ i : Fin n, i ∈ queried t x0 := fun i => by
    by_contra hnot
    have heq := eval_eq_of_agree t x0 (flipBit x0 i) fun q hq => by
      have hne : q ≠ i := fun h => hnot (h ▸ hq)
      simp [flipBit, hne]
    rw [ht_eval x0, ht_eval (flipBit x0 i)] at heq
    have hf : orBool n x0 = false := by simp [orBool, x0]
    have ht : orBool n (flipBit x0 i) = true := by
      simp only [orBool, decide_eq_true_eq]
      exact ⟨i, by simp [flipBit, x0]⟩
    rw [hf, ht] at heq; cases heq
  calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    _ ≤ (queried t x0).card := Finset.card_le_card fun i _ => hmem i
    _ ≤ dtDepth t := card_queried_le t x0
    _ ≤ detDepth (orBool n) := ht_dep

/-- **`[SSWX19-E4]` Proposition 1 (`sswx19_prop1_or_tightness`):**
For every `n : Nat`, `EC(OR_n)` matches `Θ(√n)` from above and below, including non-square `n`
(such as `n = 5`):
1. `1 ≤ n → EC(OR_n) ≤ 2 * b + (n + b - 1) / b - 1` where `b = max 1 (Nat.sqrt n)`;
2. `EC(OR_n) ≤ 3 * Nat.sqrt n + 1`;
3. `n ≤ (EC(OR_n) + 1) ^ 2` and `Nat.sqrt n ≤ EC(OR_n) + 1`. -/
theorem sswx19_prop1_or_tightness (n : Nat) :
    (1 ≤ n →
      let b := max 1 (Nat.sqrt n)
      energyComplexity (orBool n) ≤ 2 * b + (n + b - 1) / b - 1) ∧
    energyComplexity (orBool n) ≤ 3 * Nat.sqrt n + 1 ∧
    n ≤ (energyComplexity (orBool n) + 1) ^ 2 ∧
    Nat.sqrt n ≤ energyComplexity (orBool n) + 1 := by
  have hlb : n ≤ (energyComplexity (orBool n) + 1) ^ 2 :=
    (orBool_detDepth_ge n).trans (sswx19_thm5_dt_le_ec_sq (orBool n))
  have hsqrt_lb : Nat.sqrt n ≤ energyComplexity (orBool n) + 1 :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ((Nat.sqrt_le' n).trans hlb)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hconst0 : energyComplexity (orBool 0) = 0 :=
      energyComplexity_const_eq_zero fun x y => by simp [orBool]
    exact ⟨fun h => absurd h (by decide), by simp [hconst0], hlb, hsqrt_lb⟩
  · have hsp := orSwitchCircuit_spec n hn_pos
    have hub_exact : energyComplexity (orBool n) ≤
        2 * max 1 (Nat.sqrt n) + (n + max 1 (Nat.sqrt n) - 1) / max 1 (Nat.sqrt n) - 1 :=
      (energyComplexity_le hsp.1 hsp.2.1).trans hsp.2.2
    have hsqrt_pos : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn_pos
    have hb_eq : max 1 (Nat.sqrt n) = Nat.sqrt n := Nat.max_eq_right hsqrt_pos
    have hlt_sq : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
    have hr_le : (n + Nat.sqrt n - 1) / Nat.sqrt n ≤ Nat.sqrt n + 2 := by
      have hnum : n + Nat.sqrt n - 1 < (Nat.sqrt n + 3) * Nat.sqrt n := by
        have : (Nat.sqrt n + 1) ^ 2 = Nat.sqrt n * Nat.sqrt n + 2 * Nat.sqrt n + 1 := by ring
        have : (Nat.sqrt n + 3) * Nat.sqrt n = Nat.sqrt n * Nat.sqrt n + 3 * Nat.sqrt n := by ring
        omega
      have hdiv_lt := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hnum)
      omega
    have hub_sqrt : energyComplexity (orBool n) ≤ 3 * Nat.sqrt n + 1 := by
      rw [hb_eq] at hub_exact; omega
    exact ⟨fun _ => hub_exact, hub_sqrt, hlb, hsqrt_lb⟩

/-- `AND_n` and `OR_n` are co-isomorphic Boolean functions via input-output negation. -/
theorem and_or_coisomorphic (n : Nat) (x : Assignment n) :
    orBool n x = !(andBool n fun i => !(x i)) := by
  dsimp only [orBool, andBool]
  by_cases h : ∃ i : Fin n, x i = true
  · rcases h with ⟨i, hi⟩
    have h1 : decide (∃ i : Fin n, x i = true) = true := decide_eq_true ⟨i, hi⟩
    have h2 : decide (∀ i : Fin n, (!(x i)) = true) = false := by
      refine decide_eq_false fun hall => ?_
      have := hall i; rw [hi] at this; cases this
    rw [h1, h2]; rfl
  · have h1 : decide (∃ i : Fin n, x i = true) = false := decide_eq_false h
    have h2 : decide (∀ i : Fin n, (!(x i)) = true) = true := by
      refine decide_eq_true fun i => ?_
      cases hx : x i
      · rfl
      · exact absurd ⟨i, hx⟩ h
    rw [h1, h2]; rfl

/-- **SSWX19 `Remark 2` Co-Isomorphic Separation (`sswx19_coisomorphic_and_or_separation`):**
Although `AND_49` and `OR_49` are co-isomorphic (`and_or_coisomorphic`), their energy complexities
exhibit the quadratic gap `EC(OR_{49}) ≤ 20 < 24 ≤ EC(AND_{49})`. -/
theorem sswx19_coisomorphic_and_or_separation :
    (∀ x : Assignment 49, orBool 49 x = !(andBool 49 fun i => !(x i))) ∧
    energyComplexity (orBool 49) ≤ 20 ∧
    24 ≤ energyComplexity (andBool 49) ∧
    energyComplexity (orBool 49) < energyComplexity (andBool 49) := by
  have hor := (sswx19_prop1_or_tightness 49).1 (by omega)
  have hor20 : energyComplexity (orBool 49) ≤ 20 := by
    have hsqrt49 : Nat.sqrt 49 = 7 := by
      have h1 := Nat.sqrt_le' 49
      have h2 := Nat.lt_succ_sqrt' 49
      nlinarith
    dsimp only at hor
    rw [hsqrt49] at hor
    have hcalc : 2 * max 1 7 + (49 + max 1 7 - 1) / max 1 7 - 1 = 20 := by decide
    omega
  have hand24 : 24 ≤ energyComplexity (andBool 49) := by
    simpa using andn_energy_lb 49
  exact ⟨and_or_coisomorphic 49, hor20, hand24, by omega⟩

/-! ## Section 2: `[SSWX19-E5]` `ADDR_k` (`Lemma 3`) & `EADDR_{k,g}` (`Proposition 2`) -/

/-- Decode a `k`-bit address `x : Assignment k` (MSB at index `0`) into `{0, ..., 2^k - 1}`. -/
def bitsToNat : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, x => (if x 0 then 2 ^ k else 0) + bitsToNat k fun i => x i.succ

private theorem bitsToNat_lt : ∀ (k : Nat) (x : Fin k → Bool), bitsToNat k x < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, x => by
      have ih := bitsToNat_lt k fun i => x i.succ
      dsimp only [bitsToNat]
      rw [Nat.pow_succ']
      cases x 0 <;> simp <;> omega

/-- Encode a natural number `m` into `k` address bits (MSB at index `0`). -/
def natToBits : (k : Nat) → Nat → Fin k → Bool
  | 0, _ => Fin.elim0
  | k + 1, m => Fin.cases (decide (2 ^ k ≤ m)) (natToBits k (m % 2 ^ k))

private theorem bitsToNat_natToBits :
    ∀ (k m : Nat), m < 2 ^ k → bitsToNat k (natToBits k m) = m
  | 0, m, hm => by simp at hm; simp [bitsToNat, hm]
  | k + 1, m, hm => by
      dsimp only [bitsToNat, natToBits]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hpos : 0 < 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have ih := bitsToNat_natToBits k (m % 2 ^ k) (Nat.mod_lt m hpos)
      rw [ih]
      by_cases hge : 2 ^ k ≤ m
      · have hmod : m % 2 ^ k = m - 2 ^ k := by
          have hm2 : m < 2 * 2 ^ k := by simpa [Nat.pow_succ'] using hm
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        simp [hge, hmod]
      · have hmod : m % 2 ^ k = m := Nat.mod_eq_of_lt (by omega)
        simp [hge, hmod]

private theorem bitsToNat_flipBit_ne :
    ∀ (k : Nat) (x : Fin k → Bool) (i : Fin k), bitsToNat k (flipBit x i) ≠ bitsToNat k x
  | 0, _, i => i.elim0
  | k + 1, x, i => by
      refine Fin.cases (motive := fun j =>
          bitsToNat (k + 1) (flipBit x j) ≠ bitsToNat (k + 1) x) ?_ ?_ i
      · dsimp only [bitsToNat]
        have hsucc : (fun j : Fin k => flipBit x 0 j.succ) = (fun j : Fin k => x j.succ) := by
          funext j
          simp [flipBit, Fin.succ_ne_zero]
        have h0 : flipBit x 0 0 = !(x 0) := by simp [flipBit]
        rw [h0, hsucc]
        have hl := bitsToNat_lt k fun j => x j.succ
        cases x 0 <;> simp
      · intro j
        dsimp only [bitsToNat]
        have h0 : flipBit x j.succ 0 = x 0 := by
          simp [flipBit, Ne.symm (Fin.succ_ne_zero j)]
        have hsucc : (fun l : Fin k => flipBit x j.succ l.succ) =
            flipBit (fun l : Fin k => x l.succ) j := by
          funext l
          by_cases hlj : l = j
          · subst hlj; simp [flipBit]
          · have : l.succ ≠ j.succ := fun h => hlj (Fin.succ_inj.mp h)
            simp [flipBit, hlj, this]
        rw [h0, hsucc]
        have ih := bitsToNat_flipBit_ne k (fun l => x l.succ) j
        cases x 0 <;> simp [ih]

/-- Address function `ADDR_k : {0, 1}^{k + 2^k} → {0, 1}`. -/
def addrFn (k : Nat) (x : Assignment (k + 2 ^ k)) : Bool :=
  let addr : Fin k → Bool := fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
  x ⟨k + bitsToNat k addr, Nat.add_lt_add_left (bitsToNat_lt k addr) k⟩

/-- Extended address function `EADDR_{k,g} : {0, 1}^{k + 2^k} → {0, 1}`. -/
def eaddrFn (k : Nat) (g : Assignment k → Bool) (x : Assignment (k + 2 ^ k)) : Bool :=
  let addr : Fin k → Bool := fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
  if g addr then
    x ⟨k + bitsToNat k addr, Nat.add_lt_add_left (bitsToNat_lt k addr) k⟩
  else
    !(x ⟨k + bitsToNat k addr, Nat.add_lt_add_left (bitsToNat_lt k addr) k⟩)

/-- For `k ≥ 1` and any Boolean map `g`, `eaddrFn k g` depends on every address and data bit. -/
theorem eaddrFn_nonDegenerate {k : Nat} (_hk : 1 ≤ k) (g : Assignment k → Bool) :
    NonDegenerate (eaddrFn k g) := by
  intro i _
  by_cases hik : i.val < k
  · let a0 : Assignment (k + 2 ^ k) := fun _ => false
    let addr0 : Fin k → Bool := fun j => a0 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
    let i0 : Fin k := ⟨i.val, hik⟩
    let idx0 := bitsToNat k addr0
    let idx1 := bitsToNat k (flipBit addr0 i0)
    have hne_idx : idx1 ≠ idx0 := bitsToNat_flipBit_ne k addr0 i0
    let y0 : Bool := if g addr0 then false else true
    let y1 : Bool := if g (flipBit addr0 i0) then true else false
    let x : Assignment (k + 2 ^ k) := fun j =>
      if hj : j.val < k then a0 j
      else if j.val = k + idx0 then y0 else y1
    have haddr_x : (fun j : Fin k => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        addr0 := funext fun j => by
      simp [x, j.isLt, addr0]
    have haddr_flip : (fun j : Fin k =>
          flipBit x i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        flipBit addr0 i0 := funext fun j => by
      by_cases hj : j = i0
      · subst hj
        have hjeq : (⟨i0.val, Nat.lt_of_lt_of_le i0.isLt (Nat.le_add_right _ _)⟩ :
            Fin (k + 2 ^ k)) = i := Fin.ext rfl
        rw [hjeq]
        simp [x, a0, addr0, flipBit, hik]
      · have hjne : (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ :
            Fin (k + 2 ^ k)) ≠ i := fun h =>
          hj (Fin.ext (by simpa [i0] using congrArg Fin.val h))
        simp [flipBit, hj, hjne, x, a0, j.isLt, addr0]
    have hg_x : g (fun j : Fin k => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        g addr0 := congrArg g haddr_x
    have hbit_x : bitsToNat k (fun j : Fin k =>
          x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) = idx0 :=
      congrArg (bitsToNat k) haddr_x
    have hfin_x : (⟨k + bitsToNat k (fun j : Fin k =>
          x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩),
          Nat.add_lt_add_left (bitsToNat_lt k _) k⟩ : Fin (k + 2 ^ k)) =
        ⟨k + idx0, Nat.add_lt_add_left (bitsToNat_lt k addr0) k⟩ := Fin.ext (by simp [hbit_x])
    have hfx : eaddrFn k g x = false := by
      dsimp only [eaddrFn]
      rw [hg_x, hfin_x]
      have hy : x ⟨k + idx0, Nat.add_lt_add_left (bitsToNat_lt k addr0) k⟩ = y0 := by
        simp [x]
      rw [hy]; cases hga : g addr0 <;> simp [y0, hga]
    have hg_f : g (fun j : Fin k =>
          flipBit x i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        g (flipBit addr0 i0) := congrArg g haddr_flip
    have hbit_f : bitsToNat k (fun j : Fin k =>
          flipBit x i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) = idx1 :=
      congrArg (bitsToNat k) haddr_flip
    have hfin_f : (⟨k + bitsToNat k (fun j : Fin k =>
          flipBit x i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩),
          Nat.add_lt_add_left (bitsToNat_lt k _) k⟩ : Fin (k + 2 ^ k)) =
        ⟨k + idx1, Nat.add_lt_add_left (bitsToNat_lt k (flipBit addr0 i0)) k⟩ :=
      Fin.ext (by simp [hbit_f])
    have hff : eaddrFn k g (flipBit x i) = true := by
      dsimp only [eaddrFn]
      rw [hg_f, hfin_f]
      have hne_fin : (⟨k + idx1, Nat.add_lt_add_left (bitsToNat_lt k (flipBit addr0 i0)) k⟩ :
          Fin (k + 2 ^ k)) ≠ i := fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      have hy : flipBit x i ⟨k + idx1, Nat.add_lt_add_left (bitsToNat_lt k (flipBit addr0 i0)) k⟩ =
          y1 := by
        simp [flipBit, hne_fin, x, hne_idx]
      rw [hy]; cases hgf : g (flipBit addr0 i0) <;> simp [y1, hgf]
    exact ⟨x, by rw [hfx, hff]; decide⟩
  · have hge : k ≤ i.val := Nat.le_of_not_lt hik
    let idx := i.val - k
    have hidx_lt : idx < 2 ^ k := by have := i.isLt; omega
    let ab := natToBits k idx
    let x : Assignment (k + 2 ^ k) := fun j =>
      if hj : j.val < k then ab ⟨j.val, hj⟩ else false
    have haddr_x : (fun j : Fin k => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        ab := funext fun j => by simp [x, j.isLt]
    have haddr_flip : (fun j : Fin k =>
          flipBit x i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        ab := funext fun j => by
      have hjne : (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ :
          Fin (k + 2 ^ k)) ≠ i := fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; have := j.isLt; omega
      simp [flipBit, hjne, x, j.isLt]
    have hbits : bitsToNat k ab = idx := bitsToNat_natToBits k idx hidx_lt
    have hg_x : g (fun j : Fin k => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        g ab := congrArg g haddr_x
    have hbit_x : bitsToNat k (fun j : Fin k =>
          x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) = idx :=
      (congrArg (bitsToNat k) haddr_x).trans hbits
    have hg_f : g (fun j : Fin k =>
          flipBit x i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        g ab := congrArg g haddr_flip
    have hbit_f : bitsToNat k (fun j : Fin k =>
          flipBit x i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) = idx :=
      (congrArg (bitsToNat k) haddr_flip).trans hbits
    have hfin_x : (⟨k + bitsToNat k (fun j : Fin k =>
          x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩),
          Nat.add_lt_add_left (bitsToNat_lt k _) k⟩ : Fin (k + 2 ^ k)) = i :=
      Fin.ext (by dsimp only [idx] at hbit_x ⊢; simp [hbit_x]; omega)
    have hfin_f : (⟨k + bitsToNat k (fun j : Fin k =>
          flipBit x i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩),
          Nat.add_lt_add_left (bitsToNat_lt k _) k⟩ : Fin (k + 2 ^ k)) = i :=
      Fin.ext (by dsimp only [idx] at hbit_f ⊢; simp [hbit_f]; omega)
    refine ⟨x, ?_⟩
    dsimp only [eaddrFn]
    rw [hg_x, hg_f, hfin_x, hfin_f]
    simp only [flipBit, ↓reduceIte]
    cases g ab <;> cases x i <;> decide

private def optCurValAddr (vals : List Bool) : Option Nat → Bool
  | none => true
  | some w => OracleCircuit.lookup vals w

/-- Shared-`NOT` address path selector generating `2 ^ m` mutually exclusive path wires for
address bits `[xOff .. xOff + m)` using precomputed negated wires `[notOff .. notOff + m)`. -/
def pathSelectAux : Nat → Nat → Nat → Option Nat → Nat → List Nat × List StdGateOp
  | 0, _, _, cur, _ =>
      match cur with
      | none => ([], [])
      | some w => ([w], [])
  | m + 1, xOff, notOff, cur, base =>
      let stepF : Option Nat × List StdGateOp :=
        match cur with
        | none => (some notOff, [])
        | some w => (some base, [StdGateOp.and w notOff])
      let b1 := base + stepF.2.length
      let resL := pathSelectAux m (xOff + 1) (notOff + 1) stepF.1 b1
      let b2 := b1 + resL.2.length
      let stepT : Option Nat × List StdGateOp :=
        match cur with
        | none => (some xOff, [])
        | some w => (some b2, [StdGateOp.and w xOff])
      let resR := pathSelectAux m (xOff + 1) (notOff + 1) stepT.1 (b2 + stepT.2.length)
      (resL.1 ++ resR.1, stepF.2 ++ resL.2 ++ stepT.2 ++ resR.2)

private theorem pathSelectAux_spec :
    ∀ (m xOff notOff : Nat) (cur : Option Nat) (base : Nat),
      (cur.isSome = true ∨ 0 < m) →
      xOff + m ≤ notOff →
      notOff + m ≤ base →
      (∀ w ∈ cur, w < base) →
      let res := pathSelectAux m xOff notOff cur base
      res.1.length = 2 ^ m ∧
      (∀ w ∈ res.1, w < base + res.2.length) ∧
      (∀ (i : Nat) (_hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
      ∀ (vals : List Bool) (_hv : vals.length = base) (a : Fin m → Bool),
        (∀ j : Fin m, OracleCircuit.lookup vals (xOff + j.val) = a j ∧
          OracleCircuit.lookup vals (notOff + j.val) = !(a j)) →
        let vals' := evalStdGates res.2 vals
        (∀ idx : Nat, (hidx : idx < res.1.length) →
          OracleCircuit.lookup vals' (res.1[idx]'hidx) =
            (optCurValAddr vals cur && decide (idx = bitsToNat m a))) ∧
        energyOnAux res.2 vals ≤
          if optCurValAddr vals cur = true then (if cur.isSome = true then m else m - 1) else 0 := by
  intro m
  induction m with
  | zero =>
      intro xOff notOff cur base hok _ _ hcur
      cases cur with
      | none => simp at hok
      | some w =>
          have hw : w < base := hcur w rfl
          refine ⟨rfl, ?_, (fun _ hi => by cases hi), fun vals _ a _ => ?_⟩
          · intro u hu; simp only [pathSelectAux, List.mem_singleton] at hu
            rw [hu]; simp [pathSelectAux, hw]
          · refine ⟨fun idx hidx => ?_, ?_⟩
            · simp only [pathSelectAux, List.length_singleton] at hidx
              have hi0 : idx = 0 := by omega
              subst hi0
              simp [pathSelectAux, evalStdGates, optCurValAddr, bitsToNat]
            · simp [pathSelectAux, energyOnAux]
  | succ m ih =>
      intro xOff notOff cur base _ hxoff hnoff hcur
      let stepF : Option Nat × List StdGateOp :=
        match cur with
        | none => (some notOff, [])
        | some w => (some base, [StdGateOp.and w notOff])
      let b1 := base + stepF.2.length
      have hcurF_some : stepF.1.isSome = true := by cases cur <;> rfl
      have hcurF_mem : ∀ u ∈ stepF.1, u < b1 := by
        cases cur with
        | none => intro u hu; cases hu; simp [b1, stepF]; omega
        | some w => intro u hu; cases hu; simp [b1, stepF]
      let resL := pathSelectAux m (xOff + 1) (notOff + 1) stepF.1 b1
      have ihL := ih (xOff + 1) (notOff + 1) stepF.1 b1 (Or.inl hcurF_some) (by omega)
        (by simp [b1, stepF]; cases cur <;> simp <;> omega) hcurF_mem
      let b2 := b1 + resL.2.length
      let stepT : Option Nat × List StdGateOp :=
        match cur with
        | none => (some xOff, [])
        | some w => (some b2, [StdGateOp.and w xOff])
      have hcurT_some : stepT.1.isSome = true := by cases cur <;> rfl
      have hcurT_mem : ∀ u ∈ stepT.1, u < b2 + stepT.2.length := by
        cases cur with
        | none => intro u hu; cases hu; simp [b2, stepT, b1]; omega
        | some w => intro u hu; cases hu; simp [b2, stepT]
      let resR := pathSelectAux m (xOff + 1) (notOff + 1) stepT.1 (b2 + stepT.2.length)
      have ihR := ih (xOff + 1) (notOff + 1) stepT.1 (b2 + stepT.2.length)
        (Or.inl hcurT_some) (by omega)
        (by simp [b2, b1, stepT, stepF]; cases cur <;> simp <;> omega) hcurT_mem
      have hdef : pathSelectAux (m + 1) xOff notOff cur base =
          (resL.1 ++ resR.1, stepF.2 ++ resL.2 ++ stepT.2 ++ resR.2) := by
        cases cur <;> rfl
      have hlen_res : resL.1.length + resR.1.length = 2 ^ (m + 1) := by
        rw [ihL.1, ihR.1, Nat.pow_succ', Nat.two_mul]
      rw [hdef]
      refine ⟨by rw [List.length_append, hlen_res], ?_, ?_, fun vals hv a ha => ?_⟩
      · intro w hw
        simp only [List.mem_append, List.length_append] at hw ⊢
        rcases hw with hwL | hwR
        · have := ihL.2.1 w hwL; dsimp only [resL, b1] at this ⊢; omega
        · have := ihR.2.1 w hwR; dsimp only [resR, stepT, b2, b1] at this ⊢; omega
      · intro i hi
        simp only [List.length_append] at hi ⊢
        by_cases h1 : i < stepF.2.length
        · rw [List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left (by simp only [List.length_append]; omega),
            List.getElem_append_left h1]
          cases cur with
          | none => simp [stepF] at h1
          | some w =>
              have hi0 : i = 0 := by simp [stepF] at h1; exact h1
              subst hi0
              have hw : w < base := hcur w rfl
              simp [stepF, StdGateOp.inputsLt, hw, show notOff < base by omega]
        · by_cases h2 : i < stepF.2.length + resL.2.length
          · rw [List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_right (Nat.le_of_not_lt h1)]
            have hi_subL : i - stepF.2.length < resL.2.length := by omega
            have hwf := ihL.2.2.1 (i - stepF.2.length) hi_subL
            have hid : b1 + (i - stepF.2.length) = base + i := by dsimp only [b1]; omega
            exact hid ▸ hwf
          · by_cases h3 : i < stepF.2.length + resL.2.length + stepT.2.length
            · rw [List.getElem_append_left (by simp only [List.length_append]; omega),
                List.getElem_append_right (by
                  simp only [List.length_append]; exact Nat.le_of_not_lt h2)]
              cases cur with
              | none => simp [stepT] at h3; omega
              | some w =>
                  have hlenT : stepT.2 = [StdGateOp.and w xOff] := rfl
                  have hlenF : stepF.2 = [StdGateOp.and w notOff] := rfl
                  have hi_eq : i = 1 + resL.2.length := by simp [hlenT, hlenF] at h2 h3; omega
                  have hi0 : i - (stepF.2 ++ resL.2).length = 0 := by simp [hlenF, hi_eq]; omega
                  simp only [hlenT, hi0, List.getElem_cons_zero]
                  have hw : w < b2 := lt_of_lt_of_le (hcur w rfl) (by dsimp only [b2, b1]; omega)
                  have hx_lt : xOff < b2 := by dsimp only [b2, b1]; omega
                  have hid : b2 = base + i := by
                    have hfl : stepF.2.length = 1 := by rw [hlenF]; rfl
                    dsimp only [b2, b1]; omega
                  rw [← hid]
                  simp [StdGateOp.inputsLt, hw, hx_lt]
            · rw [List.getElem_append_right (by
                  simp only [List.length_append]; exact Nat.le_of_not_lt h3)]
              have hi_subR : i - (stepF.2.length + resL.2.length + stepT.2.length) < resR.2.length := by
                omega
              have hwf := ihR.2.2.1 (i - (stepF.2.length + resL.2.length + stepT.2.length)) hi_subR
              have hid : b2 + stepT.2.length +
                  (i - (stepF.2.length + resL.2.length + stepT.2.length)) = base + i := by
                dsimp only [b2, b1]; omega
              rw [hid] at hwf
              simpa only [List.length_append] using hwf
      · let aTail : Fin m → Bool := fun j => a j.succ
        let valsF0 := evalStdGates stepF.2 vals
        let valsF := evalStdGates resL.2 valsF0
        let valsT0 := evalStdGates stepT.2 valsF
        let valsT := evalStdGates resR.2 valsT0
        have hvF0 : valsF0.length = b1 := by dsimp only [valsF0, b1]; rw [evalStdGates_length, hv]
        have hvF : valsF.length = b2 := by
          dsimp only [valsF, b2]; rw [evalStdGates_length, hvF0, Nat.add_assoc]
        have hvT0 : valsT0.length = b2 + stepT.2.length := by
          dsimp only [valsT0]; rw [evalStdGates_length, hvF]
        have hlitsF0 : ∀ j : Fin m,
            OracleCircuit.lookup valsF0 (xOff + 1 + j.val) = aTail j ∧
            OracleCircuit.lookup valsF0 (notOff + 1 + j.val) = !(aTail j) := fun j => by
          have hj := ha j.succ
          have h1 : xOff + j.succ.val = xOff + 1 + j.val := by simp [Fin.val_succ]; omega
          have h2 : notOff + j.succ.val = notOff + 1 + j.val := by simp [Fin.val_succ]; omega
          dsimp only [valsF0]
          rw [evalStdGates_prefix stepF.2 vals (by rw [hv]; omega),
            evalStdGates_prefix stepF.2 vals (by rw [hv]; omega)]
          exact ⟨h1 ▸ hj.1, h2 ▸ hj.2⟩
        have hx0_F0 : OracleCircuit.lookup valsF0 xOff = a 0 := by
          dsimp only [valsF0]
          rw [evalStdGates_prefix stepF.2 vals (by rw [hv]; omega)]
          exact (ha 0).1
        have hn0_F0 : OracleCircuit.lookup valsF0 notOff = !(a 0) := by
          dsimp only [valsF0]
          rw [evalStdGates_prefix stepF.2 vals (by rw [hv]; omega)]
          exact (ha 0).2
        have hx0_F : OracleCircuit.lookup valsF xOff = a 0 := by
          dsimp only [valsF]
          rw [evalStdGates_prefix resL.2 valsF0 (by rw [hvF0]; dsimp only [b1]; omega)]
          exact hx0_F0
        have hlitsF : ∀ j : Fin m,
            OracleCircuit.lookup valsF (xOff + 1 + j.val) = aTail j ∧
            OracleCircuit.lookup valsF (notOff + 1 + j.val) = !(aTail j) := fun j => by
          dsimp only [valsF]
          rw [evalStdGates_prefix resL.2 valsF0 (by rw [hvF0]; dsimp only [b1]; omega),
            evalStdGates_prefix resL.2 valsF0 (by rw [hvF0]; dsimp only [b1]; omega)]
          exact hlitsF0 j
        have hlitsT0 : ∀ j : Fin m,
            OracleCircuit.lookup valsT0 (xOff + 1 + j.val) = aTail j ∧
            OracleCircuit.lookup valsT0 (notOff + 1 + j.val) = !(aTail j) := fun j => by
          dsimp only [valsT0]
          rw [evalStdGates_prefix stepT.2 valsF (by rw [hvF]; dsimp only [b2, b1]; omega),
            evalStdGates_prefix stepT.2 valsF (by rw [hvF]; dsimp only [b2, b1]; omega)]
          exact hlitsF j
        have ihLv := ihL.2.2.2 valsF0 hvF0 aTail hlitsF0
        have ihRv := ihR.2.2.2 valsT0 hvT0 aTail hlitsT0
        have hpF_eq : optCurValAddr valsF0 stepF.1 = (optCurValAddr vals cur && !(a 0)) := by
          have hna0 : OracleCircuit.lookup vals notOff = !(a 0) := by simpa using (ha 0).2
          cases cur with
          | none => simp [stepF, optCurValAddr, hn0_F0]
          | some w =>
              dsimp only [stepF, valsF0, evalStdGates, optCurValAddr, StdGateOp.eval]
              rw [lookup_append_singleton_eq hv, hna0]
        have hpT_eq : optCurValAddr valsT0 stepT.1 = (optCurValAddr vals cur && a 0) := by
          cases cur with
          | none =>
              dsimp only [stepT, optCurValAddr, valsT0, evalStdGates]
              exact hx0_F
          | some w =>
              dsimp only [stepT, valsT0, evalStdGates, optCurValAddr, StdGateOp.eval]
              rw [lookup_append_singleton_eq hvF, hx0_F]
              have hw_eq : OracleCircuit.lookup valsF w = OracleCircuit.lookup vals w := by
                dsimp only [valsF, valsF0]
                rw [evalStdGates_prefix resL.2 valsF0 (by
                    rw [hvF0]; exact lt_of_lt_of_le (hcur w rfl) (by dsimp only [b1]; omega)),
                  evalStdGates_prefix stepF.2 vals (hv.symm ▸ hcur w rfl)]
              rw [hw_eq]
        have hvals_app :
            evalStdGates (stepF.2 ++ resL.2 ++ stepT.2 ++ resR.2) vals = valsT := by
          dsimp only [valsT, valsT0, valsF, valsF0]
          rw [evalStdGates_append, evalStdGates_append, evalStdGates_append]
        have hstepF_e : energyOnAux stepF.2 vals ≤
            if optCurValAddr vals cur && !(a 0) then 1 else 0 := by
          have hna0 : OracleCircuit.lookup vals notOff = !(a 0) := by simpa using (ha 0).2
          cases cur with
          | none => simp [stepF, energyOnAux]
          | some w =>
              simp only [stepF, energyOnAux, StdGateOp.eval, StdGateOp.isInnerGate,
                optCurValAddr, hna0]
              rw [Bool.true_and, Nat.add_zero]; exact le_rfl
        have hstepT_e : energyOnAux stepT.2 valsF ≤
            if optCurValAddr vals cur && a 0 then 1 else 0 := by
          cases cur with
          | none => simp [stepT, energyOnAux]
          | some w =>
              have hw_eq : OracleCircuit.lookup valsF w = OracleCircuit.lookup vals w := by
                dsimp only [valsF, valsF0]
                rw [evalStdGates_prefix resL.2 valsF0 (by
                    rw [hvF0]; exact lt_of_lt_of_le (hcur w rfl) (by dsimp only [b1]; omega)),
                  evalStdGates_prefix stepF.2 vals (hv.symm ▸ hcur w rfl)]
              simp only [stepT, energyOnAux, StdGateOp.eval, StdGateOp.isInnerGate,
                optCurValAddr, hx0_F, hw_eq]
              rw [Bool.true_and, Nat.add_zero]; exact le_rfl
        have hbits_split : bitsToNat (m + 1) a =
            (if a 0 then 2 ^ m else 0) + bitsToNat m aTail := rfl
        have hresL_agree : ∀ j (hj : j < resL.1.length),
            OracleCircuit.lookup valsT (resL.1[j]'hj) =
            OracleCircuit.lookup valsF (resL.1[j]'hj) := fun j hj => by
          have hw_lt : resL.1[j] < b2 := ihL.2.1 _ (List.getElem_mem hj)
          dsimp only [valsT, valsT0]
          rw [evalStdGates_prefix resR.2 valsT0 (by
              rw [hvT0]; exact lt_of_lt_of_le hw_lt (Nat.le_add_right _ _)),
            evalStdGates_prefix stepT.2 valsF (by rw [hvF]; exact hw_lt)]
        rw [hvals_app]
        refine ⟨fun idx hidx => ?_, ?_⟩
        · rw [List.length_append] at hidx
          by_cases hL : idx < resL.1.length
          · rw [List.getElem_append_left hL, hresL_agree idx hL, ihLv.1 idx hL, hpF_eq,
              hbits_split]
            have hbt := bitsToNat_lt m aTail
            have hidx_lt : idx < 2 ^ m := ihL.1 ▸ hL
            cases a 0 <;> cases optCurValAddr vals cur
            · rfl
            · simp
            · rfl
            · simp only [Bool.true_and, ↓reduceIte]
              exact (decide_eq_false (by omega : idx ≠ 2 ^ m + bitsToNat m aTail)).symm
          · rw [List.getElem_append_right (Nat.le_of_not_lt hL)]
            have hR_lt : idx - resL.1.length < resR.1.length := by omega
            rw [ihRv.1 (idx - resL.1.length) hR_lt, hpT_eq, hbits_split]
            have hidx_ge : 2 ^ m ≤ idx := ihL.1 ▸ Nat.le_of_not_lt hL
            have hbt := bitsToNat_lt m aTail
            cases a 0 <;> cases optCurValAddr vals cur
            · rfl
            · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                Nat.zero_add]
              exact (decide_eq_false (by omega : idx ≠ bitsToNat m aTail)).symm
            · rfl
            · simp only [Bool.true_and, ↓reduceIte]
              apply decide_eq_decide.mpr
              rw [ihL.1]; omega
        · rw [energyOnAux_append, energyOnAux_append, energyOnAux_append,
            evalStdGates_append, evalStdGates_append, evalStdGates_append]
          change energyOnAux stepF.2 vals + energyOnAux resL.2 valsF0 +
            energyOnAux stepT.2 valsF + energyOnAux resR.2 valsT0 ≤ _
          have hL_en := ihLv.2
          have hR_en := ihRv.2
          rw [hpF_eq, hcurF_some] at hL_en
          rw [hpT_eq, hcurT_some] at hR_en
          dsimp only [resL, resR] at hL_en hR_en ⊢
          have hN : cur.isSome = false →
              energyOnAux stepF.2 vals = 0 ∧ energyOnAux stepT.2 valsF = 0 := by
            cases cur with
            | none => intro _; simp [stepF, stepT, energyOnAux]
            | some _ => intro h; cases h
          exact (pathSelect_step_le cur.isSome (a 0) (optCurValAddr vals cur) m
            _ _ _ _ hstepF_e hstepT_e hL_en hR_en hN).trans (by cases cur <;> simp)

/-- Leaf `AND` gates for `ADDR_k` pairing each path wire `p` with data input `y_{idx}`. -/
def buildAddrLeaves : List Nat → Nat → Nat → List Nat × List StdGateOp
  | [], _, _ => ([], [])
  | p :: ps, yOff, base =>
      let tl := buildAddrLeaves ps (yOff + 1) (base + 1)
      (base :: tl.1, StdGateOp.and p yOff :: tl.2)

private theorem buildAddrLeaves_allFalse :
    ∀ (ps : List Nat) (yOff base : Nat) (vals : List Bool),
      vals.length = base →
      (∀ p ∈ ps, p < base) →
      (∀ p ∈ ps, OracleCircuit.lookup vals p = false) →
      let res := buildAddrLeaves ps yOff base
      let vals' := evalStdGates res.2 vals
      (∀ w ∈ res.1, OracleCircuit.lookup vals' w = false) ∧
      energyOnAux res.2 vals = 0 := by
  intro ps
  induction ps with
  | nil =>
      intro yOff base vals _ _ _
      simp [buildAddrLeaves, evalStdGates, energyOnAux]
  | cons p rest ih =>
      intro yOff base vals hv hps hfalse
      dsimp only [buildAddrLeaves]
      have hp0 : OracleCircuit.lookup vals p = false := hfalse p List.mem_cons_self
      have hst : StdGateOp.eval vals (StdGateOp.and p yOff) = false := by
        dsimp only [StdGateOp.eval]; rw [hp0]; rfl
      let vals1 := vals ++ [false]
      have hagree : ∀ u < base, OracleCircuit.lookup vals1 u = OracleCircuit.lookup vals u :=
        fun u hu => lookup_append_left_lt (hv.symm ▸ hu)
      have ihr := ih (yOff + 1) (base + 1) vals1 (by simp [vals1, hv])
        (fun u hu => lt_of_lt_of_le (hps u (List.mem_cons_of_mem _ hu)) (Nat.le_succ _))
        (fun u hu => (hagree u (hps u (List.mem_cons_of_mem _ hu))).trans
          (hfalse u (List.mem_cons_of_mem _ hu)))
      refine ⟨fun w hw => ?_, ?_⟩
      · rcases List.mem_cons.mp hw with hwb | hw'
        · rw [hwb]; dsimp only [evalStdGates]; rw [hst]
          rw [evalStdGates_prefix (buildAddrLeaves rest (yOff + 1) (base + 1)).2 vals1
            (by simp [vals1, hv])]
          exact lookup_append_singleton_eq hv
        · dsimp only [evalStdGates]; rw [hst]; exact ihr.1 w hw'
      · dsimp only [energyOnAux, StdGateOp.isInnerGate]; rw [hst]
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ihr.2

private theorem buildAddrLeaves_spec :
    ∀ (ps : List Nat) (yOff base : Nat),
      (∀ p ∈ ps, p < base) →
      yOff + ps.length ≤ base →
      let res := buildAddrLeaves ps yOff base
      res.1.length = ps.length ∧
      (∀ w ∈ res.1, w < base + res.2.length) ∧
      (∀ (i : Nat) (_hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
      ∀ (vals : List Bool) (_hv : vals.length = base) (tgt : Nat) (_ht : tgt < ps.length),
        (∀ j (hj : j < ps.length), OracleCircuit.lookup vals (ps[j]'hj) = decide (j = tgt)) →
        let vals' := evalStdGates res.2 vals
        wireTrueCount vals' res.1 ≤ 1 ∧
        (res.1.any fun w => OracleCircuit.lookup vals' w) =
          OracleCircuit.lookup vals (yOff + tgt) ∧
        energyOnAux res.2 vals ≤ 1 := by
  intro ps
  induction ps with
  | nil =>
      intro yOff base _ _
      simp only [buildAddrLeaves, List.length_nil, Nat.add_zero]
      refine ⟨trivial, (fun _ h => by cases h), (fun _ hi => by cases hi), fun vals _ tgt ht _ => ?_⟩
      omega
  | cons p rest ih =>
      intro yOff base hps hy
      have hps' : ∀ u ∈ rest, u < base + 1 := fun u hu =>
        lt_of_lt_of_le (hps u (List.mem_cons_of_mem _ hu)) (Nat.le_succ _)
      have ih' := ih (yOff + 1) (base + 1) hps' (by rw [List.length_cons] at hy; omega)
      dsimp only [buildAddrLeaves]
      let tl := buildAddrLeaves rest (yOff + 1) (base + 1)
      refine ⟨by rw [List.length_cons, List.length_cons, ih'.1], ?_, ?_,
        fun vals hv tgt ht hmatch => ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · rw [List.length_cons]; omega
        · exact lt_of_lt_of_le (ih'.2.1 w hw') (by rw [List.length_cons]; omega)
      · intro i hi
        rcases i with _ | i
        · have hy0 : yOff < base := by rw [List.length_cons] at hy; omega
          simp [StdGateOp.inputsLt, hps p List.mem_cons_self, hy0]
        · simp only [List.getElem_cons_succ]
          have hwf := ih'.2.2.1 i (by rw [List.length_cons] at hi; omega)
          have hid : base + 1 + i = base + (i + 1) := by omega
          exact hid ▸ hwf
      · let hp_val := OracleCircuit.lookup vals p
        let v0 := hp_val && OracleCircuit.lookup vals yOff
        let vals1 := vals ++ [v0]
        have hv1 : vals1.length = base + 1 := by simp [vals1, hv]
        have hstep : StdGateOp.eval vals (StdGateOp.and p yOff) = v0 := rfl
        have hb_eq : OracleCircuit.lookup (evalStdGates tl.2 vals1) base = v0 := by
          rw [evalStdGates_prefix tl.2 vals1 (by rw [hv1]; omega)]
          exact lookup_append_singleton_eq hv
        have hagree1 : ∀ u < base, OracleCircuit.lookup vals1 u = OracleCircuit.lookup vals u :=
          fun u hu => lookup_append_left_lt (hv.symm ▸ hu)
        cases tgt with
        | zero =>
            have hp_true : hp_val = true := hmatch 0 (by simp)
            have hv0_eq : v0 = OracleCircuit.lookup vals yOff := by simp [v0, hp_true]
            have hrest_false : ∀ u ∈ rest, OracleCircuit.lookup vals1 u = false := fun u hu => by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
              have hlt : rest[j] < base := hps _ (List.mem_cons_of_mem _ hu)
              rw [hagree1 _ hlt]
              have hm := hmatch (j + 1) (by simp; omega)
              simp at hm; exact hm
            have htl0 := buildAddrLeaves_allFalse rest (yOff + 1) (base + 1) vals1 hv1 hps'
              hrest_false
            have hcnt_tl : wireTrueCount (evalStdGates tl.2 vals1) tl.1 = 0 := by
              unfold wireTrueCount
              rw [List.count_eq_zero, List.mem_map]
              rintro ⟨w, hw, hv'⟩
              rw [htl0.1 w hw] at hv'; cases hv'
            have hany_tl : (tl.1.any fun w => OracleCircuit.lookup (evalStdGates tl.2 vals1) w) =
                false := by
              apply Bool.eq_false_iff.mpr
              intro h; rw [List.any_eq_true] at h
              rcases h with ⟨w, hw, hv'⟩
              rw [htl0.1 w hw] at hv'; cases hv'
            dsimp only [evalStdGates, energyOnAux, StdGateOp.isInnerGate]
            rw [hstep]
            change wireTrueCount (evalStdGates tl.2 vals1) (base :: tl.1) ≤ 1 ∧
              ((base :: tl.1).any fun w => OracleCircuit.lookup (evalStdGates tl.2 vals1) w) =
                OracleCircuit.lookup vals (yOff + 0) ∧
              (if (true && v0) = true then 1 else 0) + energyOnAux tl.2 vals1 ≤ 1
            rw [List.any_cons, hb_eq, hv0_eq, hany_tl, htl0.2]
            refine ⟨?_, by simp, by split_ifs <;> omega⟩
            unfold wireTrueCount
            simp only [List.map_cons, List.count_cons, hb_eq]
            unfold wireTrueCount at hcnt_tl
            rw [hcnt_tl]; split_ifs <;> omega
        | succ tgt' =>
            have hp_false : hp_val = false := by
              have h0 := hmatch 0 (by simp)
              simp at h0; exact h0
            have hv0_eq : v0 = false := by simp [v0, hp_false]
            have hrest_m : ∀ j (hj : j < rest.length),
                OracleCircuit.lookup vals1 (rest[j]'hj) = decide (j = tgt') := fun j hj => by
              have hlt : rest[j] < base :=
                hps _ (List.mem_cons_of_mem _ (List.getElem_mem hj))
              rw [hagree1 _ hlt]
              have hm := hmatch (j + 1) (by simp; omega)
              simp only [List.getElem_cons_succ] at hm
              simpa [Nat.succ_eq_add_one] using hm
            have hy_lt : yOff + 1 + tgt' < base := by
              rw [List.length_cons] at hy ht; omega
            have ihv := ih'.2.2.2 vals1 hv1 tgt' (by rw [List.length_cons] at ht; omega) hrest_m
            have hy_eq : OracleCircuit.lookup vals1 (yOff + 1 + tgt') =
                OracleCircuit.lookup vals (yOff + (tgt' + 1)) := by
              rw [hagree1 _ hy_lt, Nat.add_assoc, Nat.add_comm 1 tgt']
            dsimp only [evalStdGates, energyOnAux, StdGateOp.isInnerGate]
            rw [hstep]
            change wireTrueCount (evalStdGates tl.2 vals1) (base :: tl.1) ≤ 1 ∧
              ((base :: tl.1).any fun w => OracleCircuit.lookup (evalStdGates tl.2 vals1) w) =
                OracleCircuit.lookup vals (yOff + (tgt' + 1)) ∧
              (if (true && v0) = true then 1 else 0) + energyOnAux tl.2 vals1 ≤ 1
            rw [List.any_cons, hb_eq, hv0_eq, Bool.false_or, ihv.2.1, hy_eq]
            refine ⟨?_, rfl, ?_⟩
            · unfold wireTrueCount
              simp only [List.map_cons, List.count_cons, hb_eq, hv0_eq]
              have h1 := ihv.1; unfold wireTrueCount at h1; simpa using h1
            · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihv.2.2

/-- Explicit `ADDR_k` circuit proving `Lemma 3` (`energy ≤ 3 * k`). -/
def addrCircuit (k : Nat) : StdCircuit (k + 2 ^ k) :=
  if k = 0 then ⟨[], 0⟩
  else
    let n := k + 2 ^ k
    let gsNot := (List.finRange k).map fun i : Fin k => StdGateOp.not i.val
    let sel := pathSelectAux k 0 n none (n + k)
    let leaves := buildAddrLeaves sel.1 k (n + k + sel.2.length)
    let ors := balancedOrAux leaves.1 (n + k + sel.2.length + leaves.2.length)
    ⟨gsNot ++ sel.2 ++ leaves.2 ++ ors.2, ors.1⟩

private theorem gsNot_addr_spec (k : Nat) :
    let n := k + 2 ^ k
    let gsNot := (List.finRange k).map fun i : Fin k => StdGateOp.not i.val
    gsNot.length = k ∧
    (∀ (i : Nat) (_hi : i < gsNot.length), gsNot[i].inputsLt (n + i) = true) ∧
    ∀ (x : Assignment n),
      let vals0 := evalStdGates gsNot (List.ofFn x)
      vals0.length = n + k ∧
      (∀ j : Fin k,
        OracleCircuit.lookup vals0 j.val =
          x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ ∧
        OracleCircuit.lookup vals0 (n + j.val) =
          !(x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩)) ∧
      energyOnAux gsNot (List.ofFn x) ≤ k := by
  dsimp only
  have hlen : ((List.finRange k).map fun i : Fin k => StdGateOp.not i.val).length = k := by simp
  refine ⟨hlen, fun i hi => ?_, fun x => ?_⟩
  · simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, StdGateOp.inputsLt,
      decide_eq_true_eq]
    rw [hlen] at hi
    exact Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · let gsNot := (List.finRange k).map fun i : Fin k => StdGateOp.not i.val
    let vals0 := evalStdGates gsNot (List.ofFn x)
    have hgs_eq : ((List.finRange k).map fun i : Fin k => StdGateOp.not i.val) = gsNot := rfl
    have hv0 : vals0.length = k + 2 ^ k + k := by
      dsimp only [vals0]; rw [evalStdGates_length, List.length_ofFn, ← hgs_eq, hlen]
    refine ⟨hv0, fun j => ⟨?_, ?_⟩, ?_⟩
    · rw [hgs_eq]
      rw [evalStdGates_prefix gsNot (List.ofFn x) (by
        rw [List.length_ofFn]; exact Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _))]
      exact lookup_ofFn x (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _))
    · have hsp : gsNot = gsNot.take j.val ++ gsNot[j.val] :: gsNot.drop (j.val + 1) := by
        have htk := List.take_append_drop j.val gsNot
        rw [List.drop_eq_getElem_cons (by rw [← hgs_eq, hlen]; exact j.isLt)] at htk
        exact htk.symm
      rw [hgs_eq]
      conv_lhs => rw [hsp, evalStdGates_append]
      dsimp only [evalStdGates]
      let pfx := evalStdGates (gsNot.take j.val) (List.ofFn x)
      have hpfx_len : pfx.length = k + 2 ^ k + j.val := by
        dsimp only [pfx]
        rw [evalStdGates_length, List.length_ofFn,
          List.length_take_of_le (by rw [← hgs_eq, hlen]; omega)]
      rw [evalStdGates_prefix (gsNot.drop (j.val + 1)) _ (by
        rw [List.length_append, List.length_singleton, hpfx_len]; omega)]
      rw [lookup_append_singleton_eq hpfx_len]
      have hgate : gsNot[j.val]'(by rw [← hgs_eq, hlen]; exact j.isLt) = StdGateOp.not j.val := by
        simp [gsNot]
      rw [hgate]
      dsimp only [StdGateOp.eval, pfx]
      rw [evalStdGates_prefix (gsNot.take j.val) (List.ofFn x) (by
        rw [List.length_ofFn]; exact Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _))]
      rw [lookup_ofFn x (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _))]
    · rw [energyOnAux_eq_card]
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin, hlen])

/-- **`[SSWX19-E5]` `Lemma 3` (`sswx19_lem3_addr_ub`):**
For every `k : Nat`, `EC(ADDR_k) ≤ 3 * k`. -/
theorem sswx19_lem3_addr_ub (k : Nat) :
    energyComplexity (addrFn k) ≤ 3 * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hconst0 : (⟨[], 0⟩ : StdCircuit (0 + 2 ^ 0)).WellFormed :=
      StdCircuit.wellFormed_of_forall (by decide) (fun _ hi => by cases hi)
    have hcomp0 : (⟨[], 0⟩ : StdCircuit (0 + 2 ^ 0)).Computes (addrFn 0) := fun x => by
      simp [StdCircuit.eval, StdCircuit.evalWire, evalStdGates, addrFn, bitsToNat]; rfl
    have he0 : (⟨[], 0⟩ : StdCircuit (0 + 2 ^ 0)).energy ≤ 3 * 0 :=
      StdCircuit.energy_le_of_forall fun x => by simp [StdCircuit.energyOn, energyOnAux]
    exact (energyComplexity_le hconst0 hcomp0).trans he0
  · let n := k + 2 ^ k
    let gsNot := (List.finRange k).map fun i : Fin k => StdGateOp.not i.val
    let sel := pathSelectAux k 0 n none (n + k)
    let bL := n + k + sel.2.length
    let leaves := buildAddrLeaves sel.1 k bL
    let bO := bL + leaves.2.length
    let ors := balancedOrAux leaves.1 bO
    let rawC : StdCircuit n := ⟨gsNot ++ sel.2 ++ leaves.2 ++ ors.2, ors.1⟩
    have hgsNot_len : gsNot.length = k := by simp [gsNot]
    have hnot := gsNot_addr_spec k
    have hsel := pathSelectAux_spec k 0 n none (n + k) (Or.inr hk_pos)
      (by dsimp only [n]; rw [Nat.zero_add]; exact Nat.le_add_right k (2 ^ k)) le_rfl (fun _ h => by cases h)
    have hleaves := buildAddrLeaves_spec sel.1 k bL hsel.2.1
      (by rw [hsel.1]; dsimp only [bL, sel, n]; omega)
    have hleaves_ne : leaves.1 ≠ [] := by
      intro heq
      have hl0 : leaves.1.length = 0 := by rw [heq]; rfl
      rw [hleaves.1, hsel.1] at hl0
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega
    have hors := balancedOrAux_spec leaves.1 hleaves_ne bO hleaves.2.1
    have hwf : rawC.WellFormed := by
      refine StdCircuit.wellFormed_of_forall ?_ ?_
      · dsimp only [rawC]; simp only [List.length_append, hgsNot_len]
        have := hors.1; dsimp only [ors, bO, bL] at this ⊢; omega
      · intro i hi
        dsimp only [rawC] at hi ⊢
        simp only [List.length_append, hgsNot_len] at hi
        by_cases h1 : i < k
        · rw [List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
            List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
            List.getElem_append_left (by rw [hgsNot_len]; exact h1)]
          exact hnot.2.1 i (by rw [hnot.1]; exact h1)
        · by_cases h2 : i < k + sel.2.length
          · rw [List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
              List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
              List.getElem_append_right (by rw [hgsNot_len]; omega)]
            have hwf1 := hsel.2.2.1 (i - k) (by dsimp only [sel] at h2 ⊢; omega)
            have hid : n + k + (i - k) = n + i := by omega
            rw [hid] at hwf1
            simpa only [hgsNot_len] using hwf1
          · by_cases h3 : i < k + sel.2.length + leaves.2.length
            · rw [List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                List.getElem_append_right (by simp only [List.length_append, hgsNot_len]; omega)]
              have hwf2 := hleaves.2.2.1 (i - (k + sel.2.length))
                (by dsimp only [leaves] at h3 ⊢; omega)
              have hid : bL + (i - (k + sel.2.length)) = n + i := by dsimp only [bL]; omega
              rw [hid] at hwf2
              simpa only [List.length_append, hgsNot_len] using hwf2
            · rw [List.getElem_append_right (by simp only [List.length_append, hgsNot_len]; omega)]
              have hwf3 := hors.2.1 (i - (k + sel.2.length + leaves.2.length))
                (by dsimp only [ors] at hi ⊢; omega)
              have hid : bO + (i - (k + sel.2.length + leaves.2.length)) = n + i := by
                dsimp only [bO, bL]; omega
              rw [hid] at hwf3
              simpa only [List.length_append, hgsNot_len] using hwf3
    have hcomp : rawC.Computes (addrFn k) := fun x => by
      have hnv := hnot.2.2 x
      let vals0 := evalStdGates gsNot (List.ofFn x)
      let vals1 := evalStdGates sel.2 vals0
      let vals2 := evalStdGates leaves.2 vals1
      have hv1 : vals1.length = bL := by dsimp only [vals1, bL]; rw [evalStdGates_length, hnv.1]
      have hv2 : vals2.length = bO := by dsimp only [vals2, bO]; rw [evalStdGates_length, hv1]
      let addr : Fin k → Bool :=
        fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
      have hlits0 : ∀ j : Fin k, OracleCircuit.lookup vals0 (0 + j.val) = addr j ∧
          OracleCircuit.lookup vals0 (n + j.val) = !(addr j) := fun j => by
        simpa [Nat.zero_add] using hnv.2.1 j
      have hsel_v := hsel.2.2.2 vals0 hnv.1 addr hlits0
      let tgt := bitsToNat k addr
      have htgt_lt : tgt < sel.1.length := hsel.1.symm ▸ bitsToNat_lt k addr
      have hmatch : ∀ j (hj : j < sel.1.length),
          OracleCircuit.lookup vals1 (sel.1[j]'hj) = decide (j = tgt) := fun j hj => by
        simpa [optCurValAddr] using hsel_v.1 j hj
      have hl_v := hleaves.2.2.2 vals1 hv1 tgt htgt_lt hmatch
      have ho_v := hors.2.2.2 vals2 hv2
      have hy_eq : OracleCircuit.lookup vals1 (k + tgt) = addrFn k x := by
        dsimp only [vals1]
        have hkt_lt : k + tgt < n := Nat.add_lt_add_left (bitsToNat_lt k addr) k
        rw [evalStdGates_prefix sel.2 vals0 (by rw [hnv.1]; omega)]
        dsimp only [vals0]
        rw [evalStdGates_prefix gsNot (List.ofFn x) (by rw [List.length_ofFn]; exact hkt_lt)]
        exact lookup_ofFn x hkt_lt
      dsimp only [StdCircuit.eval, StdCircuit.evalWire, rawC]
      rw [evalStdGates_append, evalStdGates_append, evalStdGates_append]
      change OracleCircuit.lookup (evalStdGates ors.2 vals2) ors.1 = addrFn k x
      rw [ho_v.1, hl_v.2.1, hy_eq]
    have hen : rawC.energy ≤ 3 * k := by
      refine StdCircuit.energy_le_of_forall fun x => ?_
      have hnv := hnot.2.2 x
      let vals0 := evalStdGates gsNot (List.ofFn x)
      let vals1 := evalStdGates sel.2 vals0
      let vals2 := evalStdGates leaves.2 vals1
      have hv1 : vals1.length = bL := by dsimp only [vals1, bL]; rw [evalStdGates_length, hnv.1]
      have hv2 : vals2.length = bO := by dsimp only [vals2, bO]; rw [evalStdGates_length, hv1]
      let addr : Fin k → Bool :=
        fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
      have hlits0 : ∀ j : Fin k, OracleCircuit.lookup vals0 (0 + j.val) = addr j ∧
          OracleCircuit.lookup vals0 (n + j.val) = !(addr j) := fun j => by
        simpa [Nat.zero_add] using hnv.2.1 j
      have hsel_v := hsel.2.2.2 vals0 hnv.1 addr hlits0
      let tgt := bitsToNat k addr
      have htgt_lt : tgt < sel.1.length := hsel.1.symm ▸ bitsToNat_lt k addr
      have hmatch : ∀ j (hj : j < sel.1.length),
          OracleCircuit.lookup vals1 (sel.1[j]'hj) = decide (j = tgt) := fun j hj => by
        simpa [optCurValAddr] using hsel_v.1 j hj
      have hl_v := hleaves.2.2.2 vals1 hv1 tgt htgt_lt hmatch
      have ho_v := hors.2.2.2 vals2 hv2
      have hsel_en : energyOnAux sel.2 vals0 ≤ k - 1 := by
        simpa [optCurValAddr] using hsel_v.2
      have hor_en : energyOnAux ors.2 vals2 ≤ k := by
        have h := ho_v.2 hl_v.1
        have hclog : clog2 leaves.1.length ≤ k := by
          rw [hleaves.1, hsel.1, clog2_two_pow]
        dsimp only [ors] at h ⊢
        split_ifs at h <;> omega
      dsimp only [StdCircuit.energyOn, rawC]
      simp only [energyOnAux_append, evalStdGates_append]
      change energyOnAux gsNot (List.ofFn x) + energyOnAux sel.2 vals0 +
        energyOnAux leaves.2 vals1 + energyOnAux ors.2 vals2 ≤ 3 * k
      have he0 : energyOnAux gsNot (List.ofFn x) ≤ k := hnv.2.2
      have heL : energyOnAux leaves.2 vals1 ≤ 1 := hl_v.2.2
      omega
    exact (energyComplexity_le hwf hcomp).trans hen

/-- `C0` leaves for `EADDR_{k,g}`: `y_x ∧ p_x` when `g(x) = false`, or `p_x` when `g(x) = true`. -/
def buildEaddrC0 : List Nat → List Bool → Nat → Nat → List Nat × List StdGateOp
  | p :: ps, false :: gs, yOff, base =>
      let tl := buildEaddrC0 ps gs (yOff + 1) (base + 1)
      (base :: tl.1, StdGateOp.and p yOff :: tl.2)
  | p :: ps, true :: gs, yOff, base =>
      let tl := buildEaddrC0 ps gs (yOff + 1) base
      (p :: tl.1, tl.2)
  | _, _, _, _ => ([], [])

/-- `C1` leaves for `EADDR_{k,g}`: `y_x ∧ p_x` when `g(x) = true`, omitted when `g(x) = false`. -/
def buildEaddrC1 : List Nat → List Bool → Nat → Nat → List Nat × List StdGateOp
  | p :: ps, true :: gs, yOff, base =>
      let tl := buildEaddrC1 ps gs (yOff + 1) (base + 1)
      (base :: tl.1, StdGateOp.and p yOff :: tl.2)
  | _ :: ps, false :: gs, yOff, base =>
      buildEaddrC1 ps gs (yOff + 1) base
  | _, _, _, _ => ([], [])

private theorem buildEaddr_allFalse :
    ∀ (ps : List Nat) (gs : List Bool) (yOff base : Nat) (vals : List Bool),
      vals.length = base →
      (∀ p ∈ ps, p < base) →
      (∀ p ∈ ps, OracleCircuit.lookup vals p = false) →
      ((∀ w ∈ (buildEaddrC0 ps gs yOff base).1,
          OracleCircuit.lookup (evalStdGates (buildEaddrC0 ps gs yOff base).2 vals) w = false) ∧
        energyOnAux (buildEaddrC0 ps gs yOff base).2 vals = 0) ∧
      ((∀ w ∈ (buildEaddrC1 ps gs yOff base).1,
          OracleCircuit.lookup (evalStdGates (buildEaddrC1 ps gs yOff base).2 vals) w = false) ∧
        energyOnAux (buildEaddrC1 ps gs yOff base).2 vals = 0) := by
  intro ps
  induction ps with
  | nil =>
      intro gs yOff base vals _ _ _
      simp [buildEaddrC0, buildEaddrC1, evalStdGates, energyOnAux]
  | cons p rest ih =>
      intro gs yOff base vals hv hps hfalse
      cases gs with
      | nil => simp [buildEaddrC0, buildEaddrC1, evalStdGates, energyOnAux]
      | cons g0 gs' =>
          have hp0 : OracleCircuit.lookup vals p = false := hfalse p List.mem_cons_self
          have hps' : ∀ u ∈ rest, u < base := fun u hu => hps u (List.mem_cons_of_mem _ hu)
          have hf' : ∀ u ∈ rest, OracleCircuit.lookup vals u = false :=
            fun u hu => hfalse u (List.mem_cons_of_mem _ hu)
          have hst : StdGateOp.eval vals (StdGateOp.and p yOff) = false := by
            dsimp only [StdGateOp.eval]; rw [hp0]; rfl
          let vals1 := vals ++ [false]
          have hagree : ∀ u < base, OracleCircuit.lookup vals1 u = OracleCircuit.lookup vals u :=
            fun u hu => lookup_append_left_lt (hv.symm ▸ hu)
          have ihr0 := ih gs' (yOff + 1) base vals hv hps' hf'
          have ihr1 := ih gs' (yOff + 1) (base + 1) vals1 (by simp [vals1, hv])
            (fun u hu => lt_of_lt_of_le (hps' u hu) (Nat.le_succ _))
            (fun u hu => (hagree u (hps' u hu)).trans (hf' u hu))
          cases g0
          · refine ⟨⟨fun w hw => ?_, ?_⟩, ihr0.2⟩
            · dsimp only [buildEaddrC0] at hw
              rcases List.mem_cons.mp hw with hwb | hw'
              · rw [hwb]; dsimp only [buildEaddrC0, evalStdGates]; rw [hst]
                rw [evalStdGates_prefix (buildEaddrC0 rest gs' (yOff + 1) (base + 1)).2 vals1
                  (by simp [vals1, hv])]
                exact lookup_append_singleton_eq hv
              · dsimp only [buildEaddrC0, evalStdGates]; rw [hst]; exact ihr1.1.1 w hw'
            · dsimp only [buildEaddrC0, energyOnAux, StdGateOp.isInnerGate]; rw [hst]
              simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihr1.1.2
          · refine ⟨⟨fun w hw => ?_, ihr0.1.2⟩, ⟨fun w hw => ?_, ?_⟩⟩
            · dsimp only [buildEaddrC0] at hw
              rcases List.mem_cons.mp hw with hwp | hw'
              · rw [hwp]; dsimp only [buildEaddrC0]
                rw [evalStdGates_prefix (buildEaddrC0 rest gs' (yOff + 1) base).2 vals
                  (hv.symm ▸ hps p List.mem_cons_self)]
                exact hp0
              · dsimp only [buildEaddrC0]; exact ihr0.1.1 w hw'
            · dsimp only [buildEaddrC1] at hw
              rcases List.mem_cons.mp hw with hwb | hw'
              · rw [hwb]; dsimp only [buildEaddrC1, evalStdGates]; rw [hst]
                rw [evalStdGates_prefix (buildEaddrC1 rest gs' (yOff + 1) (base + 1)).2 vals1
                  (by simp [vals1, hv])]
                exact lookup_append_singleton_eq hv
              · dsimp only [buildEaddrC1, evalStdGates]; rw [hst]; exact ihr1.2.1 w hw'
            · dsimp only [buildEaddrC1, energyOnAux, StdGateOp.isInnerGate]; rw [hst]
              simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihr1.2.2

private theorem buildEaddrC0_spec :
    ∀ (ps : List Nat) (gs : List Bool) (yOff base : Nat)
      (hlen : ps.length = gs.length),
      (∀ p ∈ ps, p < base) →
      yOff + ps.length ≤ base →
      let res := buildEaddrC0 ps gs yOff base
      res.1.length = ps.length ∧
      (∀ w ∈ res.1, w < base + res.2.length) ∧
      (∀ (i : Nat) (_hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
      ∀ (vals : List Bool) (_hv : vals.length = base) (tgt : Nat) (ht : tgt < ps.length),
        (∀ j (hj : j < ps.length), OracleCircuit.lookup vals (ps[j]'hj) = decide (j = tgt)) →
        let vals' := evalStdGates res.2 vals
        wireTrueCount vals' res.1 ≤ 1 ∧
        (res.1.any fun w => OracleCircuit.lookup vals' w) =
          (if gs[tgt]'(by rw [← hlen]; exact ht) then true
            else OracleCircuit.lookup vals (yOff + tgt)) ∧
        energyOnAux res.2 vals ≤ if gs[tgt]'(by rw [← hlen]; exact ht) then 0 else 1 := by
  intro ps
  induction ps with
  | nil =>
      intro gs yOff base hlen _ _
      cases gs with
      | nil =>
          simp only [buildEaddrC0, List.length_nil, Nat.add_zero]
          refine ⟨trivial, (fun _ h => by cases h), (fun _ hi => by cases hi), fun vals _ tgt ht _ => ?_⟩
          omega
      | cons _ _ => simp at hlen
  | cons p rest ih =>
      intro gs yOff base hlen hps hy
      cases gs with
      | nil => simp at hlen
      | cons g0 gs' =>
          have hlen' : rest.length = gs'.length := by simp at hlen; exact hlen
          have hps_b : ∀ u ∈ rest, u < base := fun u hu => hps u (List.mem_cons_of_mem _ hu)
          have hps_s : ∀ u ∈ rest, u < base + 1 := fun u hu =>
            lt_of_lt_of_le (hps_b u hu) (Nat.le_succ _)
          cases g0
          · have ih' := ih gs' (yOff + 1) (base + 1) hlen' hps_s
              (by rw [List.length_cons] at hy; omega)
            dsimp only [buildEaddrC0]
            let tl := buildEaddrC0 rest gs' (yOff + 1) (base + 1)
            refine ⟨by rw [List.length_cons, List.length_cons, ih'.1], ?_, ?_,
              fun vals hv tgt ht hmatch => ?_⟩
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hw'
              · rw [List.length_cons]; omega
              · exact lt_of_lt_of_le (ih'.2.1 w hw') (by rw [List.length_cons]; omega)
            · intro i hi
              rcases i with _ | i
              · have hy0 : yOff < base := by rw [List.length_cons] at hy; omega
                simp [StdGateOp.inputsLt, hps p List.mem_cons_self, hy0]
              · simp only [List.getElem_cons_succ]
                have hwf := ih'.2.2.1 i (by rw [List.length_cons] at hi; omega)
                have hid : base + 1 + i = base + (i + 1) := by omega
                exact hid ▸ hwf
            · let hp_val := OracleCircuit.lookup vals p
              let v0 := hp_val && OracleCircuit.lookup vals yOff
              let vals1 := vals ++ [v0]
              have hv1 : vals1.length = base + 1 := by simp [vals1, hv]
              have hstep : StdGateOp.eval vals (StdGateOp.and p yOff) = v0 := rfl
              have hb_eq : OracleCircuit.lookup (evalStdGates tl.2 vals1) base = v0 := by
                rw [evalStdGates_prefix tl.2 vals1 (by rw [hv1]; omega)]
                exact lookup_append_singleton_eq hv
              have hagree1 : ∀ u < base, OracleCircuit.lookup vals1 u = OracleCircuit.lookup vals u :=
                fun u hu => lookup_append_left_lt (hv.symm ▸ hu)
              cases tgt with
              | zero =>
                  have hp_true : hp_val = true := hmatch 0 (by simp)
                  have hv0_eq : v0 = OracleCircuit.lookup vals yOff := by simp [v0, hp_true]
                  have hrest_false : ∀ u ∈ rest, OracleCircuit.lookup vals1 u = false := fun u hu => by
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
                    have hlt : rest[j] < base := hps_b _ hu
                    rw [hagree1 _ hlt]
                    have hm := hmatch (j + 1) (by simp; omega)
                    simp at hm; exact hm
                  have htl0 := (buildEaddr_allFalse rest gs' (yOff + 1) (base + 1) vals1 hv1 hps_s
                    hrest_false).1
                  have hcnt_tl : wireTrueCount (evalStdGates tl.2 vals1) tl.1 = 0 := by
                    unfold wireTrueCount; rw [List.count_eq_zero, List.mem_map]
                    rintro ⟨w, hw, hv'⟩; rw [htl0.1 w hw] at hv'; cases hv'
                  have hany_tl : (tl.1.any fun w =>
                      OracleCircuit.lookup (evalStdGates tl.2 vals1) w) = false := by
                    apply Bool.eq_false_iff.mpr; intro h; rw [List.any_eq_true] at h
                    rcases h with ⟨w, hw, hv'⟩; rw [htl0.1 w hw] at hv'; cases hv'
                  dsimp only [evalStdGates, energyOnAux, StdGateOp.isInnerGate]
                  rw [hstep]
                  change wireTrueCount (evalStdGates tl.2 vals1) (base :: tl.1) ≤ 1 ∧
                      ((base :: tl.1).any fun w => OracleCircuit.lookup (evalStdGates tl.2 vals1) w) = _ ∧
                      (if (true && v0) = true then 1 else 0) + energyOnAux tl.2 vals1 ≤ _
                  rw [List.any_cons, hb_eq, hany_tl, htl0.2, hv0_eq]
                  refine ⟨?_, by simp, ?_⟩
                  · unfold wireTrueCount; simp only [List.map_cons, List.count_cons, hb_eq]
                    unfold wireTrueCount at hcnt_tl; rw [hcnt_tl]; split_ifs <;> omega
                  · cases OracleCircuit.lookup vals yOff <;> simp
              | succ tgt' =>
                  have hp_false : hp_val = false := by
                    have h0 := hmatch 0 (by simp); simp at h0; exact h0
                  have hv0_eq : v0 = false := by simp [v0, hp_false]
                  have hrest_m : ∀ j (hj : j < rest.length),
                      OracleCircuit.lookup vals1 (rest[j]'hj) = decide (j = tgt') := fun j hj => by
                    have hlt : rest[j] < base := hps_b _ (List.getElem_mem hj)
                    rw [hagree1 _ hlt]
                    have hm := hmatch (j + 1) (by simp; omega)
                    simp only [List.getElem_cons_succ] at hm
                    simpa [Nat.succ_eq_add_one] using hm
                  have hy_lt : yOff + 1 + tgt' < base := by
                    rw [List.length_cons] at hy ht; omega
                  have ihv := ih'.2.2.2 vals1 hv1 tgt' (by rw [List.length_cons] at ht; omega) hrest_m
                  have hy_eq : OracleCircuit.lookup vals1 (yOff + 1 + tgt') =
                      OracleCircuit.lookup vals (yOff + (tgt' + 1)) := by
                    rw [hagree1 _ hy_lt, Nat.add_assoc, Nat.add_comm 1 tgt']
                  dsimp only [evalStdGates, energyOnAux, StdGateOp.isInnerGate]
                  rw [hstep]
                  change wireTrueCount (evalStdGates tl.2 vals1) (base :: tl.1) ≤ 1 ∧
                      ((base :: tl.1).any fun w => OracleCircuit.lookup (evalStdGates tl.2 vals1) w) = _ ∧
                      (if (true && v0) = true then 1 else 0) + energyOnAux tl.2 vals1 ≤ _
                  rw [List.any_cons, hb_eq, hv0_eq, Bool.false_or, ihv.2.1, hy_eq]
                  simp only [List.getElem_cons_succ]
                  refine ⟨?_, trivial, ?_⟩
                  · unfold wireTrueCount; simp only [List.map_cons, List.count_cons, hb_eq, hv0_eq]
                    have h1 := ihv.1; unfold wireTrueCount at h1; simpa using h1
                  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ihv.2.2
          · have ih' := ih gs' (yOff + 1) base hlen' hps_b (by rw [List.length_cons] at hy; omega)
            dsimp only [buildEaddrC0]
            let tl := buildEaddrC0 rest gs' (yOff + 1) base
            refine ⟨by rw [List.length_cons, List.length_cons, ih'.1], ?_, ih'.2.2.1,
              fun vals hv tgt ht hmatch => ?_⟩
            · intro w hw
              rcases List.mem_cons.mp hw with hwp | hw'
              · rw [hwp]; exact lt_of_lt_of_le (hps p List.mem_cons_self) (Nat.le_add_right _ _)
              · exact ih'.2.1 w hw'
            · cases tgt with
              | zero =>
                  have hp_true : OracleCircuit.lookup vals p = true := hmatch 0 (by simp)
                  have hrest_false : ∀ u ∈ rest, OracleCircuit.lookup vals u = false := fun u hu => by
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
                    have hm := hmatch (j + 1) (by simp; omega)
                    simp at hm; exact hm
                  have htl0 := (buildEaddr_allFalse rest gs' (yOff + 1) base vals hv hps_b
                    hrest_false).1
                  have hp_out : OracleCircuit.lookup (evalStdGates tl.2 vals) p = true := by
                    rw [evalStdGates_prefix tl.2 vals (hv.symm ▸ hps p List.mem_cons_self)]
                    exact hp_true
                  have hcnt_tl : wireTrueCount (evalStdGates tl.2 vals) tl.1 = 0 := by
                    unfold wireTrueCount; rw [List.count_eq_zero, List.mem_map]
                    rintro ⟨w, hw, hv'⟩; rw [htl0.1 w hw] at hv'; cases hv'
                  have hany_tl : (tl.1.any fun w =>
                      OracleCircuit.lookup (evalStdGates tl.2 vals) w) = false := by
                    apply Bool.eq_false_iff.mpr; intro h; rw [List.any_eq_true] at h
                    rcases h with ⟨w, hw, hv'⟩; rw [htl0.1 w hw] at hv'; cases hv'
                  rw [List.any_cons, hp_out, hany_tl, htl0.2]
                  refine ⟨?_, by simp, by simp⟩
                  unfold wireTrueCount; rw [List.map_cons, hp_out, List.count_cons]
                  unfold wireTrueCount at hcnt_tl; rw [hcnt_tl]; simp
              | succ tgt' =>
                  have hp_false : OracleCircuit.lookup vals p = false := by
                    have h0 := hmatch 0 (by simp); simp at h0; exact h0
                  have hp_out : OracleCircuit.lookup (evalStdGates tl.2 vals) p = false := by
                    rw [evalStdGates_prefix tl.2 vals (hv.symm ▸ hps p List.mem_cons_self)]
                    exact hp_false
                  have hrest_m : ∀ j (hj : j < rest.length),
                      OracleCircuit.lookup vals (rest[j]'hj) = decide (j = tgt') := fun j hj => by
                    have hm := hmatch (j + 1) (by simp; omega)
                    simp only [List.getElem_cons_succ] at hm
                    simpa [Nat.succ_eq_add_one] using hm
                  have ihv := ih'.2.2.2 vals hv tgt' (by rw [List.length_cons] at ht; omega) hrest_m
                  have hy_eq : OracleCircuit.lookup vals (yOff + 1 + tgt') =
                      OracleCircuit.lookup vals (yOff + (tgt' + 1)) := by
                    rw [Nat.add_assoc, Nat.add_comm 1 tgt']
                  rw [List.any_cons, hp_out, Bool.false_or, ihv.2.1, hy_eq]
                  simp only [List.getElem_cons_succ]
                  refine ⟨?_, trivial, ihv.2.2⟩
                  unfold wireTrueCount
                  rw [List.map_cons, hp_out, List.count_cons_of_ne (by decide)]
                  exact ihv.1

private theorem buildEaddrC1_spec :
    ∀ (ps : List Nat) (gs : List Bool) (yOff base : Nat)
      (hlen : ps.length = gs.length),
      (∀ p ∈ ps, p < base) →
      yOff + ps.length ≤ base →
      let res := buildEaddrC1 ps gs yOff base
      res.1.length ≤ ps.length ∧
      (∀ w ∈ res.1, w < base + res.2.length) ∧
      (∀ (i : Nat) (_hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
      ∀ (vals : List Bool) (_hv : vals.length = base) (tgt : Nat) (ht : tgt < ps.length),
        (∀ j (hj : j < ps.length), OracleCircuit.lookup vals (ps[j]'hj) = decide (j = tgt)) →
        let vals' := evalStdGates res.2 vals
        wireTrueCount vals' res.1 ≤ 1 ∧
        (res.1.any fun w => OracleCircuit.lookup vals' w) =
          (if gs[tgt]'(by rw [← hlen]; exact ht) then OracleCircuit.lookup vals (yOff + tgt)
            else false) ∧
        energyOnAux res.2 vals ≤ if gs[tgt]'(by rw [← hlen]; exact ht) then 1 else 0 := by
  intro ps
  induction ps with
  | nil =>
      intro gs yOff base hlen _ _
      cases gs with
      | nil =>
          simp only [buildEaddrC1, List.length_nil, Nat.add_zero]
          refine ⟨le_rfl, (fun _ h => by cases h), (fun _ hi => by cases hi),
            fun vals _ tgt ht _ => ?_⟩
          omega
      | cons _ _ => simp at hlen
  | cons p rest ih =>
      intro gs yOff base hlen hps hy
      cases gs with
      | nil => simp at hlen
      | cons g0 gs' =>
          have hlen' : rest.length = gs'.length := by simp at hlen; exact hlen
          have hps_b : ∀ u ∈ rest, u < base := fun u hu => hps u (List.mem_cons_of_mem _ hu)
          have hps_s : ∀ u ∈ rest, u < base + 1 := fun u hu =>
            lt_of_lt_of_le (hps_b u hu) (Nat.le_succ _)
          cases g0
          · have ih' := ih gs' (yOff + 1) base hlen' hps_b (by rw [List.length_cons] at hy; omega)
            dsimp only [buildEaddrC1]
            let tl := buildEaddrC1 rest gs' (yOff + 1) base
            refine ⟨ih'.1.trans (Nat.le_succ _), ih'.2.1, ih'.2.2.1,
              fun vals hv tgt ht hmatch => ?_⟩
            cases tgt with
            | zero =>
                have hrest_false : ∀ u ∈ rest, OracleCircuit.lookup vals u = false := fun u hu => by
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
                  have hm := hmatch (j + 1) (by simp; omega)
                  simp at hm; exact hm
                have htl0 := (buildEaddr_allFalse rest gs' (yOff + 1) base vals hv hps_b
                  hrest_false).2
                have hcnt_tl : wireTrueCount (evalStdGates tl.2 vals) tl.1 = 0 := by
                  unfold wireTrueCount; rw [List.count_eq_zero, List.mem_map]
                  rintro ⟨w, hw, hv'⟩; rw [htl0.1 w hw] at hv'; cases hv'
                have hany_tl : (tl.1.any fun w =>
                    OracleCircuit.lookup (evalStdGates tl.2 vals) w) = false := by
                  apply Bool.eq_false_iff.mpr; intro h; rw [List.any_eq_true] at h
                  rcases h with ⟨w, hw, hv'⟩; rw [htl0.1 w hw] at hv'; cases hv'
                rw [hcnt_tl, hany_tl, htl0.2]; simp
            | succ tgt' =>
                have hrest_m : ∀ j (hj : j < rest.length),
                    OracleCircuit.lookup vals (rest[j]'hj) = decide (j = tgt') := fun j hj => by
                  have hm := hmatch (j + 1) (by simp; omega)
                  simp only [List.getElem_cons_succ] at hm
                  simpa [Nat.succ_eq_add_one] using hm
                have ihv := ih'.2.2.2 vals hv tgt' (by rw [List.length_cons] at ht; omega) hrest_m
                have hy_eq : OracleCircuit.lookup vals (yOff + 1 + tgt') =
                    OracleCircuit.lookup vals (yOff + (tgt' + 1)) := by
                  rw [Nat.add_assoc, Nat.add_comm 1 tgt']
                simpa [hy_eq] using ihv
          · have ih' := ih gs' (yOff + 1) (base + 1) hlen' hps_s
              (by rw [List.length_cons] at hy; omega)
            dsimp only [buildEaddrC1]
            let tl := buildEaddrC1 rest gs' (yOff + 1) (base + 1)
            refine ⟨by rw [List.length_cons]; exact Nat.succ_le_succ ih'.1, ?_, ?_,
              fun vals hv tgt ht hmatch => ?_⟩
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hw'
              · rw [List.length_cons]; omega
              · exact lt_of_lt_of_le (ih'.2.1 w hw') (by rw [List.length_cons]; omega)
            · intro i hi
              rcases i with _ | i
              · have hy0 : yOff < base := by rw [List.length_cons] at hy; omega
                simp [StdGateOp.inputsLt, hps p List.mem_cons_self, hy0]
              · simp only [List.getElem_cons_succ]
                have hwf := ih'.2.2.1 i (by rw [List.length_cons] at hi; omega)
                have hid : base + 1 + i = base + (i + 1) := by omega
                exact hid ▸ hwf
            · let hp_val := OracleCircuit.lookup vals p
              let v0 := hp_val && OracleCircuit.lookup vals yOff
              let vals1 := vals ++ [v0]
              have hv1 : vals1.length = base + 1 := by simp [vals1, hv]
              have hstep : StdGateOp.eval vals (StdGateOp.and p yOff) = v0 := rfl
              have hb_eq : OracleCircuit.lookup (evalStdGates tl.2 vals1) base = v0 := by
                rw [evalStdGates_prefix tl.2 vals1 (by rw [hv1]; omega)]
                exact lookup_append_singleton_eq hv
              have hagree1 : ∀ u < base, OracleCircuit.lookup vals1 u = OracleCircuit.lookup vals u :=
                fun u hu => lookup_append_left_lt (hv.symm ▸ hu)
              cases tgt with
              | zero =>
                  have hp_true : hp_val = true := hmatch 0 (by simp)
                  have hv0_eq : v0 = OracleCircuit.lookup vals yOff := by simp [v0, hp_true]
                  have hrest_false : ∀ u ∈ rest, OracleCircuit.lookup vals1 u = false := fun u hu => by
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
                    have hlt : rest[j] < base := hps_b _ hu
                    rw [hagree1 _ hlt]
                    have hm := hmatch (j + 1) (by simp; omega)
                    simp at hm; exact hm
                  have htl0 := (buildEaddr_allFalse rest gs' (yOff + 1) (base + 1) vals1 hv1 hps_s
                    hrest_false).2
                  have hcnt_tl : wireTrueCount (evalStdGates tl.2 vals1) tl.1 = 0 := by
                    unfold wireTrueCount; rw [List.count_eq_zero, List.mem_map]
                    rintro ⟨w, hw, hv'⟩; rw [htl0.1 w hw] at hv'; cases hv'
                  have hany_tl : (tl.1.any fun w =>
                      OracleCircuit.lookup (evalStdGates tl.2 vals1) w) = false := by
                    apply Bool.eq_false_iff.mpr; intro h; rw [List.any_eq_true] at h
                    rcases h with ⟨w, hw, hv'⟩; rw [htl0.1 w hw] at hv'; cases hv'
                  dsimp only [evalStdGates, energyOnAux, StdGateOp.isInnerGate]
                  rw [hstep]
                  change wireTrueCount (evalStdGates tl.2 vals1) (base :: tl.1) ≤ 1 ∧
                      ((base :: tl.1).any fun w => OracleCircuit.lookup (evalStdGates tl.2 vals1) w) = _ ∧
                      (if (true && v0) = true then 1 else 0) + energyOnAux tl.2 vals1 ≤ _
                  rw [List.any_cons, hb_eq, hany_tl, htl0.2, hv0_eq]
                  refine ⟨?_, by simp, ?_⟩
                  · unfold wireTrueCount; simp only [List.map_cons, List.count_cons, hb_eq]
                    unfold wireTrueCount at hcnt_tl; rw [hcnt_tl]; split_ifs <;> omega
                  · cases OracleCircuit.lookup vals yOff <;> simp
              | succ tgt' =>
                  have hp_false : hp_val = false := by
                    have h0 := hmatch 0 (by simp); simp at h0; exact h0
                  have hv0_eq : v0 = false := by simp [v0, hp_false]
                  have hrest_m : ∀ j (hj : j < rest.length),
                      OracleCircuit.lookup vals1 (rest[j]'hj) = decide (j = tgt') := fun j hj => by
                    have hlt : rest[j] < base := hps_b _ (List.getElem_mem hj)
                    rw [hagree1 _ hlt]
                    have hm := hmatch (j + 1) (by simp; omega)
                    simp only [List.getElem_cons_succ] at hm
                    simpa [Nat.succ_eq_add_one] using hm
                  have hy_lt : yOff + 1 + tgt' < base := by
                    rw [List.length_cons] at hy ht; omega
                  have ihv := ih'.2.2.2 vals1 hv1 tgt' (by rw [List.length_cons] at ht; omega) hrest_m
                  have hy_eq : OracleCircuit.lookup vals1 (yOff + 1 + tgt') =
                      OracleCircuit.lookup vals (yOff + (tgt' + 1)) := by
                    rw [hagree1 _ hy_lt, Nat.add_assoc, Nat.add_comm 1 tgt']
                  dsimp only [evalStdGates, energyOnAux, StdGateOp.isInnerGate]
                  rw [hstep]
                  change wireTrueCount (evalStdGates tl.2 vals1) (base :: tl.1) ≤ 1 ∧
                      ((base :: tl.1).any fun w => OracleCircuit.lookup (evalStdGates tl.2 vals1) w) = _ ∧
                      (if (true && v0) = true then 1 else 0) + energyOnAux tl.2 vals1 ≤ _
                  rw [List.any_cons, hb_eq, hv0_eq, Bool.false_or, ihv.2.1, hy_eq]
                  simp only [List.getElem_cons_succ]
                  refine ⟨?_, trivial, ?_⟩
                  · unfold wireTrueCount; simp only [List.map_cons, List.count_cons, hb_eq, hv0_eq]
                    have h1 := ihv.1; unfold wireTrueCount at h1; simpa using h1
                  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                    exact ihv.2.2

/-- Guarded `balancedOr` handling the empty `g = 0` support list via `.const false`. -/
def balancedOrGuarded (ws : List Nat) (base : Nat) : Nat × List StdGateOp :=
  if ws = [] then (base, [.const false]) else balancedOrAux ws base

private theorem balancedOrGuarded_spec (ws : List Nat) (base : Nat) (hmem : ∀ w ∈ ws, w < base) :
    let res := balancedOrGuarded ws base
    res.1 < base + res.2.length ∧
    (∀ (i : Nat) (_hi : i < res.2.length), res.2[i].inputsLt (base + i) = true) ∧
    ∀ (vals : List Bool) (_hv : vals.length = base),
      let vals' := evalStdGates res.2 vals
      OracleCircuit.lookup vals' res.1 = (ws.any fun w => OracleCircuit.lookup vals w) ∧
      (wireTrueCount vals ws ≤ 1 →
        energyOnAux res.2 vals ≤
          if ws.any fun w => OracleCircuit.lookup vals w then clog2 ws.length else 0) := by
  by_cases hnil : ws = []
  · subst hnil
    simp only [balancedOrGuarded, ↓reduceIte, List.length_singleton]
    refine ⟨Nat.lt_succ_self base, ?_, fun vals hv => ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [StdGateOp.inputsLt]
    · simp only [evalStdGates, StdGateOp.eval, lookup_append_singleton_eq hv, List.any_nil,
        energyOnAux, StdGateOp.isInnerGate, Bool.false_and]
      exact ⟨trivial, fun _ => Nat.zero_le _⟩
  · have hsp := balancedOrAux_spec ws hnil base hmem
    simp only [balancedOrGuarded, hnil, ↓reduceIte]
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.2⟩

/-- Explicit `EADDR_{k,g}` circuit proving `Proposition 2` (`EC ≤ 5 * k + 2`). -/
def eaddrCircuit (k : Nat) (g : Assignment k → Bool) : StdCircuit (k + 2 ^ k) :=
  if hk : k = 0 then
    if g (fun i => Fin.elim0 (hk ▸ i)) then ⟨[], 0⟩ else ⟨[.not 0], 1⟩
  else
    let n := k + 2 ^ k
    let gsNot := (List.finRange k).map fun i : Fin k => StdGateOp.not i.val
    let sel := pathSelectAux k 0 n none (n + k)
    let gs := (List.range (2 ^ k)).map fun idx => g (natToBits k idx)
    let b1 := n + k + sel.2.length
    let c0L := buildEaddrC0 sel.1 gs k b1
    let b2 := b1 + c0L.2.length
    let c0Or := balancedOrGuarded c0L.1 b2
    let b3 := b2 + c0Or.2.length
    let c1L := buildEaddrC1 sel.1 gs k b3
    let b4 := b3 + c1L.2.length
    let c1Or := balancedOrGuarded c1L.1 b4
    let b5 := b4 + c1Or.2.length
    let gOut := StdGateOp.not c0Or.1
    let hOut := StdGateOp.or b5 c1Or.1
    ⟨gsNot ++ sel.2 ++ c0L.2 ++ c0Or.2 ++ c1L.2 ++ c1Or.2 ++ [gOut, hOut], b5 + 1⟩

/-- **`[SSWX19-E5]` `Proposition 2` (`sswx19_prop2_eaddr_tightness`):**
For every `k : Nat` and every Boolean function `g : Assignment k → Bool`,
`k ≤ 2 * EC(EADDR_{k,g})`, `EC(EADDR_{k,g}) ≤ 5 * k + 2`, and `2 * EC(EADDR_{k,g}) ≤ 10 * k + 4`
(with explicit `.const false` guard when `g ≡ 0`). -/
theorem sswx19_prop2_eaddr_tightness (k : Nat) (g : Assignment k → Bool) :
    k ≤ 2 * energyComplexity (eaddrFn k g) ∧
    energyComplexity (eaddrFn k g) ≤ 5 * k + 2 ∧
    2 * energyComplexity (eaddrFn k g) ≤ 10 * k + 4 := by
  have hub : energyComplexity (eaddrFn k g) ≤ 5 * k + 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hc0 : (eaddrFn 0 g : Assignment (0 + 2 ^ 0) → Bool) =
          if g Fin.elim0 then (fun x => x 0) else (fun x => !(x 0)) := by
        funext x; dsimp only [eaddrFn, bitsToNat]
        have heq : (fun i : Fin 0 => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
            Fin.elim0 := funext fun i => i.elim0
        rw [heq]; cases g Fin.elim0 <;> rfl
      cases hg0 : g Fin.elim0
      · have hwf0 : (⟨[.not 0], 1⟩ : StdCircuit (0 + 2 ^ 0)).WellFormed :=
          StdCircuit.wellFormed_of_forall (by decide) fun i hi => by
            simp only [List.length_singleton] at hi
            have hi0 : i = 0 := by omega
            simp [hi0, StdGateOp.inputsLt]
        have hcomp0 : (⟨[.not 0], 1⟩ : StdCircuit (0 + 2 ^ 0)).Computes (eaddrFn 0 g) := fun x => by
          rw [hc0, hg0]; simp [StdCircuit.eval, StdCircuit.evalWire, evalStdGates, StdGateOp.eval]; rfl
        have he0 : (⟨[.not 0], 1⟩ : StdCircuit (0 + 2 ^ 0)).energy ≤ 2 :=
          StdCircuit.energy_le_of_forall fun x => by
            simp [StdCircuit.energyOn, energyOnAux, StdGateOp.isInnerGate]; split_ifs <;> omega
        exact (energyComplexity_le hwf0 hcomp0).trans (by simpa using he0)
      · have hwf0 : (⟨[], 0⟩ : StdCircuit (0 + 2 ^ 0)).WellFormed :=
          StdCircuit.wellFormed_of_forall (by decide) fun _ hi => by cases hi
        have hcomp0 : (⟨[], 0⟩ : StdCircuit (0 + 2 ^ 0)).Computes (eaddrFn 0 g) := fun x => by
          rw [hc0, hg0]; simp [StdCircuit.eval, StdCircuit.evalWire, evalStdGates]; rfl
        have he0 : (⟨[], 0⟩ : StdCircuit (0 + 2 ^ 0)).energy ≤ 2 :=
          StdCircuit.energy_le_of_forall fun x => by simp [StdCircuit.energyOn, energyOnAux]
        exact (energyComplexity_le hwf0 hcomp0).trans (by simpa using he0)
    · let n := k + 2 ^ k
      let gsNot := (List.finRange k).map fun i : Fin k => StdGateOp.not i.val
      let sel := pathSelectAux k 0 n none (n + k)
      let gs := (List.range (2 ^ k)).map fun idx => g (natToBits k idx)
      let b1 := n + k + sel.2.length
      let c0L := buildEaddrC0 sel.1 gs k b1
      let b2 := b1 + c0L.2.length
      let c0Or := balancedOrGuarded c0L.1 b2
      let b3 := b2 + c0Or.2.length
      let c1L := buildEaddrC1 sel.1 gs k b3
      let b4 := b3 + c1L.2.length
      let c1Or := balancedOrGuarded c1L.1 b4
      let b5 := b4 + c1Or.2.length
      let gOut := StdGateOp.not c0Or.1
      let hOut := StdGateOp.or b5 c1Or.1
      let rawC : StdCircuit n :=
        ⟨gsNot ++ sel.2 ++ c0L.2 ++ c0Or.2 ++ c1L.2 ++ c1Or.2 ++ [gOut, hOut], b5 + 1⟩
      have hgsNot_len : gsNot.length = k := by simp [gsNot]
      have hnot := gsNot_addr_spec k
      have hsel := pathSelectAux_spec k 0 n none (n + k) (Or.inr hk_pos)
        (by dsimp only [n]; rw [Nat.zero_add]; exact Nat.le_add_right k (2 ^ k)) le_rfl (fun _ h => by cases h)
      have hgs_len : sel.1.length = gs.length := by
        rw [hsel.1]; simp [gs]
      have hc0L := buildEaddrC0_spec sel.1 gs k b1 hgs_len hsel.2.1
        (by rw [hsel.1]; dsimp only [b1, sel, n]; omega)
      have hc0Or := balancedOrGuarded_spec c0L.1 b2 hc0L.2.1
      have hc1L := buildEaddrC1_spec sel.1 gs k b3 hgs_len
        (fun p hp => by
          have hp1 : p < b1 := hsel.2.1 p hp
          dsimp only [b3, b2]; omega)
        (by rw [hsel.1]; dsimp only [b3, b2, b1, sel, c0L, c0Or, n]; omega)
      have hc1Or := balancedOrGuarded_spec c1L.1 b4 hc1L.2.1
      have hwf : rawC.WellFormed := by
        refine StdCircuit.wellFormed_of_forall ?_ ?_
        · dsimp only [rawC]; simp only [List.length_append, List.length_cons, List.length_nil,
            hgsNot_len]
          have := hc1Or.1; dsimp only [c1Or, b5, b4, b3, b2, b1] at this ⊢; omega
        · intro i hi
          dsimp only [rawC] at hi ⊢
          simp only [List.length_append, List.length_cons, List.length_nil, hgsNot_len] at hi
          by_cases h1 : i < k
          · rw [List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
              List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
              List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
              List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
              List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
              List.getElem_append_left (by rw [hgsNot_len]; exact h1)]
            exact hnot.2.1 i (by rw [hnot.1]; exact h1)
          · by_cases h2 : i < k + sel.2.length
            · rw [List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                List.getElem_append_right (by rw [hgsNot_len]; omega)]
              have hw1 := hsel.2.2.1 (i - k) (by dsimp only [sel] at h2 ⊢; omega)
              have hid : n + k + (i - k) = n + i := by omega
              rw [hid] at hw1; simpa only [hgsNot_len] using hw1
            · by_cases h3 : i < k + sel.2.length + c0L.2.length
              · rw [List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                  List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                  List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                  List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                  List.getElem_append_right (by simp only [List.length_append, hgsNot_len]; omega)]
                have hw2 := hc0L.2.2.1 (i - (k + sel.2.length))
                  (by dsimp only [c0L] at h3 ⊢; omega)
                have hid : b1 + (i - (k + sel.2.length)) = n + i := by dsimp only [b1]; omega
                rw [hid] at hw2; simpa only [List.length_append, hgsNot_len] using hw2
              · by_cases h4 : i < k + sel.2.length + c0L.2.length + c0Or.2.length
                · rw [List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                    List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                    List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                    List.getElem_append_right (by simp only [List.length_append, hgsNot_len]; omega)]
                  have hw3 := hc0Or.2.1 (i - (k + sel.2.length + c0L.2.length))
                    (by dsimp only [c0Or] at h4 ⊢; omega)
                  have hid : b2 + (i - (k + sel.2.length + c0L.2.length)) = n + i := by
                    dsimp only [b2, b1]; omega
                  rw [hid] at hw3; simpa only [List.length_append, hgsNot_len] using hw3
                · by_cases h5 : i < k + sel.2.length + c0L.2.length + c0Or.2.length + c1L.2.length
                  · rw [List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                      List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                      List.getElem_append_right (by simp only [List.length_append, hgsNot_len]; omega)]
                    have hw4 := hc1L.2.2.1
                      (i - (k + sel.2.length + c0L.2.length + c0Or.2.length))
                      (by dsimp only [c1L] at h5 ⊢; omega)
                    have hid : b3 + (i - (k + sel.2.length + c0L.2.length + c0Or.2.length)) =
                        n + i := by dsimp only [b3, b2, b1]; omega
                    rw [hid] at hw4; simpa only [List.length_append, hgsNot_len] using hw4
                  · by_cases h6 : i < k + sel.2.length + c0L.2.length + c0Or.2.length +
                        c1L.2.length + c1Or.2.length
                    · rw [List.getElem_append_left (by simp only [List.length_append, hgsNot_len]; omega),
                        List.getElem_append_right (by simp only [List.length_append, hgsNot_len]; omega)]
                      have hw5 := hc1Or.2.1
                        (i - (k + sel.2.length + c0L.2.length + c0Or.2.length + c1L.2.length))
                        (by dsimp only [c1Or] at h6 ⊢; omega)
                      have hid : b4 + (i - (k + sel.2.length + c0L.2.length + c0Or.2.length +
                          c1L.2.length)) = n + i := by dsimp only [b4, b3, b2, b1]; omega
                      rw [hid] at hw5; simpa only [List.length_append, hgsNot_len] using hw5
                    · rw [List.getElem_append_right (by
                          simp only [List.length_append, hgsNot_len]; omega)]
                      let tailIdx := i - (k + sel.2.length + c0L.2.length + c0Or.2.length +
                        c1L.2.length + c1Or.2.length)
                      have hti : tailIdx < 2 := by dsimp only [tailIdx]; omega
                      have hidx_eq : i - (gsNot ++ sel.2 ++ c0L.2 ++ c0Or.2 ++
                          c1L.2 ++ c1Or.2).length = tailIdx := by
                        simp only [List.length_append, hgsNot_len]; rfl
                      simp_rw [hidx_eq]
                      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hti) with ht0 | ht1
                      · have ht_zero : tailIdx = 0 := by omega
                        have hi_val :
                            i = (gsNot ++ sel.2 ++ c0L.2 ++ c0Or.2 ++ c1L.2 ++ c1Or.2).length := by
                          dsimp only [tailIdx] at ht_zero
                          simp only [List.length_append, hgsNot_len] at ht_zero ⊢
                          omega
                        have hc0_lt : c0Or.1 < b3 := hc0Or.1
                        have hb3_le : b3 ≤ n + i := by
                          rw [hi_val]; dsimp only [b3, b2, b1]
                          simp only [List.length_append, hgsNot_len]; omega
                        simp only [ht_zero, List.getElem_cons_zero, gOut, StdGateOp.inputsLt,
                          decide_eq_true_eq]
                        omega
                      · have hi_val :
                            i = (gsNot ++ sel.2 ++ c0L.2 ++ c0Or.2 ++ c1L.2 ++ c1Or.2).length + 1 := by
                          dsimp only [tailIdx] at ht1
                          simp only [List.length_append, hgsNot_len] at ht1 ⊢
                          omega
                        have hc1_lt : c1Or.1 < b5 := hc1Or.1
                        have hb5_lt : b5 < n + i := by
                          rw [hi_val]; dsimp only [b5, b4, b3, b2, b1]
                          simp only [List.length_append, hgsNot_len]; omega
                        simp only [ht1, List.getElem_cons_succ, List.getElem_cons_zero,
                          hOut, StdGateOp.inputsLt, decide_eq_true_eq]
                        omega
      have hrun_prop : ∀ x : Assignment n,
          rawC.eval x = eaddrFn k g x ∧ rawC.energyOn x ≤ 5 * k + 2 := fun x => by
        have hnv := hnot.2.2 x
        let vals0 := evalStdGates gsNot (List.ofFn x)
        let vals1 := evalStdGates sel.2 vals0
        let vals2 := evalStdGates c0L.2 vals1
        let vals3 := evalStdGates c0Or.2 vals2
        let vals4 := evalStdGates c1L.2 vals3
        let vals5 := evalStdGates c1Or.2 vals4
        have hv1 : vals1.length = b1 := by
          dsimp only [vals1, vals0, b1]; rw [evalStdGates_length]; exact congrArg (· + sel.2.length) hnv.1
        have hv2 : vals2.length = b2 := by dsimp only [vals2, b2]; rw [evalStdGates_length, hv1]
        have hv3 : vals3.length = b3 := by dsimp only [vals3, b3]; rw [evalStdGates_length, hv2]
        have hv4 : vals4.length = b4 := by dsimp only [vals4, b4]; rw [evalStdGates_length, hv3]
        have hv5 : vals5.length = b5 := by dsimp only [vals5, b5]; rw [evalStdGates_length, hv4]
        let addr : Fin k → Bool :=
          fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
        have hlits0 : ∀ j : Fin k, OracleCircuit.lookup vals0 (0 + j.val) = addr j ∧
            OracleCircuit.lookup vals0 (n + j.val) = !(addr j) := fun j => by
          dsimp only [vals0, gsNot]; simpa [Nat.zero_add] using hnv.2.1 j
        have hsel_v := hsel.2.2.2 vals0 hnv.1 addr hlits0
        let tgt := bitsToNat k addr
        have htgt_lt : tgt < 2 ^ k := bitsToNat_lt k addr
        have htgt_sel : tgt < sel.1.length := by dsimp only [sel]; exact hsel.1.symm ▸ htgt_lt
        have hmatch1 : ∀ j (hj : j < sel.1.length),
            OracleCircuit.lookup vals1 (sel.1[j]'hj) = decide (j = tgt) := fun j hj => by
          dsimp only [vals1, sel] at hj ⊢; simpa [optCurValAddr] using hsel_v.1 j hj
        have hagree31 : ∀ u < b1, OracleCircuit.lookup vals3 u = OracleCircuit.lookup vals1 u :=
          fun u hu => by
            dsimp only [vals3, vals2]
            rw [evalStdGates_prefix c0Or.2 vals2 (by rw [hv2]; dsimp only [b2]; omega),
              evalStdGates_prefix c0L.2 vals1 (hv1.symm ▸ hu)]
        have hmatch3 : ∀ j (hj : j < sel.1.length),
            OracleCircuit.lookup vals3 (sel.1[j]'hj) = decide (j = tgt) := fun j hj =>
          (hagree31 _ (hsel.2.1 _ (List.getElem_mem hj))).trans (hmatch1 j hj)
        have hc0L_v := hc0L.2.2.2 vals1 hv1 tgt htgt_sel hmatch1
        have hc0Or_v := hc0Or.2.2 vals2 hv2
        have hc1L_v := hc1L.2.2.2 vals3 hv3 tgt htgt_sel hmatch3
        have hc1Or_v := hc1Or.2.2 vals4 hv4
        have hy_eq1 : OracleCircuit.lookup vals1 (k + tgt) =
            x ⟨k + tgt, Nat.add_lt_add_left htgt_lt k⟩ := by
          dsimp only [vals1]
          rw [evalStdGates_prefix sel.2 vals0 (by dsimp only [vals0, gsNot]; rw [hnv.1]; omega)]
          dsimp only [vals0]
          rw [evalStdGates_prefix gsNot (List.ofFn x) (by
            rw [List.length_ofFn]; exact Nat.add_lt_add_left htgt_lt k)]
          exact lookup_ofFn x (Nat.add_lt_add_left htgt_lt k)
        have hy_eq3 : OracleCircuit.lookup vals3 (k + tgt) =
            x ⟨k + tgt, Nat.add_lt_add_left htgt_lt k⟩ := by
          rw [hagree31 (k + tgt) (by dsimp only [b1, n]; omega), hy_eq1]
        have hgs_t : gs[tgt]'(by simp [gs, htgt_lt]) = g addr := by
          simp only [gs, List.getElem_map, List.getElem_range]
          have hnt : natToBits k tgt = addr := funext fun j => by
            clear hmatch1 hmatch3 hc0L_v hc0Or_v hc1L_v hc1Or_v hy_eq1 hy_eq3 hsel_v
              hagree31 hnv
            exact by
              -- Prove `natToBits k (bitsToNat k a) = a` directly
              have hinv : ∀ (m : Nat) (a : Fin m → Bool) (j : Fin m),
                  natToBits m (bitsToNat m a) j = a j := by
                intro m
                induction m with
                | zero => intro _ j; exact j.elim0
                | succ m ihm =>
                    intro a j
                    refine Fin.cases (motive := fun l =>
                        natToBits (m + 1) (bitsToNat (m + 1) a) l = a l) ?_ ?_ j
                    · dsimp only [natToBits, bitsToNat, Fin.cases_zero]
                      have hlt := bitsToNat_lt m fun l => a l.succ
                      cases a 0 <;> simp [hlt]
                    · intro l
                      dsimp only [natToBits, bitsToNat, Fin.cases_succ]
                      have hpos : 0 < 2 ^ m := Nat.one_le_pow m 2 (by decide)
                      have hmod : ((if a 0 then 2 ^ m else 0) + bitsToNat m fun l => a l.succ) %
                          2 ^ m = bitsToNat m fun l => a l.succ := by
                        have hlt := bitsToNat_lt m fun l => a l.succ
                        cases a 0 <;> simp [Nat.mod_eq_of_lt hlt]
                      rw [hmod]
                      exact ihm (fun l => a l.succ) l
              exact hinv k addr j
          rw [hnt]
        have hc0_eq : OracleCircuit.lookup vals3 c0Or.1 =
            if g addr then true else x ⟨k + tgt, Nat.add_lt_add_left htgt_lt k⟩ := by
          dsimp only [vals3, c0Or]; rw [hc0Or_v.1]; dsimp only [c0L]; rw [hc0L_v.2.1, hy_eq1]; simp [hgs_t]
        have hc1_eq : OracleCircuit.lookup vals5 c1Or.1 =
            if g addr then x ⟨k + tgt, Nat.add_lt_add_left htgt_lt k⟩ else false := by
          dsimp only [vals5, c1Or]; rw [hc1Or_v.1]; dsimp only [c1L]; rw [hc1L_v.2.1, hy_eq3]; simp [hgs_t]
        have hc0_5 : OracleCircuit.lookup vals5 c0Or.1 = OracleCircuit.lookup vals3 c0Or.1 := by
          have hc0_lt : c0Or.1 < b3 := by dsimp only [c0Or, b3, b2]; exact hc0Or.1
          dsimp only [vals5, vals4]
          rw [evalStdGates_prefix c1Or.2 vals4 (by
              rw [hv4]; exact lt_of_lt_of_le hc0_lt (by dsimp only [b4, b3, b2, b1]; omega)),
            evalStdGates_prefix c1L.2 vals3 (by rw [hv3]; exact hc0_lt)]
        let gVal := !(OracleCircuit.lookup vals3 c0Or.1)
        let hVal := gVal || OracleCircuit.lookup vals5 c1Or.1
        have hstep_g : StdGateOp.eval vals5 gOut = gVal := by
          dsimp only [StdGateOp.eval, gOut]; rw [hc0_5]
        have hstep_h : StdGateOp.eval (vals5 ++ [gVal]) hOut = hVal := by
          have hc1_lt : c1Or.1 < b5 := by dsimp only [c1Or, b5]; exact hc1Or.1
          dsimp only [StdGateOp.eval, hOut]
          rw [lookup_append_singleton_eq hv5,
            lookup_append_left_lt (by rw [hv5]; exact hc1_lt)]
        have heval_tail : evalStdGates [gOut, hOut] vals5 = vals5 ++ [gVal] ++ [hVal] := by
          dsimp only [evalStdGates]; rw [hstep_g, hstep_h]
        refine ⟨?_, ?_⟩
        · dsimp only [StdCircuit.eval, StdCircuit.evalWire, rawC]
          simp only [evalStdGates_append]
          change OracleCircuit.lookup (evalStdGates [gOut, hOut] vals5) (b5 + 1) = eaddrFn k g x
          rw [heval_tail, lookup_append_singleton_eq (by simp [hv5])]
          dsimp only [hVal, gVal, eaddrFn]
          rw [hc0_eq, hc1_eq]
          change _ = if g addr = true then x ⟨k + tgt, _⟩ else !(x ⟨k + tgt, _⟩)
          cases g addr <;> simp
        · have he0 : energyOnAux gsNot (List.ofFn x) ≤ k := hnv.2.2
          have he_sel : energyOnAux sel.2 vals0 ≤ k - 1 := by
            dsimp only [sel, vals0, gsNot]; simpa [optCurValAddr] using hsel_v.2
          have hc0_en : energyOnAux c0L.2 vals1 ≤ if gs[tgt]'(by rw [← hgs_len]; exact htgt_sel) then 0 else 1 :=
            hc0L_v.2.2
          have hc1_en : energyOnAux c1L.2 vals3 ≤ if gs[tgt]'(by rw [← hgs_len]; exact htgt_sel) then 1 else 0 :=
            hc1L_v.2.2
          have hwt0 : wireTrueCount vals2 c0L.1 ≤ 1 := hc0L_v.1
          have hwt1 : wireTrueCount vals4 c1L.1 ≤ 1 := hc1L_v.1
          have hc0Or_en : energyOnAux c0Or.2 vals2 ≤
              if (c0L.1.any fun w => OracleCircuit.lookup vals2 w) = true then
                clog2 c0L.1.length
              else 0 := hc0Or_v.2 hwt0
          have hc1Or_en : energyOnAux c1Or.2 vals4 ≤
              if (c1L.1.any fun w => OracleCircuit.lookup vals4 w) = true then
                clog2 c1L.1.length
              else 0 := hc1Or_v.2 hwt1
          have hclog0 : clog2 c0L.1.length ≤ k := by
            rw [hc0L.1, hsel.1, clog2_two_pow]
          have hclog1 : clog2 c1L.1.length ≤ k := by
            have hle : c1L.1.length ≤ 2 ^ k := hsel.1 ▸ hc1L.1
            exact (clog2_mono hle).trans (by rw [clog2_two_pow])
          have hcor0' : energyOnAux c0Or.2 vals2 ≤ k := by
            split_ifs at hc0Or_en <;> omega
          have hcor1' : energyOnAux c1Or.2 vals4 ≤ k := by
            split_ifs at hc1Or_en <;> omega
          dsimp only [StdCircuit.energyOn, rawC]
          simp only [energyOnAux_append, evalStdGates_append]
          change energyOnAux gsNot (List.ofFn x) + energyOnAux sel.2 vals0 +
            energyOnAux c0L.2 vals1 + energyOnAux c0Or.2 vals2 +
            energyOnAux c1L.2 vals3 + energyOnAux c1Or.2 vals4 +
            energyOnAux [gOut, hOut] vals5 ≤ 5 * k + 2
          have htail_en : energyOnAux [gOut, hOut] vals5 ≤ 2 := by
            rw [show [gOut, hOut] = [gOut] ++ [hOut] from rfl, energyOnAux_append]
            exact Nat.add_le_add (energyOnAux_singleton_le _ _) (energyOnAux_singleton_le _ _)
          have hc01_en : energyOnAux c0L.2 vals1 + energyOnAux c1L.2 vals3 ≤ 1 := by
            split_ifs at hc0_en hc1_en <;> omega
          omega
      have hcomp : rawC.Computes (eaddrFn k g) := fun x => (hrun_prop x).1
      have he_c : rawC.energy ≤ 5 * k + 2 :=
        StdCircuit.energy_le_of_forall fun x => (hrun_prop x).2
      exact (energyComplexity_le hwf hcomp).trans he_c
  have hlb : k ≤ 2 * energyComplexity (eaddrFn k g) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact Nat.zero_le _
    · have hnd := eaddrFn_nonDegenerate hk_pos g
      have hlog := sswx19_thm6_log_n_le_two_ec hnd
      have hk_lt_log : k < Nat.clog 2 (k + 2 ^ k) := by
        by_contra hle
        have hle' : Nat.clog 2 (k + 2 ^ k) ≤ k := Nat.le_of_not_lt hle
        have hpow := (Nat.clog_le_iff_le_pow (by decide)).mp hle'
        omega
      omega
  exact ⟨hlb, hub, by omega⟩

/-! ## Section 3: Concrete `decide` Witnesses, `BinaryMachine.Program` Link, & Four Barriers -/

/-- Concrete `decide` witness verifying that `n = 1` constant `Theorem 3` yields `-1 < 0` on
`n - 2 + 2 * D(f)` and zero energy for constant circuits. -/
theorem thm3_const_n1_witness :
    (1 : Int) - 2 + 2 * 0 = -1 ∧ (-1 : Int) < 0 ∧
    (⟨[.const true], 1⟩ : StdCircuit 1).energy = 0 := by
  decide

/-- `[SSWX19-E6]` double-negation witness `NOT(NOT x₀)`: violates `Remark 1`, has `negCount = 2`
while `EC = 1`, and collapses to `EC = 0` under `normalizeRemark1`. -/
def cDoubleNot : StdCircuit 1 := ⟨[.not 0, .not 1], 2⟩

/-- Concrete `decide` witness for `cDoubleNot` before and after `normalizeRemark1`. -/
theorem cDoubleNot_witness :
    cDoubleNot.WellFormed ∧
    cDoubleNot.negCount = 2 ∧
    cDoubleNot.energy = 1 ∧
    cDoubleNot.energy < cDoubleNot.negCount ∧
    (normalizeRemark1 cDoubleNot).negCount = 0 ∧
    (normalizeRemark1 cDoubleNot).energy = 0 := by
  have hwf_dn : ∀ j : Fin cDoubleNot.gates.length,
      cDoubleNot.gates[j.val].inputsLt (1 + j.val) = true := by decide
  exact ⟨StdCircuit.wellFormed_of_forall (by decide) (fun i hi => hwf_dn ⟨i, hi⟩),
    by decide, by decide, by decide, by decide, by decide⟩

/-- `[SSWX19-E3]` static pre-partition counterexample circuit `c_e3` on `n = 6` bits
`(x₀, x₁, y₀, y₁, y₂, y₃)`. -/
def ce3Circuit : StdCircuit 6 :=
  ⟨[.not 0, .or 1 6, .not 7, .or 2 3, .or 4 5, .or 9 10,
    .and 8 11, .not 12, .and 6 11, .and 0 1, .and 15 13, .or 14 16], 17⟩

private theorem ce3Circuit_energy_eq : ce3Circuit.energy = 8 := by
  have h_ite_le (c : Bool) : (if c = true then 1 else 0) ≤ 1 := by cases c <;> decide
  have hub : ce3Circuit.energy ≤ 8 := StdCircuit.energy_le_of_forall fun x => by
    let y01 := x 2 || x 3
    let y23 := x 4 || x 5
    let yAny := y01 || y23
    have hx_eq : ce3Circuit.energyOn x =
        (if !(x 0) = true then 1 else 0) +
        (if (x 1 || !(x 0)) = true then 1 else 0) +
        (if !(x 1 || !(x 0)) = true then 1 else 0) +
        (if y01 = true then 1 else 0) +
        (if y23 = true then 1 else 0) +
        (if yAny = true then 1 else 0) +
        (if (!(x 1 || !(x 0)) && yAny) = true then 1 else 0) +
        (if !(!(x 1 || !(x 0)) && yAny) = true then 1 else 0) +
        (if (!(x 0) && yAny) = true then 1 else 0) +
        (if (x 0 && x 1) = true then 1 else 0) +
        (if ((x 0 && x 1) && !(!(x 1 || !(x 0)) && yAny)) = true then 1 else 0) +
        (if ((!(x 0) && yAny) || ((x 0 && x 1) && !(!(x 1 || !(x 0)) && yAny))) = true
          then 1 else 0) := by
      simp [StdCircuit.energyOn, ce3Circuit, energyOnAux, StdGateOp.eval,
        StdGateOp.isInnerGate, OracleCircuit.lookup, y01, y23, yAny, Nat.add_assoc]
    rw [hx_eq]
    have hy1 := h_ite_le y01
    have hy2 := h_ite_le y23
    have hy3 := h_ite_le yAny
    have h8 := h_ite_le (!(x 0) && yAny)
    have h10 := h_ite_le ((x 0 && x 1) && !(!(x 1 || !(x 0)) && yAny))
    have h11 := h_ite_le ((!(x 0) && yAny) || ((x 0 && x 1) && !(!(x 1 || !(x 0)) && yAny)))
    cases hx0 : x 0 <;> cases hx1 : x 1
    · simp; omega
    · simp; omega
    · cases yAny <;> simp <;> omega
    · simp; omega
  have hlb : 8 ≤ ce3Circuit.energy := by
    let x8 : Assignment 6 := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 4)
    have hx8 : ce3Circuit.energyOn x8 = 8 := by decide
    exact hx8 ▸ ce3Circuit.energyOn_le_energy x8
  exact le_antisymm hub hlb

/-- Concrete `decide` witness verifying `c_e3` has `EC = 8`, `negCount = 3`, satisfies
`Remark 1`, and drops to `negCount = 0` after restricting `x₀ := false`. -/
theorem ce3_witness :
    ce3Circuit.WellFormed ∧
    ce3Circuit.Remark1Valid ∧
    ce3Circuit.negCount = 3 ∧
    ce3Circuit.energy = 8 ∧
    (simplifyWithSubst (fun i : Fin 6 => if i.val = 0 then some false else none)
      ce3Circuit).negCount = 0 := by
  have hwf_ce3 : ∀ j : Fin ce3Circuit.gates.length,
      ce3Circuit.gates[j.val].inputsLt (6 + j.val) = true := by decide
  refine ⟨StdCircuit.wellFormed_of_forall (by decide) (fun i hi => hwf_ce3 ⟨i, hi⟩),
    ⟨fun i s h => by
        fin_cases i <;> simp [ce3Circuit] at h <;> subst h
        · exact Or.inl (by decide)
        · exact Or.inr ⟨by decide, by decide, by decide⟩
        · exact Or.inr ⟨by decide, by decide, by decide⟩,
      fun i₁ i₂ s h1 h2 => by
        fin_cases i₁ <;> fin_cases i₂ <;> simp [ce3Circuit] at h1 h2 <;>
          first | exact rfl | (exfalso; omega)⟩,
    by decide, ce3Circuit_energy_eq, by decide⟩

/-- Two-bit `BinaryMachine.Program` realizing `OR_2` in at most `2` steps. -/
def or2Prog : BinaryMachine.Program :=
  [[(0, 0), (1, 2), (0, 0)], [(0, 0), (1, 0), (1, 0)]]

/-- Standard 2-input `.or` circuit matching `or2Prog` and `StdCircuit.toB2Circuit`. -/
def or2Circuit : StdCircuit 2 := ⟨[.or 0 1], 2⟩

/-- Explicit `Type 0` `BinaryMachine.Program` evaluator link equating `BinaryMachine.evaluate`,
`Turing.TM0` transitions (`evaluate_actual_transitions`), `orBool 2`, `StdCircuit.eval`, and
`StdCircuit.toB2Circuit.eval`. -/
theorem or2_binaryMachine_circuit_bridge (x : Assignment 2) :
    BinaryMachine.evaluate or2Prog [x 0, x 1] 2 = some (orBool 2 x) ∧
    BinaryMachine.evaluate or2Prog [x 0, x 1] 2 = some (or2Circuit.eval x) ∧
    BinaryMachine.evaluate or2Prog [x 0, x 1] 2 = some (or2Circuit.toB2Circuit.eval (List.ofFn x)) ∧
    (∃ t ≤ 2, ∃ final,
      PNP.ClockedSearch.Executes (Turing.TM0.step (BinaryMachine.machine or2Prog))
        (Turing.TM0.init ([x 0, x 1].map some)) t final ∧
      Turing.TM0.step (BinaryMachine.machine or2Prog) final = none ∧
      final.Tape.head = some (or2Circuit.eval x)) := by
  have hev : BinaryMachine.evaluate or2Prog [x 0, x 1] 2 = some (or2Circuit.eval x) := by
    have h01 : x = Fin.cases (x 0) (fun _ => x 1) := by
      funext i; fin_cases i <;> rfl
    rw [h01]
    cases x 0 <;> cases x 1 <;> decide
  have hor : orBool 2 x = or2Circuit.eval x := by
    have h01 : x = Fin.cases (x 0) (fun _ => x 1) := by
      funext i; fin_cases i <;> rfl
    rw [h01]
    cases x 0 <;> cases x 1 <;> decide
  have hb2 : or2Circuit.toB2Circuit.eval (List.ofFn x) = or2Circuit.eval x :=
    StdCircuit.eval_toB2Circuit or2Circuit x
  refine ⟨hev.trans (congrArg some hor.symm), hev, hev.trans (congrArg some hb2.symm), ?_⟩
  exact BinaryMachine.evaluate_actual_transitions or2Prog [x 0, x 1] 2 hev

/-- **`SSWX19` Barrier Bridge 1 (`sswx19_natural_proofs_barrier`):**
Combines `SSWX19` energy-complexity polynomial bounds with Razborov–Rudich Natural Proofs. -/
theorem sswx19_natural_proofs_barrier
    {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S)
    (hSec : PNP.NaturalProofsBarrier.PRFSecure F invDenom)
    (P : PNP.NaturalProofsBarrier.TruthTableProperty) :
    (∀ {n : Nat} (f : Assignment n → Bool),
      detDepth f ≤ (energyComplexity f + 1) ^ 2) ∧
    ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
      PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S) :=
  ⟨fun f => sswx19_thm5_dt_le_ec_sq f,
    PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P⟩

/-- **`SSWX19` Barrier Bridge 2 (`sswx19_algebrization_barrier`):**
Combines `SSWX19`'s quadratic `AND_{49}` vs `OR_{49}` energy separation with Aaronson–Wigderson's
bidirectional algebrization barrier and degree-`n` `AND_n`/`OR_n` polynomial walls. -/
theorem sswx19_algebrization_barrier :
    (energyComplexity (orBool 49) ≤ 20 ∧ 24 ≤ energyComplexity (andBool 49)) ∧
    (((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
        (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
    ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)) ∧
      ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle))))) := by
  have hsep := sswx19_coisomorphic_and_or_separation
  have halg := PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  exact ⟨⟨hsep.2.1, hsep.2.2.1⟩, halg.1, halg.2.1⟩

/-- **`SSWX19` Barrier Bridge 3 (`sswx19_pich_vtc0_unprovability`):**
Pairs `SSWX19` constructive circuit energy upper/lower bounds with Pich's conditional `VTC⁰`
unprovability theorem under any secure `TC⁰` PRF ensemble. -/
theorem sswx19_pich_vtc0_unprovability
    {d A k : Nat} {invDenom : Nat → Nat} (F : PNP.PichVTC0AndVNC1Unprovability.TC0PRF d A k)
    (hSec : PNP.PichVTC0AndVNC1Unprovability.TC0PRFSecure F invDenom)
    {tVar mVar cVar xVar wVar : Nat}
    (htm : tVar ≠ mVar) (htc : tVar ≠ cVar) (htx : tVar ≠ xVar) (htw : tVar ≠ wVar)
    (hmc : mVar ≠ cVar) (hmx : mVar ≠ xVar) (hmw : mVar ≠ wVar)
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm pow2Term sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm}
    (ht_n : nTerm.hasStrVar tVar = false) (ht_p : pow2Term.hasStrVar tVar = false)
    (ht_s : sTerm.hasStrVar tVar = false)
    (hm_n : nTerm.hasStrVar mVar = false) (hm_p : pow2Term.hasStrVar mVar = false)
    (hm_s : sTerm.hasStrVar mVar = false)
    (hc_n : nTerm.hasStrVar cVar = false) (hc_p : pow2Term.hasStrVar cVar = false)
    (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_p : pow2Term.hasStrVar xVar = false)
    (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_p : pow2Term.hasStrVar wVar = false)
    (hw_s : sTerm.hasStrVar wVar = false)
    (premForm : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form)
    (hprem_c : premForm.hasStrVar cVar = false)
    (ρ : Nat → Nat → Nat) (n₀ : Nat)
    (hn_eval : ∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n)
    (hp2_eval : ∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n)
    (hs_ge : ∀ n ≥ n₀,
      PNP.Depth3TC0AndPRFFrontier.tc0CompiledPolyBound A k n + 1 ≤
        sTerm.eval (ρ n) (fun _ => []))
    (P : Word → Bool) (hP_tc0 : PNP.SecondOrderBoundedArith.InUniformTC0 P)
    (hLarge : PNP.NaturalProofsBarrier.LargeDensity (fun _ T => P T) invDenom)
    (hP_prem : ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
      PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
        (PNP.ParisWilkieAC0FregeIndependence.updateEnv
          (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) tVar T) mVar
          (PNP.SecondOrderBoundedArith.pow2Table n)) premForm = true) :
    (∀ {n : Nat} (f : Assignment n → Bool),
      detDepth f ≤ (energyComplexity f + 1) ^ 2) ∧
    IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
      [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
        (cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
      [PNP.SecondOrderBoundedArith.isPow2TableForm mVar nTerm pow2Term
          (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
       premForm,
       PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
         (max (max nTerm.maxVar sTerm.maxVar)
           (PNP.VTC0AndVNC1KPTWitnessing.ttBitAtWord tVar mVar xVar nTerm pow2Term
             (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
      [PNP.VTC0AndVNC1KPTWitnessing.circuitLBTTBodyS2
        tVar mVar cVar xVar wVar nTerm pow2Term sTerm]) :=
  ⟨fun f => sswx19_thm5_dt_le_ec_sq f,
    PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf
      F hSec htm htc htx htw hmc hmx hmw hcx hcw hxw
      ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
      premForm hprem_c ρ n₀ hn_eval hp2_eval hs_ge P hP_tc0 hLarge hP_prem⟩

/-- **Isolated `Peano` Consistency Capstone (`sswx19_grand_barrier_synthesis_capstone`):**
Packages the full `SSWX19` circuit energy suite alongside `four_barrier_and_escape_route_synthesis`,
isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final
capstone theorem. -/
theorem sswx19_grand_barrier_synthesis_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat} (f : Assignment n → Bool),
      (detDepth f = 0 → energyComplexity f = 0) ∧
      (0 < detDepth f → energyComplexity f ≤ n + 2 * detDepth f - 2) ∧
      detDepth f ≤ (energyComplexity f + 1) ^ 2) ∧
    (∀ n : Nat,
      energyComplexity (orBool n) ≤ 3 * Nat.sqrt n + 1 ∧
      n ≤ (energyComplexity (orBool n) + 1) ^ 2) ∧
    (energyComplexity (orBool 49) ≤ 20 ∧ 24 ≤ energyComplexity (andBool 49)) ∧
    (∀ (k : Nat) (g : Assignment k → Bool),
      energyComplexity (addrFn k) ≤ 3 * k ∧
      k ≤ 2 * energyComplexity (eaddrFn k g) ∧
      energyComplexity (eaddrFn k g) ≤ 5 * k + 2) ∧
    (∀ x : Assignment 2,
      BinaryMachine.evaluate or2Prog [x 0, x 1] 2 = some (or2Circuit.toB2Circuit.eval (List.ofFn x))) ∧
    ((∀ (p : BinaryMachine.Program) (x : Word) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
        False)) := by
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨fun f => ?_, fun n => ?_, ?_, fun k g => ?_, fun x => ?_, hfour.2.2.1.1, hfour.2.2.2.1⟩
  · have ht3 := sswx19_thm3_energy_le_n_plus_two_dt f
    exact ⟨ht3.1, fun hd => (ht3.2 hd).1, sswx19_thm5_dt_le_ec_sq f⟩
  · have hor := sswx19_prop1_or_tightness n
    exact ⟨hor.2.1, hor.2.2.1⟩
  · have hsep := sswx19_coisomorphic_and_or_separation
    exact ⟨hsep.2.1, hsep.2.2.1⟩
  · have hp2 := sswx19_prop2_eaddr_tightness k g
    exact ⟨sswx19_lem3_addr_ub k, hp2.1, hp2.2.1⟩
  · exact (or2_binaryMachine_circuit_bridge x).2.2.1

end PNP.SSWX19EnergyTightnessAtlas
