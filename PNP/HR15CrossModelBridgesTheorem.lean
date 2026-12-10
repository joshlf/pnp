/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HR15MediumFanInCore
import PNP.HR15MediumFanInNOFTheorem
import PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore
import PNP.CKSVUnlayeredValiantCutLB
import PNP.HeytingFPBinaryBridge

/-!
# HR '15: Cross-Model Bridges (`Propositions 7–10`) & Physical Clocked `Type 0` Witnesses

Fourth core module formalizing Section 4 of Pavel Hrubeš and Anup Rao, *Circuits with Medium
Fan-In*, *30th Conference on Computational Complexity (CCC 2015)*, LIPIcs Vol. 33, pp. 381–391
(`https://doi.org/10.4230/LIPIcs.CCC.2015.381`; full ECCC Report TR14-020,
`https://eccc.weizmann.ac.il/report/2014/020/`), with zero external black-boxes:

1. **`Proposition 7` — Valiant (1977) Depth-Reduction Bridge (`b2WireDepth`, `b2CircuitDepth`,
   `hr15_prop7_valiant_b2_depth_bridge`, `hr15_prop7_linear_log_depth_corollary`):**
   - Constructive MSB-bucket reduction of any well-formed `B2Circuit` of depth `< 2 ^ m` and size
     `s` via `CKSVUnlayeredValiantCutLB.exists_light_bit_buckets` and `chain_len_le_pow_card`,
     yielding a `MedFanInCircuit` of size `≤ 2 * r * s / m + 1` and fan-in `≤ 2 ^ (2 ^ (m - r))`,
     plus the linear-size logarithmic-depth `O(n log(1 / ε) / log log n)` corollary at fan-in
     `≤ ⌊n ^ ε⌋`.
2. **`Proposition 8` — Oblivious Branching Program Bridge (`ObliviousBP n S 1`,
   `hr15_prop8_oblivious_bp_bridge`, `hr15_prop8_oblivious_bp_timespace_lb`):**
   - Constructive chunked simulation of `BNS92GIPLowerBoundAndBranchingTradeoffCore.ObliviousBP n S 1`
     of length `ℓ` and space `S` (`w = 2 ^ S`) by a `MedFanInCircuit` of fan-in `≤ c + S` and size
     `≤ ⌈ℓ / c⌉ * S` (for `S ≥ 1`, and `≤ 1` for `S = 0`), combined with `Theorem 1`
     (`HR15MediumFanInNOFTheorem.hr15_theorem1_gip_circuit_lb`) to establish
     `ℓ * S ≥ Ω(n (log₂ n)²)` whenever `1 ≤ S ≤ ⌊ε n / 2⌋`.
3. **`Proposition 9` — Depth-3 `AC⁰` Simulation (`Depth3OrAndOr`,
   `hr15_prop9_depth3_ac0_simulation`):**
   - Explicit depth-3 `OR-AND-OR` simulation of any `MedFanInCircuit` of input fan-in `≤ k` and
     `s = C.starSize` via `Prop 4` consistency CNFs with at most `2 ^ s` middle-AND terms,
     `s * 2 ^ (s + k)` bottom-OR clauses, and `k * s * 2 ^ (s + k)` literal leaves.
4. **`Proposition 10` — `𝔽₂` Variety Extractor Bridge (`localBoolFnDefectPoly`,
   `IsF2VarietyExtractor`, `hr15_prop10_f2_variety_extractor_bridge`):**
   - Explicit multilinear `MvPolynomial (Fin n) (ZMod 2)` consistency-polynomial variety of degree
     `≤ k` and size `≥ 2 ^ (n - s)` on which `C.eval` is constant, proving
     `(1 - ρ) * n < C.starSize ≤ C.size` for every extractor for degree-`k` `𝔽₂`-varieties of size
     `≥ 2 ^ (ρ n)`.
5. **Physical Clocked `Type 0` `BinaryMachine` Witnesses (`hr15PointerPairLang`,
   `hr15NormalizePair`, `hr15_type0_binaryMachine_witnesses`):**
   - Constructive `BMDecidableInP` and `BMPolyTimeFn` witnesses over `PNP.HeytingFPBinaryBridge`.

## References

- Pavel Hrubeš and Anup Rao (2015), *Circuits with Medium Fan-In*, *CCC 2015*, LIPIcs Vol. 33,
  pp. 381–391 (`https://doi.org/10.4230/LIPIcs.CCC.2015.381`; ECCC Report TR14-020,
  `https://eccc.weizmann.ac.il/report/2014/020/`).
- Leslie G. Valiant (1977), *Graph-Theoretic Arguments in Low-Level Complexity*, *MFCS 1977*,
  LNCS Vol. 53, pp. 162–176 (`https://doi.org/10.1007/3-540-08353-7_135`).
- László Babai, Noam Nisan, and Mario Szegedy (1992), *Multiparty Protocols, Pseudorandom
  Generators for Logspace, and Time-Space Trade-offs*, *J. Comput. Syst. Sci.* 45(2):204–232
  (`https://doi.org/10.1016/0022-0000(92)90047-m`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HR15CrossModelBridgesTheorem

open scoped BigOperators
open PNP.HR15MediumFanInCore
open PNP.HR15MediumFanInNOFTheorem
open PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore
open PNP.CKSVUnlayeredValiantCutLB
open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Cross-Model Bridges (`Propositions 7–10`) -/

section BridgesProp7To10

/-! ### `Proposition 7`: Valiant (1977) Depth-Reduction Bridge from `B_2` Circuits -/

/-- Topological DAG depth of wire `w` in a `B2Circuit` `C`: inputs `< C.varCount` have depth `0`,
and gate `i` (`w = C.varCount + i`) has depth `1 + max (depth lhs) (depth rhs)`. -/
def b2WireDepth (C : B2Circuit) (w : Nat) : Nat :=
  if hw : w < C.varCount then 0
  else
    let idx := w - C.varCount
    if hidx : idx < C.gates.length then
      let g := C.gates[idx]
      if hwf : g.lhs < w ∧ g.rhs < w then
        1 + max (b2WireDepth C g.lhs) (b2WireDepth C g.rhs)
      else 0
    else 0
termination_by w
decreasing_by all_goals (first | exact hwf.1 | exact hwf.2)

/-- Depth of a `B2Circuit`: maximum `b2WireDepth C w` over all wires `w < C.varCount + C.gates.length`. -/
def b2CircuitDepth (C : B2Circuit) : Nat :=
  (Finset.range (C.varCount + C.gates.length)).sup (b2WireDepth C)

/-- In a `WellFormed` `B2Circuit`, gate `i` has strictly larger `b2WireDepth` than both its inputs. -/
theorem b2WireDepth_gate_gt {C : B2Circuit} (hWF : C.WellFormed) (i : Fin C.gates.length) :
    b2WireDepth C C.gates[i.val].lhs < b2WireDepth C (C.varCount + i.val) ∧
    b2WireDepth C C.gates[i.val].rhs < b2WireDepth C (C.varCount + i.val) := by
  have hg := hWF.2 i
  have hEq : b2WireDepth C (C.varCount + i.val) =
      1 + max (b2WireDepth C C.gates[i.val].lhs) (b2WireDepth C C.gates[i.val].rhs) := by
    rw [b2WireDepth]
    have hnot : ¬ (C.varCount + i.val < C.varCount) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    simp only [Nat.add_sub_cancel_left, i.isLt, ↓reduceDIte, hg.1, hg.2, and_self]
  rw [hEq]
  exact ⟨by omega, by omega⟩

/-- Every wire `w < C.varCount + C.gates.length` has `b2WireDepth C w ≤ b2CircuitDepth C`. -/
theorem b2WireDepth_le_circuitDepth (C : B2Circuit) {w : Nat}
    (hw : w < C.varCount + C.gates.length) :
    b2WireDepth C w ≤ b2CircuitDepth C :=
  Finset.le_sup (f := b2WireDepth C) (Finset.mem_range.mpr hw)

/-- Uncut terminal cone of wire `w` stopping at inputs `< C.varCount` and gates in `cutGates`. -/
private def b2StopCone (C : B2Circuit) (cutGates : Finset (Fin C.gates.length))
    (w : Nat) : Finset Nat :=
  if hw : w < C.varCount then {w}
  else
    let idx := w - C.varCount
    if hidx : idx < C.gates.length then
      if (⟨idx, hidx⟩ : Fin C.gates.length) ∈ cutGates then {w}
      else
        let g := C.gates[idx]
        if hwf : g.lhs < w ∧ g.rhs < w then
          b2StopCone C cutGates g.lhs ∪ b2StopCone C cutGates g.rhs
        else {w}
    else ∅
termination_by w
decreasing_by all_goals (first | exact hwf.1 | exact hwf.2)

/-- Maximum length (vertex count) of an uncut chain ending at wire `w` in `C` relative to `cutGates`. -/
private def b2UncutHeight (C : B2Circuit) (cutGates : Finset (Fin C.gates.length))
    (w : Nat) : Nat :=
  if hw : w < C.varCount then 1
  else
    let idx := w - C.varCount
    if hidx : idx < C.gates.length then
      if (⟨idx, hidx⟩ : Fin C.gates.length) ∈ cutGates then 1
      else
        let g := C.gates[idx]
        if hwf : g.lhs < w ∧ g.rhs < w then
          1 + max (b2UncutHeight C cutGates g.lhs) (b2UncutHeight C cutGates g.rhs)
        else 1
    else 1
termination_by w
decreasing_by all_goals (first | exact hwf.1 | exact hwf.2)

/-- Every wire `w` satisfies `1 ≤ b2UncutHeight C cutGates w` and
`(b2StopCone C cutGates w).card ≤ 2 ^ (b2UncutHeight C cutGates w - 1)`. -/
private theorem b2StopCone_card_le_pow_height (C : B2Circuit)
    (cutGates : Finset (Fin C.gates.length)) :
    ∀ w : Nat,
      1 ≤ b2UncutHeight C cutGates w ∧
      (b2StopCone C cutGates w).card ≤ 2 ^ (b2UncutHeight C cutGates w - 1) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rw [b2UncutHeight, b2StopCone]
    by_cases hw : w < C.varCount
    · simp [hw]
    · rw [dite_eq_right_of_eq_false (eq_false hw), dite_eq_right_of_eq_false (eq_false hw)]
      dsimp only
      by_cases hidx : w - C.varCount < C.gates.length
      · rw [dite_eq_left_of_eq_true (eq_true hidx), dite_eq_left_of_eq_true (eq_true hidx)]
        by_cases hcut : (⟨w - C.varCount, hidx⟩ : Fin C.gates.length) ∈ cutGates
        · simp [hcut]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcut),
            ite_eq_right_of_eq_false _ _ (eq_false hcut)]
          by_cases hwf : C.gates[w - C.varCount].lhs < w ∧ C.gates[w - C.varCount].rhs < w
          · rw [dite_eq_left_of_eq_true (eq_true hwf), dite_eq_left_of_eq_true (eq_true hwf)]
            obtain ⟨hl1, hl2⟩ := ih _ hwf.1
            obtain ⟨hr1, hr2⟩ := ih _ hwf.2
            refine ⟨by omega, ?_⟩
            set hL := b2UncutHeight C cutGates C.gates[w - C.varCount].lhs
            set hR := b2UncutHeight C cutGates C.gates[w - C.varCount].rhs
            have hleL : 2 ^ (hL - 1) ≤ 2 ^ (max hL hR - 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hleR : 2 ^ (hR - 1) ≤ 2 ^ (max hL hR - 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            calc (b2StopCone C cutGates C.gates[w - C.varCount].lhs ∪
                  b2StopCone C cutGates C.gates[w - C.varCount].rhs).card
                ≤ (b2StopCone C cutGates C.gates[w - C.varCount].lhs).card +
                  (b2StopCone C cutGates C.gates[w - C.varCount].rhs).card :=
                  Finset.card_union_le _ _
              _ ≤ 2 ^ (hL - 1) + 2 ^ (hR - 1) := Nat.add_le_add hl2 hr2
              _ ≤ 2 ^ (max hL hR - 1) + 2 ^ (max hL hR - 1) := Nat.add_le_add hleL hleR
              _ = 2 ^ (max hL hR) := by
                  have hpos : 1 ≤ max hL hR := by omega
                  have hsub : max hL hR = (max hL hR - 1) + 1 := by omega
                  conv_rhs => rw [hsub, pow_succ, Nat.mul_two]
              _ = 2 ^ (1 + max hL hR - 1) := by congr 1; omega
          · rw [dite_eq_right_of_eq_false (eq_false hwf), dite_eq_right_of_eq_false (eq_false hwf)]
            simp
      · rw [dite_eq_right_of_eq_false (eq_false hidx), dite_eq_right_of_eq_false (eq_false hidx)]
        simp

/-- Every wire in `b2StopCone C cutGates w` (on a well-formed `B2Circuit`) is `≤ w`, and is either
an input `< C.varCount` or a cut gate `C.varCount + j` with `j ∈ cutGates`. -/
private theorem b2StopCone_mem_spec_wf {C : B2Circuit} (hWF : C.WellFormed)
    (cutGates : Finset (Fin C.gates.length)) :
    ∀ w : Nat, w < C.varCount + C.gates.length → ∀ u ∈ b2StopCone C cutGates w,
      u ≤ w ∧ (u < C.varCount ∨ ∃ j : Fin C.gates.length, j ∈ cutGates ∧ u = C.varCount + j.val) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw_lt u hu
    rw [b2StopCone] at hu
    by_cases hw : w < C.varCount
    · simp only [hw, ↓reduceDIte, Finset.mem_singleton] at hu
      subst hu; exact ⟨le_rfl, Or.inl hw⟩
    · rw [dite_eq_right_of_eq_false (eq_false hw)] at hu
      dsimp only at hu
      have hidx : w - C.varCount < C.gates.length := by omega
      rw [dite_eq_left_of_eq_true (eq_true hidx)] at hu
      by_cases hcut : (⟨w - C.varCount, hidx⟩ : Fin C.gates.length) ∈ cutGates
      · simp only [hcut, ↓reduceIte, Finset.mem_singleton] at hu
        subst hu
        exact ⟨le_rfl, Or.inr ⟨⟨u - C.varCount, hidx⟩, hcut, by dsimp only; omega⟩⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)] at hu
        have hwf_i := hWF.2 ⟨w - C.varCount, hidx⟩
        dsimp only at hwf_i
        have hwf : C.gates[w - C.varCount].lhs < w ∧ C.gates[w - C.varCount].rhs < w := by
          exact ⟨by omega, by omega⟩
        rw [dite_eq_left_of_eq_true (eq_true hwf)] at hu
        rcases Finset.mem_union.mp hu with hl | hr
        · obtain ⟨hle, hty⟩ := ih _ hwf.1 (lt_trans hwf.1 hw_lt) u hl
          exact ⟨le_trans hle (le_of_lt hwf.1), hty⟩
        · obtain ⟨hle, hty⟩ := ih _ hwf.2 (lt_trans hwf.2 hw_lt) u hr
          exact ⟨le_trans hle (le_of_lt hwf.2), hty⟩

/-- Every uncut wire `w` realizes an increasing depth chain of length `b2UncutHeight C cutGates w`
ending at `b2WireDepth C w` whose steps stay inside `S_keep = Finset.range m \ D`. -/
private theorem b2UncutHeight_witness_chain {C : B2Circuit} (hWF : C.WellFormed) {m : Nat}
    (hdepth : b2CircuitDepth C < 2 ^ m) (D : Finset Nat)
    (cutGates : Finset (Fin C.gates.length))
    (hcut_spec : ∀ i : Fin C.gates.length, i ∉ cutGates →
      msbDiff (b2WireDepth C C.gates[i.val].lhs) (b2WireDepth C (C.varCount + i.val)) m ∉ D ∧
      msbDiff (b2WireDepth C C.gates[i.val].rhs) (b2WireDepth C (C.varCount + i.val)) m ∉ D) :
    ∀ w : Nat, w < C.varCount + C.gates.length →
      ∃ (vs : List Nat) (hne : vs ≠ []),
        vs.length = b2UncutHeight C cutGates w ∧
        vs.getLast hne = b2WireDepth C w ∧
        (∀ v ∈ vs, v < 2 ^ m) ∧
        vs.IsChain (fun u v => u < v ∧ msbDiff u v m ∈ Finset.range m \ D) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw_lt
    have hdw_lt : b2WireDepth C w < 2 ^ m :=
      lt_of_le_of_lt (b2WireDepth_le_circuitDepth C hw_lt) hdepth
    rw [b2UncutHeight]
    by_cases hw : w < C.varCount
    · rw [dite_eq_left_of_eq_true (eq_true hw)]
      exact ⟨[b2WireDepth C w], by simp, rfl, rfl, by simpa using hdw_lt, List.isChain_singleton _⟩
    · rw [dite_eq_right_of_eq_false (eq_false hw)]
      dsimp only
      have hidx : w - C.varCount < C.gates.length := by omega
      rw [dite_eq_left_of_eq_true (eq_true hidx)]
      by_cases hcut : (⟨w - C.varCount, hidx⟩ : Fin C.gates.length) ∈ cutGates
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcut)]
        exact ⟨[b2WireDepth C w], by simp, rfl, rfl, by simpa using hdw_lt, List.isChain_singleton _⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)]
        let i : Fin C.gates.length := ⟨w - C.varCount, hidx⟩
        have hw_eq : C.varCount + i.val = w := by dsimp only [i]; omega
        have hwf_i := hWF.2 i
        have hwf : C.gates[w - C.varCount].lhs < w ∧ C.gates[w - C.varCount].rhs < w :=
          ⟨by dsimp only [i] at hwf_i; omega, by dsimp only [i] at hwf_i; omega⟩
        rw [dite_eq_left_of_eq_true (eq_true hwf)]
        have hgt := b2WireDepth_gate_gt hWF i
        rw [hw_eq] at hgt
        have hnotD := hcut_spec i hcut
        rw [hw_eq] at hnotD
        obtain ⟨vsL, hneL, hlenL, hlastL, hltL, hchL⟩ :=
          ih _ hwf.1 (lt_trans hwf.1 hw_lt)
        obtain ⟨vsR, hneR, hlenR, hlastR, hltR, hchR⟩ :=
          ih _ hwf.2 (lt_trans hwf.2 hw_lt)
        have happend : ∀ (vs : List Nat) (hne : vs ≠ []) (u : Nat),
            vs.getLast hne = u →
            (∀ v ∈ vs, v < 2 ^ m) →
            vs.IsChain (fun a b => a < b ∧ msbDiff a b m ∈ Finset.range m \ D) →
            u < b2WireDepth C w →
            msbDiff u (b2WireDepth C w) m ∉ D →
            (vs ++ [b2WireDepth C w]) ≠ [] ∧
            (vs ++ [b2WireDepth C w]).length = 1 + vs.length ∧
            (vs ++ [b2WireDepth C w]).getLast (by simp) = b2WireDepth C w ∧
            (∀ v ∈ vs ++ [b2WireDepth C w], v < 2 ^ m) ∧
            (vs ++ [b2WireDepth C w]).IsChain
              (fun a b => a < b ∧ msbDiff a b m ∈ Finset.range m \ D) := by
          intro vs hne u hlast hlt_vs hch_vs hu_lt hu_notD
          refine ⟨by simp, by simp [Nat.add_comm], by simp, ?_, ?_⟩
          · intro v hv
            rcases List.mem_append.mp hv with h1 | h2
            · exact hlt_vs v h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hdw_lt
          · rw [List.isChain_append]
            refine ⟨hch_vs, List.isChain_singleton _, fun x hx y hy => ?_⟩
            have hx_eq : x = u := by
              rw [List.getLast?_eq_some_getLast hne] at hx
              exact (Option.some.inj hx).symm.trans hlast
            have hy_eq : y = b2WireDepth C w := by
              simp only [List.head?_cons] at hy
              exact (Option.some.inj hy).symm
            rw [hx_eq, hy_eq]
            have hms_lt : msbDiff u (b2WireDepth C w) m < m :=
              (msbDiff_spec_of_lt hu_lt hdw_lt).1
            exact ⟨hu_lt, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hms_lt, hu_notD⟩⟩
        by_cases hmax : b2UncutHeight C cutGates C.gates[w - C.varCount].rhs ≤
            b2UncutHeight C cutGates C.gates[w - C.varCount].lhs
        · rw [max_eq_left hmax]
          obtain ⟨h1, h2, h3, h4, h5⟩ := happend vsL hneL _ hlastL hltL hchL hgt.1 hnotD.1
          exact ⟨vsL ++ [b2WireDepth C w], h1, by rw [h2, hlenL], h3, h4, h5⟩
        · rw [max_eq_right (le_of_not_ge hmax)]
          obtain ⟨h1, h2, h3, h4, h5⟩ := happend vsR hneR _ hlastR hltR hchR hgt.2 hnotD.2
          exact ⟨vsR ++ [b2WireDepth C w], h1, by rw [h2, hlenR], h3, h4, h5⟩

/-- Auxiliary wire evaluator of a `B2Circuit` from given input bits `x` and cut-gate values `cutVals`,
stopping recursion at inputs `< C.varCount` and at gates in `cutGates`. -/
private def b2EvalFromCut (C : B2Circuit) (cutGates : Finset (Fin C.gates.length))
    (x : Fin C.varCount → Bool) (cutVals : Fin C.gates.length → Bool) (w : Nat) : Bool :=
  if hw : w < C.varCount then x ⟨w, hw⟩
  else
    let idx := w - C.varCount
    if hidx : idx < C.gates.length then
      if (⟨idx, hidx⟩ : Fin C.gates.length) ∈ cutGates then cutVals ⟨idx, hidx⟩
      else
        let g := C.gates[idx]
        if hwf : g.lhs < w ∧ g.rhs < w then
          g.op.eval (b2EvalFromCut C cutGates x cutVals g.lhs)
            (b2EvalFromCut C cutGates x cutVals g.rhs)
        else false
    else false
termination_by w
decreasing_by all_goals (first | exact hwf.1 | exact hwf.2)

/-- `b2EvalFromCut C cutGates x cutVals w` depends only on `x v` for `v ∈ b2StopCone` and
`cutVals j` for `C.varCount + j ∈ b2StopCone`. -/
private theorem b2EvalFromCut_dependsOnly (C : B2Circuit)
    (cutGates : Finset (Fin C.gates.length))
    (x x' : Fin C.varCount → Bool) (cv cv' : Fin C.gates.length → Bool) :
    ∀ w : Nat,
      (∀ v : Fin C.varCount, v.val ∈ b2StopCone C cutGates w → x v = x' v) →
      (∀ j : Fin C.gates.length, j ∈ cutGates → C.varCount + j.val ∈ b2StopCone C cutGates w →
        cv j = cv' j) →
      b2EvalFromCut C cutGates x cv w = b2EvalFromCut C cutGates x' cv' w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hx hcv
    rw [b2EvalFromCut, b2EvalFromCut]
    by_cases hw : w < C.varCount
    · rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw)]
      apply hx ⟨w, hw⟩
      rw [b2StopCone, dite_eq_left_of_eq_true (eq_true hw)]
      exact Finset.mem_singleton_self w
    · rw [dite_eq_right_of_eq_false (eq_false hw), dite_eq_right_of_eq_false (eq_false hw)]
      dsimp only
      by_cases hidx : w - C.varCount < C.gates.length
      · rw [dite_eq_left_of_eq_true (eq_true hidx), dite_eq_left_of_eq_true (eq_true hidx)]
        by_cases hcut : (⟨w - C.varCount, hidx⟩ : Fin C.gates.length) ∈ cutGates
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcut), ite_eq_left_of_eq_true _ _ (eq_true hcut)]
          apply hcv ⟨w - C.varCount, hidx⟩ hcut
          rw [b2StopCone, dite_eq_right_of_eq_false (eq_false hw),
            dite_eq_left_of_eq_true (eq_true hidx), ite_eq_left_of_eq_true _ _ (eq_true hcut)]
          have heq : C.varCount + (w - C.varCount) = w := by omega
          rw [heq]; exact Finset.mem_singleton_self w
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcut),
            ite_eq_right_of_eq_false _ _ (eq_false hcut)]
          by_cases hwf : C.gates[w - C.varCount].lhs < w ∧ C.gates[w - C.varCount].rhs < w
          · rw [dite_eq_left_of_eq_true (eq_true hwf), dite_eq_left_of_eq_true (eq_true hwf)]
            have hcone : b2StopCone C cutGates w =
                b2StopCone C cutGates C.gates[w - C.varCount].lhs ∪
                b2StopCone C cutGates C.gates[w - C.varCount].rhs := by
              rw [b2StopCone, dite_eq_right_of_eq_false (eq_false hw),
                dite_eq_left_of_eq_true (eq_true hidx), ite_eq_right_of_eq_false _ _ (eq_false hcut),
                dite_eq_left_of_eq_true (eq_true hwf)]
            have hL := ih _ hwf.1
              (fun v hv => hx v (by rw [hcone]; exact Finset.mem_union_left _ hv))
              (fun j hj hjm => hcv j hj (by rw [hcone]; exact Finset.mem_union_left _ hjm))
            have hR := ih _ hwf.2
              (fun v hv => hx v (by rw [hcone]; exact Finset.mem_union_right _ hv))
              (fun j hj hjm => hcv j hj (by rw [hcone]; exact Finset.mem_union_right _ hjm))
            rw [hL, hR]
          · rw [dite_eq_right_of_eq_false (eq_false hwf), dite_eq_right_of_eq_false (eq_false hwf)]
      · rw [dite_eq_right_of_eq_false (eq_false hidx), dite_eq_right_of_eq_false (eq_false hidx)]

/-- Exact wire value of `C : B2Circuit` on `wordOfFun C.varCount x`. -/
private def b2ActualWire (C : B2Circuit) (x : Fin C.varCount → Bool) (w : Nat) : Bool :=
  PNP.OracleCircuit.lookup (evalB2Gates C.gates (wordOfFun C.varCount x)) w

/-- On a `WellFormed` `B2Circuit`, wire `C.varCount + i` evaluates `C.gates[i].op.eval` on its
two incoming wire values `b2ActualWire C x lhs` and `b2ActualWire C x rhs`. -/
private theorem b2ActualWire_gate_eq {C : B2Circuit} (hWF : C.WellFormed)
    (x : Fin C.varCount → Bool) (i : Fin C.gates.length) :
    b2ActualWire C x (C.varCount + i.val) =
      C.gates[i.val].op.eval
        (b2ActualWire C x C.gates[i.val].lhs)
        (b2ActualWire C x C.gates[i.val].rhs) := by
  have hwf_i := hWF.2 i
  unfold b2ActualWire
  have hsplit : C.gates = C.gates.take i.val ++ [C.gates[i.val]] ++ C.gates.drop (i.val + 1) := by
    have h1 := List.take_append_drop i.val C.gates
    have h2 : C.gates.drop i.val = C.gates[i.val] :: C.gates.drop (i.val + 1) :=
      List.drop_eq_getElem_cons i.isLt
    rw [h2] at h1
    rw [List.append_assoc]
    exact h1.symm
  have hpref_len : (evalB2Gates (C.gates.take i.val) (wordOfFun C.varCount x)).length =
      C.varCount + i.val := by
    rw [evalB2Gates_length, wordOfFun_length, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  have hstep_len : (evalB2Gates (C.gates.take i.val ++ [C.gates[i.val]])
      (wordOfFun C.varCount x)).length = C.varCount + i.val + 1 := by
    rw [evalB2Gates_length, wordOfFun_length, List.length_append, List.length_take,
      List.length_singleton, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
    omega
  have hlook_in : ∀ u < C.varCount + i.val,
      PNP.OracleCircuit.lookup (evalB2Gates C.gates (wordOfFun C.varCount x)) u =
        PNP.OracleCircuit.lookup (evalB2Gates (C.gates.take i.val) (wordOfFun C.varCount x)) u := by
    intro u hu
    have hsp : C.gates = C.gates.take i.val ++ C.gates.drop i.val :=
      (List.take_append_drop i.val C.gates).symm
    conv_lhs => rw [hsp, evalB2Gates_append]
    rw [evalB2Gates_prefix (C.gates.drop i.val) _ (by rw [hpref_len]; exact hu)]
  rw [hlook_in _ hwf_i.1, hlook_in _ hwf_i.2]
  conv_lhs => arg 1; rw [hsplit, evalB2Gates_append]
  rw [evalB2Gates_prefix (C.gates.drop (i.val + 1)) _ (by rw [hstep_len]; omega)]
  rw [evalB2Gates_append]
  dsimp only [evalB2Gates]
  rw [lookup_append_singleton_eq hpref_len]

/-- On a `WellFormed` `B2Circuit`, `b2EvalFromCut` supplied with actual gate values matches
`b2ActualWire` identically on every wire `w < C.varCount + C.gates.length`. -/
private theorem b2EvalFromCut_eq_actual {C : B2Circuit} (hWF : C.WellFormed)
    (cutGates : Finset (Fin C.gates.length)) (x : Fin C.varCount → Bool) :
    ∀ w : Nat, w < C.varCount + C.gates.length →
      b2EvalFromCut C cutGates x (fun j => b2ActualWire C x (C.varCount + j.val)) w =
        b2ActualWire C x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw_lt
    rw [b2EvalFromCut]
    by_cases hw : w < C.varCount
    · rw [dite_eq_left_of_eq_true (eq_true hw)]
      unfold b2ActualWire
      rw [evalB2Gates_prefix C.gates (wordOfFun C.varCount x)
        (by rw [wordOfFun_length]; exact hw)]
      exact (lookup_wordOfFun x ⟨w, hw⟩).symm
    · rw [dite_eq_right_of_eq_false (eq_false hw)]
      dsimp only
      have hidx : w - C.varCount < C.gates.length := by omega
      rw [dite_eq_left_of_eq_true (eq_true hidx)]
      by_cases hcut : (⟨w - C.varCount, hidx⟩ : Fin C.gates.length) ∈ cutGates
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcut)]
        have heq : C.varCount + (w - C.varCount) = w := by omega
        rw [heq]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)]
        let i : Fin C.gates.length := ⟨w - C.varCount, hidx⟩
        have hw_eq : C.varCount + i.val = w := by dsimp only [i]; omega
        have hwf_i := hWF.2 i
        have hwf : C.gates[w - C.varCount].lhs < w ∧ C.gates[w - C.varCount].rhs < w :=
          ⟨by dsimp only [i] at hwf_i; omega, by dsimp only [i] at hwf_i; omega⟩
        rw [dite_eq_left_of_eq_true (eq_true hwf)]
        rw [ih _ hwf.1 (lt_trans hwf.1 hw_lt), ih _ hwf.2 (lt_trans hwf.2 hw_lt)]
        have hgate := (b2ActualWire_gate_eq hWF x i).symm
        dsimp only [i] at hgate
        rwa [hw_eq] at hgate

/-- Valiant '77 depth-bucketing cut existence: for any well-formed `B2Circuit` of depth `< 2 ^ m`
and `r ≤ m` (`1 ≤ m`), there is a gate cutset `cutGates` of size `≤ 2 * r * s / m` whose uncut
terminal cones `b2StopCone` all have size `≤ 2 ^ (2 ^ (m - r) - 1)`. -/
private theorem exists_b2_depth_cut (C : B2Circuit) (hWF : C.WellFormed)
    {m r : Nat} (hm : 1 ≤ m) (hr : r ≤ m) (hdepth : b2CircuitDepth C < 2 ^ m) :
    ∃ cutGates : Finset (Fin C.gates.length),
      cutGates.card ≤ 2 * r * C.gates.length / m ∧
      ∀ u : Nat, u < C.varCount + C.gates.length →
        (b2StopCone C cutGates u).card ≤ 2 ^ (2 ^ (m - r) - 1) := by
  classical
  let n := C.varCount
  let s := C.gates.length
  let lhsBucket : Fin s → Nat := fun i =>
    msbDiff (b2WireDepth C C.gates[i.val].lhs) (b2WireDepth C (n + i.val)) m
  let rhsBucket : Fin s → Nat := fun i =>
    msbDiff (b2WireDepth C C.gates[i.val].rhs) (b2WireDepth C (n + i.val)) m
  let w : Nat → Nat := fun b =>
    (Finset.univ.filter fun i : Fin s => lhsBucket i = b).card +
    (Finset.univ.filter fun i : Fin s => rhsBucket i = b).card
  have hsum_w : (∑ b ∈ Finset.range m, w b) = 2 * s := by
    have hL : (∑ b ∈ Finset.range m,
        (Finset.univ.filter fun i : Fin s => lhsBucket i = b).card) = s := by
      rw [← Finset.card_biUnion]
      · have huniv : (Finset.range m).biUnion
            (fun b => Finset.univ.filter fun i : Fin s => lhsBucket i = b) = Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          have hgt := (b2WireDepth_gate_gt hWF i).1
          have hlt := lt_of_le_of_lt
            (b2WireDepth_le_circuitDepth C (w := C.varCount + i.val) (by have := i.isLt; omega))
            hdepth
          exact ⟨lhsBucket i, (msbDiff_spec_of_lt hgt hlt).1, rfl⟩
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun i h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hR : (∑ b ∈ Finset.range m,
        (Finset.univ.filter fun i : Fin s => rhsBucket i = b).card) = s := by
      rw [← Finset.card_biUnion]
      · have huniv : (Finset.range m).biUnion
            (fun b => Finset.univ.filter fun i : Fin s => rhsBucket i = b) = Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          have hgt := (b2WireDepth_gate_gt hWF i).2
          have hlt := lt_of_le_of_lt
            (b2WireDepth_le_circuitDepth C (w := C.varCount + i.val) (by have := i.isLt; omega))
            hdepth
          exact ⟨rhsBucket i, (msbDiff_spec_of_lt hgt hlt).1, rfl⟩
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun i h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    dsimp only [w]
    rw [Finset.sum_add_distrib, hL, hR]
    omega
  obtain ⟨D, hD_sub, hD_card, _, hD_light⟩ := exists_light_bit_buckets m r hr w
  rw [hsum_w] at hD_light
  let cutGates : Finset (Fin s) :=
    Finset.univ.filter fun i : Fin s => lhsBucket i ∈ D ∨ rhsBucket i ∈ D
  have hcut_card : cutGates.card ≤ 2 * r * s / m := by
    have hsub : cutGates ⊆ D.biUnion (fun b =>
        (Finset.univ.filter fun i : Fin s => lhsBucket i = b) ∪
        (Finset.univ.filter fun i : Fin s => rhsBucket i = b)) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with hL | hR
      · exact Finset.mem_biUnion.mpr ⟨lhsBucket i, hL,
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨rhsBucket i, hR,
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
    have hle1 : cutGates.card ≤ ∑ b ∈ D, w b :=
      le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum fun b _ => Finset.card_union_le _ _))
    have hmul : m * cutGates.card ≤ 2 * r * s := by
      calc m * cutGates.card ≤ m * ∑ b ∈ D, w b := Nat.mul_le_mul_left m hle1
        _ ≤ r * (2 * s) := hD_light
        _ = 2 * r * s := by ring
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
  have hcut_spec : ∀ i : Fin s, i ∉ cutGates → lhsBucket i ∉ D ∧ rhsBucket i ∉ D := by
    intro i hi
    simp only [cutGates, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    exact hi
  have hSkeep_card : (Finset.range m \ D).card = m - r := by
    rw [Finset.card_sdiff_of_subset hD_sub, Finset.card_range, hD_card]
  refine ⟨cutGates, hcut_card, fun u hu => ?_⟩
  obtain ⟨vs, hne, hlen, _, hlt_vs, hch⟩ :=
    b2UncutHeight_witness_chain hWF hdepth D cutGates hcut_spec u hu
  have hvs_le : vs.length ≤ 2 ^ (m - r) := by
    have h := chain_len_le_pow_card m (m - r) (Finset.range m \ D) vs
      (by rw [hSkeep_card]) hne hlt_vs hch
    rwa [hSkeep_card] at h
  have hcard := (b2StopCone_card_le_pow_height C cutGates u).2
  exact le_trans hcard (Nat.pow_le_pow_right (by omega) (by omega))

/-- Input-variable dependencies extracted from a wire set `U ⊆ Nat` for `n` inputs. -/
private def b2CutSplitInput (n : Nat) (U : Finset Nat) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => v.val ∈ U

/-- Prior cut-gate dependencies `< k` extracted from a wire set `U ⊆ Nat`. -/
private def b2CutSplitGate (n s : Nat) (cutGates : Finset (Fin s)) (k : Nat)
    (U : Finset Nat) : Finset (Fin k) :=
  Finset.univ.filter fun t : Fin k =>
    if ht : t.val < cutGates.card then
      n + ((cutGates.orderIsoOfFin rfl ⟨t.val, ht⟩).1).val ∈ U
    else false

/-- Total split dependency count `(b2CutSplitInput n U).card + (b2CutSplitGate ... k U).card ≤ U.card`. -/
private theorem b2CutSplit_card (n s : Nat) (cutGates : Finset (Fin s))
    {k : Nat} (hk : k ≤ cutGates.card) (U : Finset Nat) :
    (b2CutSplitInput n U).card + (b2CutSplitGate n s cutGates k U).card ≤ U.card := by
  let c := cutGates.card
  let cutIso : Fin c ≃o cutGates := cutGates.orderIsoOfFin rfl
  let fIn : Fin n → Nat := Fin.val
  let fGt : Fin k → Nat := fun t => n + ((cutIso ⟨t.val, lt_of_lt_of_le t.isLt hk⟩).1).val
  have hinj1 : Function.Injective fIn := fun _ _ h => Fin.ext h
  have hinj2 : Function.Injective fGt := fun a b h => by
    dsimp only [fGt] at h
    have hv : ((cutIso ⟨a.val, lt_of_lt_of_le a.isLt hk⟩).1).val =
        ((cutIso ⟨b.val, lt_of_lt_of_le b.isLt hk⟩).1).val := by omega
    have hsub : cutIso ⟨a.val, lt_of_lt_of_le a.isLt hk⟩ =
        cutIso ⟨b.val, lt_of_lt_of_le b.isLt hk⟩ := Subtype.ext (Fin.ext hv)
    exact Fin.ext (congrArg (fun x : Fin c => x.val) (cutIso.injective hsub))
  have hdisj : Disjoint ((b2CutSplitInput n U).image fIn)
      ((b2CutSplitGate n s cutGates k U).image fGt) := by
    refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨t, _, hEq⟩ := Finset.mem_image.mp h2
    dsimp only [fIn, fGt] at hEq
    have := v.isLt; omega
  have hsubU : ((b2CutSplitInput n U).image fIn) ∪
      ((b2CutSplitGate n s cutGates k U).image fGt) ⊆ U := by
    intro w hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
      exact (Finset.mem_filter.mp hv).2
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
      have hm := (Finset.mem_filter.mp ht).2
      have htc : t.val < c := lt_of_lt_of_le t.isLt hk
      simpa [htc, fGt, cutIso, c] using hm
  rw [← Finset.card_image_of_injective _ hinj1, ← Finset.card_image_of_injective _ hinj2,
    ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsubU

/-- Reconstruct a full cut-gate assignment `Fin s → Bool` from the prefix `g : Fin k → Bool`. -/
private def b2CutLiftVals {s k : Nat} (cutGates : Finset (Fin s)) (g : Fin k → Bool)
    (j : Fin s) : Bool :=
  if hj : j ∈ cutGates then
    let t := (cutGates.orderIsoOfFin rfl).symm ⟨j, hj⟩
    if ht : t.val < k then g ⟨t.val, ht⟩ else false
  else false

/-- Terminal uncut cone of the output wire of `C` relative to `cutGates`. -/
private def b2CutOutCone (C : B2Circuit) (cutGates : Finset (Fin C.gates.length)) : Finset Nat :=
  match C.out with
  | .const _ => ∅
  | .wire idx _ => b2StopCone C cutGates idx

/-- Gate `k < cutGates.card + 1` of the Valiant-cut medium fan-in simulation of `C`. -/
private def b2CutBuildGate (C : B2Circuit) (hWF : C.WellFormed)
    (cutGates : Finset (Fin C.gates.length)) (k : Nat) (hk : k < cutGates.card + 1) :
    MedFanInGate C.varCount k :=
  let c := cutGates.card
  let cutIso : Fin c ≃o cutGates := cutGates.orderIsoOfFin rfl
  if hkc : k < c then
    let i : Fin C.gates.length := (cutIso ⟨k, hkc⟩).1
    let U : Finset Nat :=
      b2StopCone C cutGates C.gates[i.val].lhs ∪ b2StopCone C cutGates C.gates[i.val].rhs
    { inputVars := b2CutSplitInput C.varCount U
      gateDeps := b2CutSplitGate C.varCount C.gates.length cutGates k U
      fn := fun x g =>
        let cv := b2CutLiftVals cutGates g
        C.gates[i.val].op.eval
          (b2EvalFromCut C cutGates x cv C.gates[i.val].lhs)
          (b2EvalFromCut C cutGates x cv C.gates[i.val].rhs)
      dependsOnly := fun x x' g g' hx hg => by
        have hwf_i := hWF.2 i
        have hdep : ∀ u ∈ ({C.gates[i.val].lhs, C.gates[i.val].rhs} : Finset Nat),
            b2EvalFromCut C cutGates x (b2CutLiftVals cutGates g) u =
              b2EvalFromCut C cutGates x' (b2CutLiftVals cutGates g') u := by
          intro u hu
          have hu_lt : u < C.varCount + i.val := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> [exact hwf_i.1; exact hwf_i.2]
          have hsubU : b2StopCone C cutGates u ⊆ U := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.subset_union_left
            · exact Finset.subset_union_right
          refine b2EvalFromCut_dependsOnly C cutGates x x'
            (b2CutLiftVals cutGates g) (b2CutLiftVals cutGates g') u ?_ ?_
          · intro v hv
            exact hx v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubU hv⟩)
          · intro j hj hjm
            have hi_lt : i.val < C.gates.length := i.isLt
            have hle := (b2StopCone_mem_spec_wf hWF cutGates u (by omega)
              (C.varCount + j.val) hjm).1
            have hj_lt_i : j < i := Fin.lt_def.mpr (by omega)
            let t := cutIso.symm ⟨j, hj⟩
            have ht_lt_k : t.val < k := by
              have hlt : t < ⟨k, hkc⟩ := by
                have h1 : cutIso t = ⟨j, hj⟩ := cutIso.apply_symm_apply ⟨j, hj⟩
                have h2 : (cutIso t).1 < (cutIso ⟨k, hkc⟩).1 := by rw [h1]; exact hj_lt_i
                exact cutIso.lt_iff_lt.mp h2
              exact hlt
            dsimp only [b2CutLiftVals]
            rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true ht_lt_k),
              dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true ht_lt_k)]
            apply hg ⟨t.val, ht_lt_k⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have htc : t.val < c := t.isLt
            rw [dite_eq_left_of_eq_true (eq_true htc)]
            have hcut_eq : (cutIso ⟨t.val, htc⟩).1 = j := by
              have : (⟨t.val, htc⟩ : Fin c) = t := Fin.ext rfl
              rw [this, cutIso.apply_symm_apply]
            rw [hcut_eq]
            exact hsubU hjm
        dsimp only
        rw [hdep _ (by simp), hdep _ (by simp)] }
  else
    { inputVars := b2CutSplitInput C.varCount (b2CutOutCone C cutGates)
      gateDeps := b2CutSplitGate C.varCount C.gates.length cutGates k (b2CutOutCone C cutGates)
      fn := fun x g =>
        match C.out with
        | .const b => b
        | .wire idx neg => xor (b2EvalFromCut C cutGates x (b2CutLiftVals cutGates g) idx) neg
      dependsOnly := fun x x' g g' hx hg => by
        have hk_eq : k = c := by omega
        cases hout : C.out with
        | const b => rfl
        | wire idx neg =>
            dsimp only
            congr 1
            have hcone_eq : b2CutOutCone C cutGates = b2StopCone C cutGates idx := by
              dsimp only [b2CutOutCone]; rw [hout]
            refine b2EvalFromCut_dependsOnly C cutGates x x'
              (b2CutLiftVals cutGates g) (b2CutLiftVals cutGates g') idx ?_ ?_
            · intro v hv
              exact hx v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcone_eq]; exact hv⟩)
            · intro j hj hjm
              let t := cutIso.symm ⟨j, hj⟩
              have ht_lt_k : t.val < k := by rw [hk_eq]; exact t.isLt
              dsimp only [b2CutLiftVals]
              rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true ht_lt_k),
                dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true ht_lt_k)]
              apply hg ⟨t.val, ht_lt_k⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have htc : t.val < c := t.isLt
              rw [dite_eq_left_of_eq_true (eq_true htc)]
              have hcut_eq : (cutIso ⟨t.val, htc⟩).1 = j := by
                have : (⟨t.val, htc⟩ : Fin c) = t := Fin.ext rfl
                rw [this, cutIso.apply_symm_apply]
              rw [hcut_eq, hcone_eq]
              exact hjm }

/-- Medium fan-in simulation of a `WellFormed` `B2Circuit` relative to a gate cutset `cutGates`. -/
private def b2CutMedCircuit (C : B2Circuit) (hWF : C.WellFormed)
    (cutGates : Finset (Fin C.gates.length)) : MedFanInCircuit C.varCount where
  size := cutGates.card + 1
  gates := fun k => b2CutBuildGate C hWF cutGates k.val k.isLt
  out := .inr ⟨cutGates.card, Nat.lt_succ_self cutGates.card⟩

/-- Fan-in bound for `b2CutMedCircuit`: if every wire has `b2StopCone` size `≤ B`, then every gate
of `b2CutMedCircuit C hWF cutGates` has total fan-in `≤ 2 * B`. -/
private theorem b2CutMedCircuit_fanIn (C : B2Circuit) (hWF : C.WellFormed)
    (cutGates : Finset (Fin C.gates.length)) {B : Nat}
    (hcone_ub : ∀ u : Nat, u < C.varCount + C.gates.length → (b2StopCone C cutGates u).card ≤ B) :
    (b2CutMedCircuit C hWF cutGates).HasFanIn (2 * B) := by
  intro k
  let c := cutGates.card
  let cutIso : Fin c ≃o cutGates := cutGates.orderIsoOfFin rfl
  dsimp only [b2CutMedCircuit, b2CutBuildGate]
  by_cases hkc : k.val < c
  · rw [dite_eq_left_of_eq_true (eq_true hkc)]
    dsimp only
    let i := (cutIso ⟨k.val, hkc⟩).1
    have hwf_i := hWF.2 i
    have hi_lt : i.val < C.gates.length := i.isLt
    have hU := b2CutSplit_card C.varCount C.gates.length cutGates (Nat.le_of_lt hkc)
      (b2StopCone C cutGates C.gates[i.val].lhs ∪ b2StopCone C cutGates C.gates[i.val].rhs)
    have hL := hcone_ub C.gates[i.val].lhs (by omega)
    have hR := hcone_ub C.gates[i.val].rhs (by omega)
    calc (b2CutSplitInput C.varCount _).card +
            (b2CutSplitGate C.varCount C.gates.length cutGates k.val _).card
        ≤ (b2StopCone C cutGates C.gates[i.val].lhs ∪
            b2StopCone C cutGates C.gates[i.val].rhs).card := hU
      _ ≤ (b2StopCone C cutGates C.gates[i.val].lhs).card +
            (b2StopCone C cutGates C.gates[i.val].rhs).card := Finset.card_union_le _ _
      _ ≤ B + B := Nat.add_le_add hL hR
      _ = 2 * B := by omega
  · rw [dite_eq_right_of_eq_false (eq_false hkc)]
    dsimp only
    have hk_lt : k.val < c + 1 := k.isLt
    have hU := b2CutSplit_card C.varCount C.gates.length cutGates (k := k.val) (by omega)
      (b2CutOutCone C cutGates)
    have hout_le : (b2CutOutCone C cutGates).card ≤ 2 * B := by
      dsimp only [b2CutOutCone]
      cases hout : C.out with
      | const _ => simp
      | wire idx neg =>
          have hv := hWF.1
          rw [hout] at hv
          have hidx_lt : idx < C.varCount + C.gates.length := by simpa [B2Out.valid] using hv
          have h1 := hcone_ub idx hidx_lt
          dsimp only; omega
    exact le_trans hU hout_le

/-- Exact functional equivalence `(b2CutMedCircuit C hWF cutGates).eval x = C.eval (wordOfFun _ x)`. -/
private theorem b2CutMedCircuit_eval (C : B2Circuit) (hWF : C.WellFormed)
    (cutGates : Finset (Fin C.gates.length)) (x : Fin C.varCount → Bool) :
    (b2CutMedCircuit C hWF cutGates).eval x = C.eval (wordOfFun C.varCount x) := by
  let c := cutGates.card
  let cutIso : Fin c ≃o cutGates := cutGates.orderIsoOfFin rfl
  let M := b2CutMedCircuit C hWF cutGates
  have hM_gate_lt : ∀ (t : Nat) (ht : t < c),
      (M.gates ⟨t, Nat.lt_succ_of_lt ht⟩).fn = fun x g =>
        let i := (cutIso ⟨t, ht⟩).1
        C.gates[i.val].op.eval
          (b2EvalFromCut C cutGates x (b2CutLiftVals cutGates g) C.gates[i.val].lhs)
          (b2EvalFromCut C cutGates x (b2CutLiftVals cutGates g) C.gates[i.val].rhs) := by
    intro t ht
    dsimp only [M, b2CutMedCircuit, b2CutBuildGate]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
  have hM_gate_out :
      (M.gates ⟨c, Nat.lt_succ_self c⟩).fn = fun x g =>
        match C.out with
        | .const b => b
        | .wire idx neg => xor (b2EvalFromCut C cutGates x (b2CutLiftVals cutGates g) idx) neg := by
    dsimp only [M, b2CutMedCircuit, b2CutBuildGate]
    rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl c))]
  have hcut_eval : ∀ (t : Nat) (ht : t < c),
      M.evalGate x ⟨t, Nat.lt_succ_of_lt ht⟩ =
        b2ActualWire C x (C.varCount + ((cutIso ⟨t, ht⟩).1).val) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      rw [M.evalGate_eq, hM_gate_lt t ht]
      dsimp only
      let i := (cutIso ⟨t, ht⟩).1
      have hwf_i := hWF.2 i
      have hi_lt : i.val < C.gates.length := i.isLt
      let cvG := b2CutLiftVals cutGates
        (fun j : Fin t => M.evalGate x ⟨j.val, lt_trans j.isLt (Nat.lt_succ_of_lt ht)⟩)
      let cvAct := fun j : Fin C.gates.length => b2ActualWire C x (C.varCount + j.val)
      have hmatch : ∀ u : Nat, u < C.varCount + i.val →
          b2EvalFromCut C cutGates x cvG u = b2ActualWire C x u := by
        intro u hu
        rw [← b2EvalFromCut_eq_actual hWF cutGates x u (by omega)]
        refine b2EvalFromCut_dependsOnly C cutGates x x cvG cvAct u (fun _ _ => rfl) ?_
        intro j hj hjm
        have hle := (b2StopCone_mem_spec_wf hWF cutGates u (by omega) (C.varCount + j.val) hjm).1
        have hj_lt_i : j < i := Fin.lt_def.mpr (by omega)
        let rIdx := cutIso.symm ⟨j, hj⟩
        have hr_lt_t : rIdx.val < t := by
          have hlt : rIdx < ⟨t, ht⟩ := by
            have h1 : cutIso rIdx = ⟨j, hj⟩ := cutIso.apply_symm_apply ⟨j, hj⟩
            have h2 : (cutIso rIdx).1 < (cutIso ⟨t, ht⟩).1 := by rw [h1]; exact hj_lt_i
            exact cutIso.lt_iff_lt.mp h2
          exact hlt
        dsimp only [cvG, b2CutLiftVals, cvAct]
        rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hr_lt_t)]
        rw [ih rIdx.val hr_lt_t (lt_trans hr_lt_t ht)]
        have hcut_eq : (cutIso ⟨rIdx.val, lt_trans hr_lt_t ht⟩).1 = j := by
          have : (⟨rIdx.val, lt_trans hr_lt_t ht⟩ : Fin c) = rIdx := Fin.ext rfl
          rw [this, cutIso.apply_symm_apply]
        rw [hcut_eq]
      rw [hmatch C.gates[i.val].lhs hwf_i.1, hmatch C.gates[i.val].rhs hwf_i.2]
      exact (b2ActualWire_gate_eq hWF x i).symm
  have hM_out : M.eval x = match C.out with
      | .const b => b
      | .wire idx neg => xor (b2EvalFromCut C cutGates x
          (b2CutLiftVals cutGates
            (fun j : Fin c => M.evalGate x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) idx) neg := by
    change M.evalGate x ⟨c, Nat.lt_succ_self c⟩ = _
    rw [M.evalGate_eq, hM_gate_out]
  have hC_out : C.eval (wordOfFun C.varCount x) =
      B2Out.eval (evalB2Gates C.gates (wordOfFun C.varCount x)) C.out := by
    unfold B2Circuit.eval
    rw [padInput_eq_self (wordOfFun_length C.varCount x)]
  rw [hM_out, hC_out]
  have hval_wire : ∀ (idx : Nat) (hidx_lt : idx < C.varCount + C.gates.length),
      b2EvalFromCut C cutGates x
        (b2CutLiftVals cutGates
          (fun j : Fin c => M.evalGate x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) idx =
        b2ActualWire C x idx := by
    intro idx hidx_lt
    rw [← b2EvalFromCut_eq_actual hWF cutGates x idx hidx_lt]
    refine b2EvalFromCut_dependsOnly C cutGates x x _ _ idx (fun _ _ => rfl) ?_
    intro j hj _
    let rIdx := cutIso.symm ⟨j, hj⟩
    dsimp only [b2CutLiftVals]
    rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true rIdx.isLt)]
    rw [hcut_eval rIdx.val rIdx.isLt]
    have hcut_eq : (cutIso ⟨rIdx.val, rIdx.isLt⟩).1 = j := by
      have : (⟨rIdx.val, rIdx.isLt⟩ : Fin c) = rIdx := Fin.ext rfl
      rw [this, cutIso.apply_symm_apply]
    rw [hcut_eq]
  have hmatch_out : ∀ o : B2Out, o.valid (C.varCount + C.gates.length) →
      (match o with
        | .const b => b
        | .wire idx neg => xor (b2EvalFromCut C cutGates x
            (b2CutLiftVals cutGates
              (fun j : Fin c => M.evalGate x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) idx) neg) =
        B2Out.eval (evalB2Gates C.gates (wordOfFun C.varCount x)) o := by
    intro o ho
    cases o with
    | const b => rfl
    | wire idx neg =>
        dsimp only [B2Out.eval]
        congr 1
        have hidx_lt : idx < C.varCount + C.gates.length := by simpa [B2Out.valid] using ho
        exact hval_wire idx hidx_lt
  exact hmatch_out C.out hWF.1

/-- **`Proposition 7` (Valiant '77 Depth-Reduction Bridge, HR '15 §4.1, p. 388):**
Every well-formed `B2Circuit` `C` on `n = C.varCount` inputs of size `s = C.gates.length` and
DAG depth `b2CircuitDepth C < 2 ^ m` (`m ≥ 1`), for any bucket cut parameter `r ≤ m`, is computed
by an explicit `MedFanInCircuit n` of:
- total fan-in `≤ 2 ^ (2 ^ (m - r))`, and
- total gate count `≤ 2 * r * s / m + 1`. -/
theorem hr15_prop7_valiant_b2_depth_bridge (C : B2Circuit) (hWF : C.WellFormed)
    {m r : Nat} (hm : 1 ≤ m) (hr : r ≤ m) (hdepth : b2CircuitDepth C < 2 ^ m) :
    ∃ M : MedFanInCircuit C.varCount,
      M.HasFanIn (2 ^ (2 ^ (m - r))) ∧
      M.size ≤ 2 * r * C.size / m + 1 ∧
      ∀ x : Fin C.varCount → Bool, M.eval x = C.eval (wordOfFun C.varCount x) := by
  obtain ⟨cutGates, hcut_card, hcone_ub⟩ := exists_b2_depth_cut C hWF hm hr hdepth
  have hpow_eq : 2 * 2 ^ (2 ^ (m - r) - 1) = 2 ^ (2 ^ (m - r)) := by
    have hpos : 1 ≤ 2 ^ (m - r) := Nat.one_le_two_pow
    have hsub : 2 ^ (m - r) = (2 ^ (m - r) - 1) + 1 := by omega
    conv_rhs => rw [hsub, pow_succ, Nat.mul_comm]
  refine ⟨b2CutMedCircuit C hWF cutGates, ?_, ?_, fun x => b2CutMedCircuit_eval C hWF cutGates x⟩
  · rw [← hpow_eq]
    exact b2CutMedCircuit_fanIn C hWF cutGates hcone_ub
  · exact Nat.add_le_add_right hcut_card 1

/-- **Linear-Size Logarithmic-Depth Corollary of `Proposition 7` (HR '15 §4.1, p. 388):**
For any linear-size (`C.size ≤ c_s * n`), logarithmic-depth (`b2CircuitDepth C ≤ c_d * Nat.log 2 n`)
`B2Circuit` and any target `0 < ε < 1`, once `m = Nat.log 2 (b2CircuitDepth C) + 1 ≥ r` where
`2 ^ (m - r) ≤ Nat.floor (ε * (Nat.log 2 n : ℝ))`, `C` is computed by a `MedFanInCircuit n` of
fan-in `≤ ⌊n ^ ε⌋` and size `≤ 2 * r * c_s * n / m + 1` (`O(n log(1 / ε) / log log n)`). -/
theorem hr15_prop7_linear_log_depth_corollary (C : B2Circuit) (hWF : C.WellFormed)
    {c_s m r : Nat} {ε : ℝ} (hε0 : 0 < ε) (hn1 : 1 ≤ C.varCount)
    (hm : 1 ≤ m) (hr : r ≤ m) (hdepth : b2CircuitDepth C < 2 ^ m)
    (hsize : C.size ≤ c_s * C.varCount)
    (hfan_exp : (2 ^ (m - r) : ℝ) ≤ ε * (Nat.log 2 C.varCount : ℝ)) :
    ∃ M : MedFanInCircuit C.varCount,
      M.HasFanIn (Nat.floor ((C.varCount : ℝ) ^ ε)) ∧
      M.size ≤ 2 * r * (c_s * C.varCount) / m + 1 ∧
      ∀ x : Fin C.varCount → Bool, M.eval x = C.eval (wordOfFun C.varCount x) := by
  obtain ⟨M, hMfan, hMsz, hMev⟩ := hr15_prop7_valiant_b2_depth_bridge C hWF hm hr hdepth
  have h2pow_le : 2 ^ (2 ^ (m - r)) ≤ Nat.floor ((C.varCount : ℝ) ^ ε) := by
    refine Nat.le_floor ?_
    have h2L : (2 : ℝ) ^ (Nat.log 2 C.varCount) ≤ (C.varCount : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hpow_r : ((2 ^ (2 ^ (m - r)) : Nat) : ℝ) = (2 : ℝ) ^ ((2 ^ (m - r) : Nat) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    rw [hpow_r]
    calc (2 : ℝ) ^ ((2 ^ (m - r) : Nat) : ℝ)
        ≤ (2 : ℝ) ^ (ε * (Nat.log 2 C.varCount : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hfan_exp)
      _ = ((2 : ℝ) ^ (Nat.log 2 C.varCount : ℝ)) ^ ε := by
          rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ = ((2 : ℝ) ^ (Nat.log 2 C.varCount)) ^ ε := by rw [Real.rpow_natCast]
      _ ≤ (C.varCount : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h2L hε0.le
  refine ⟨M, fun i => le_trans (hMfan i) h2pow_le, ?_, hMev⟩
  have hmul : 2 * r * C.size ≤ 2 * r * (c_s * C.varCount) := Nat.mul_le_mul_left _ hsize
  exact le_trans hMsz (Nat.add_le_add_right (Nat.div_le_div_right hmul) 1)

/-! ### `Proposition 8`: Oblivious Branching Program Bridge (`ObliviousBP n S 1`) -/

/-- Lift a single-bit input `x : Fin n → Bool` to the `1`-bit-per-block input `Fin n → Fin 1 → Bool`
consumed by `BNS92GIPLowerBoundAndBranchingTradeoffCore.ObliviousBP n S 1`. -/
def liftBitInput {n : Nat} (x : Fin n → Bool) : Fin n → Fin 1 → Bool :=
  fun i _ => x i

/-- Input variables read by a step segment `seg` of an `ObliviousBP n S 1`. -/
def bpSegmentVars {n S : Nat}
    (seg : List (Fin n × (Fin (2 ^ S) → (Fin 1 → Bool) → Fin (2 ^ S)))) : Finset (Fin n) :=
  (seg.map Prod.fst).toFinset

/-- Cardinality of `bpSegmentVars seg` is at most `seg.length`. -/
theorem bpSegmentVars_card_le {n S : Nat}
    (seg : List (Fin n × (Fin (2 ^ S) → (Fin 1 → Bool) → Fin (2 ^ S)))) :
    (bpSegmentVars seg).card ≤ seg.length := by
  unfold bpSegmentVars
  exact le_trans (List.toFinset_card_le _) (by rw [List.length_map])

/-- `ObliviousBP.runSteps st seg (liftBitInput x)` depends only on `x` restricted to `bpSegmentVars seg`. -/
theorem bpRunSteps_dependsOnly {n S : Nat} (st : Fin (2 ^ S))
    (seg : List (Fin n × (Fin (2 ^ S) → (Fin 1 → Bool) → Fin (2 ^ S))))
    {x x' : Fin n → Bool} (hx : ∀ v ∈ bpSegmentVars seg, x v = x' v) :
    ObliviousBP.runSteps st seg (liftBitInput x) = ObliviousBP.runSteps st seg (liftBitInput x') := by
  induction seg generalizing st with
  | nil => rfl
  | cons a rest ih =>
      simp only [ObliviousBP.runSteps, List.foldl_cons]
      have ha_mem : a.1 ∈ bpSegmentVars (a :: rest) := by
        simp [bpSegmentVars]
      have hax : liftBitInput x a.1 = liftBitInput x' a.1 := by
        funext _; exact hx a.1 ha_mem
      rw [hax]
      apply ih
      intro v hv
      apply hx v
      simp only [bpSegmentVars, List.map_cons, List.toFinset_cons, Finset.mem_insert]
      exact Or.inr hv

/-- Helper: folding `runSteps` across a list of chunks agrees with `runSteps` on `chunks.flatten`. -/
private theorem bpRunSteps_flatten {n S : Nat} :
    ∀ (chunks : List (List (Fin n × (Fin (2 ^ S) → (Fin 1 → Bool) → Fin (2 ^ S)))))
      (st : Fin (2 ^ S)) (X : Fin n → Fin 1 → Bool),
      chunks.foldl (fun s seg => ObliviousBP.runSteps s seg X) st =
        ObliviousBP.runSteps st chunks.flatten X
  | [], _, _ => rfl
  | seg :: rest, st, X => by
      simp only [List.foldl_cons, List.flatten_cons, ObliviousBP.runSteps_append]
      exact bpRunSteps_flatten rest (ObliviousBP.runSteps st seg X) X

/-- **`Proposition 8` (Oblivious Branching Program Bridge, HR '15 §4.2, p. 389):**
Any oblivious branching program `bp : ObliviousBP n S 1` of length `ℓ = bp.steps.length` and
space `S` (width `2 ^ S`), for any chunk length `c ≥ 1`, is computed by an explicit
`MedFanInCircuit n` of:
- total fan-in `≤ c + S`, and
- gate count `≤ ((ℓ + c - 1) / c) * S` when `1 ≤ S` (and `≤ 1` when `S = 0`, `= 0` when `ℓ = 0`). -/
theorem hr15_prop8_oblivious_bp_bridge {n S c : Nat} (hc : 1 ≤ c) (bp : ObliviousBP n S 1) :
    ∃ M : MedFanInCircuit n,
      M.HasFanIn (c + S) ∧
      (if bp.steps.length = 0 then M.size = 0
       else M.size ≤ (((bp.steps.length + c - 1) / c) - 1) * S + 1) ∧
      (1 ≤ S → M.size ≤ ((bp.steps.length + c - 1) / c) * S) ∧
      ∀ x : Fin n → Bool, M.eval x = bp.eval (liftBitInput x) := by
  classical
  let chunks := chunkList c hc bp.steps
  have hflat : chunks.flatten = bp.steps := flatten_chunkList c hc bp.steps
  have hlen_each : ∀ seg ∈ chunks, seg.length ≤ c := mem_chunkList_length_le c hc bp.steps
  have hchunks_len : chunks.length ≤ (bp.steps.length + c - 1) / c := chunkList_length_le c hc bp.steps
  by_cases h0 : chunks.length = 0
  · have hsteps_nil : bp.steps = [] := by
      have hcnil : chunks = [] := List.eq_nil_of_length_eq_zero h0
      rw [← hflat, hcnil]; rfl
    let M : MedFanInCircuit n := { size := 0, gates := fun i => Fin.elim0 i, out := .inl (bp.accept bp.start) }
    refine ⟨M, fun i => Fin.elim0 i, ?_, fun _ => Nat.zero_le _, fun x => ?_⟩
    · simp [hsteps_nil, M]
    · simp [M, MedFanInCircuit.eval, ObliviousBP.eval, ObliviousBP.runSteps, hsteps_nil]
  · have ht_pos : 1 ≤ chunks.length := by omega
    have hsteps_ne : bp.steps.length ≠ 0 := by
      intro hz
      have hnil : bp.steps = [] := List.eq_nil_of_length_eq_zero hz
      have : chunks = [] := by simp [chunks, hnil, chunkList]
      exact h0 (by simp [this])
    set t := chunks.length
    -- State decoded from the `S` gate wires of chunk `q - 1` (`Fin ((q - 1) * S .. q * S)`).
    let prevGateSet : (q : Nat) → (k : Nat) → Finset (Fin k) := fun q k =>
      if q = 0 then ∅
      else Finset.univ.filter fun j : Fin k => (q - 1) * S ≤ j.val ∧ j.val < q * S
    have hprev_card : ∀ q k : Nat, (prevGateSet q k).card ≤ S := by
      intro q k
      dsimp only [prevGateSet]
      split_ifs with hq
      · simp
      · have hsub : (Finset.univ.filter fun j : Fin k => (q - 1) * S ≤ j.val ∧ j.val < q * S).image
            (fun j : Fin k => j.val - (q - 1) * S) ⊆ Finset.range S := by
          intro a ha
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
          have hcond := (Finset.mem_filter.mp hj).2
          have hq_eq : q * S = (q - 1) * S + S := by
            have : q = (q - 1) + 1 := by omega
            conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
          exact Finset.mem_range.mpr (by omega)
        have hinj : Set.InjOn (fun j : Fin k => j.val - (q - 1) * S)
            (Finset.univ.filter fun j : Fin k => (q - 1) * S ≤ j.val ∧ j.val < q * S : Set (Fin k)) := by
          intro j₁ h1 j₂ h2 heq
          dsimp only at heq
          have c1 := (Finset.mem_filter.mp h1).2
          have c2 := (Finset.mem_filter.mp h2).2
          exact Fin.ext (by omega)
        calc (Finset.univ.filter fun j : Fin k => (q - 1) * S ≤ j.val ∧ j.val < q * S).card
            = ((Finset.univ.filter fun j : Fin k => (q - 1) * S ≤ j.val ∧ j.val < q * S).image
                (fun j : Fin k => j.val - (q - 1) * S)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range S).card := Finset.card_le_card hsub
          _ = S := Finset.card_range S
    let readPrevState : (q : Nat) → {k : Nat} → (Fin k → Bool) → Fin (2 ^ S) := fun q {k} g =>
      if hq : q = 0 then bp.start
      else
        let bits : Fin S → Bool := fun b =>
          if hb : (q - 1) * S + b.val < k then g ⟨(q - 1) * S + b.val, hb⟩ else false
        ⟨bitsToNat bits, bitsToNat_lt bits⟩
    have hread_dep : ∀ (q k : Nat) (g g' : Fin k → Bool),
        (∀ j ∈ prevGateSet q k, g j = g' j) → readPrevState q g = readPrevState q g' := by
      intro q k g g' hg
      dsimp only [readPrevState]
      by_cases hq : q = 0
      · rw [dite_eq_left_of_eq_true (eq_true hq), dite_eq_left_of_eq_true (eq_true hq)]
      · rw [dite_eq_right_of_eq_false (eq_false hq), dite_eq_right_of_eq_false (eq_false hq)]
        apply Fin.ext
        dsimp only
        congr 1
        funext b
        by_cases hb : (q - 1) * S + b.val < k
        · rw [dite_eq_left_of_eq_true (eq_true hb), dite_eq_left_of_eq_true (eq_true hb)]
          apply hg ⟨(q - 1) * S + b.val, hb⟩
          dsimp only [prevGateSet]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
          have hq_eq : q * S = (q - 1) * S + S := by
            have : q = (q - 1) + 1 := by omega
            conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · dsimp only; omega
          · dsimp only; have := b.isLt; omega
        · rw [dite_eq_right_of_eq_false (eq_false hb), dite_eq_right_of_eq_false (eq_false hb)]
    -- Build `(t - 1) * S + 1` gates: `(t - 1)` blocks of `S` state-bit gates + `1` output gate.
    let totalGates := (t - 1) * S + 1
    let buildGate : (k : Nat) → k < totalGates → MedFanInGate n k := fun k hk =>
      if hlt : k < (t - 1) * S then
        have hSpos : 0 < S := by
          by_contra h0S; push Not at h0S
          have : S = 0 := by omega
          rw [this, Nat.mul_zero] at hlt; omega
        let q := k / S
        let b := k % S
        have hq_lt : q < t := by
          have : q < t - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          omega
        let seg := chunks[q]
        { inputVars := bpSegmentVars seg
          gateDeps := prevGateSet q k
          fn := fun x g =>
            let st := readPrevState q g
            let nextSt := ObliviousBP.runSteps st seg (liftBitInput x)
            natToBits S nextSt.val ⟨b, Nat.mod_lt k hSpos⟩
          dependsOnly := fun x x' g g' hx hg => by
            dsimp only
            rw [hread_dep q k g g' hg, bpRunSteps_dependsOnly _ seg hx] }
      else
        let q := t - 1
        let seg := chunks[q]'(by omega)
        { inputVars := bpSegmentVars seg
          gateDeps := prevGateSet q k
          fn := fun x g =>
            let st := readPrevState q g
            bp.accept (ObliviousBP.runSteps st seg (liftBitInput x))
          dependsOnly := fun x x' g g' hx hg => by
            dsimp only
            rw [hread_dep q k g g' hg, bpRunSteps_dependsOnly _ seg hx] }
    let M : MedFanInCircuit n := {
      size := totalGates
      gates := fun k => buildGate k.val k.isLt
      out := .inr ⟨(t - 1) * S, Nat.lt_succ_self _⟩
    }
    have hM_fan : M.HasFanIn (c + S) := by
      intro k
      dsimp only [M, buildGate]
      split_ifs with hlt
      · have hSpos : 0 < S := by
          by_contra h0S; push Not at h0S
          have : S = 0 := by omega
          rw [this, Nat.mul_zero] at hlt; omega
        have hq_lt : k.val / S < t := by
          have : k.val / S < t - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          omega
        have hseg_mem : chunks[k.val / S] ∈ chunks := List.getElem_mem hq_lt
        have h1 : (bpSegmentVars chunks[k.val / S]).card ≤ c :=
          le_trans (bpSegmentVars_card_le _) (hlen_each _ hseg_mem)
        have h2 : (prevGateSet (k.val / S) k.val).card ≤ S := hprev_card _ _
        exact Nat.add_le_add h1 h2
      · have hseg_mem : chunks[t - 1]'(by omega) ∈ chunks := List.getElem_mem (by omega)
        have h1 : (bpSegmentVars (chunks[t - 1]'(by omega))).card ≤ c :=
          le_trans (bpSegmentVars_card_le _) (hlen_each _ hseg_mem)
        have h2 : (prevGateSet (t - 1) k.val).card ≤ S := hprev_card _ _
        exact Nat.add_le_add h1 h2
    have hM_sz1 : if bp.steps.length = 0 then M.size = 0
        else M.size ≤ (((bp.steps.length + c - 1) / c) - 1) * S + 1 := by
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsteps_ne)]
      dsimp only [M, totalGates]
      have hsub : t - 1 ≤ (bp.steps.length + c - 1) / c - 1 := Nat.sub_le_sub_right hchunks_len 1
      exact Nat.add_le_add_right (Nat.mul_le_mul_right S hsub) 1
    have hM_sz2 : 1 ≤ S → M.size ≤ ((bp.steps.length + c - 1) / c) * S := by
      intro hS1
      dsimp only [M, totalGates]
      have h1 : (t - 1) * S + 1 ≤ t * S := by
        have hteq : t * S = (t - 1) * S + S := by
          have : t = (t - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
        omega
      exact le_trans h1 (Nat.mul_le_mul_right S hchunks_len)
    refine ⟨M, hM_fan, hM_sz1, hM_sz2, fun x => ?_⟩
    -- Prove by induction on `q ≤ t - 1` that gates `[q * S, (q + 1) * S)` encode `stateAfter (q + 1)`.
    let stateAfter : Nat → Fin (2 ^ S) := fun q =>
      (chunks.take q).foldl (fun st seg => ObliviousBP.runSteps st seg (liftBitInput x)) bp.start
    have hstate_step : ∀ (q : Nat) (hq : q < t),
        stateAfter (q + 1) = ObliviousBP.runSteps (stateAfter q) chunks[q] (liftBitInput x) := by
      intro q hq
      dsimp only [stateAfter]
      rw [List.take_add_one, List.getElem?_eq_getElem hq, Option.toList_some, List.foldl_append]
      rfl
    have hgate_bits : ∀ (q : Nat) (hq : q < t - 1) (b : Fin S),
        M.evalGate x ⟨q * S + b.val, by
          have hq1 : q + 1 ≤ t - 1 := hq
          have h1 : q * S + b.val < (q + 1) * S := by rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (q + 1) * S ≤ (t - 1) * S := Nat.mul_le_mul_right S hq1
          dsimp only [M, totalGates]; omega⟩ =
          natToBits S (stateAfter (q + 1)).val b := by
      intro q
      induction q with
      | zero =>
          intro hq b
          rw [M.evalGate_eq]
          dsimp only [M, buildGate]
          have hSpos : 0 < S := lt_of_le_of_lt (Nat.zero_le _) b.isLt
          have hlt : 0 * S + b.val < (t - 1) * S := by
            have : 1 * S ≤ (t - 1) * S := Nat.mul_le_mul_right S (by omega)
            omega
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          dsimp only
          have hdiv : (0 * S + b.val) / S = 0 := by simp [Nat.div_eq_of_lt b.isLt]
          have hmod : (0 * S + b.val) % S = b.val := by simp [Nat.mod_eq_of_lt b.isLt]
          have hread0 : readPrevState ((0 * S + b.val) / S)
              (fun j : Fin (0 * S + b.val) =>
                M.evalGate x ⟨j.val, lt_trans j.isLt (Nat.lt_succ_of_lt hlt)⟩) = bp.start := by
            dsimp only [readPrevState]
            rw [dite_eq_left_of_eq_true (eq_true hdiv)]
          rw [hread0]
          have hst1 : stateAfter 1 = ObliviousBP.runSteps bp.start (chunks[0]'(by omega)) (liftBitInput x) :=
            hstate_step 0 (by omega)
          have hseg_eq : chunks[(0 * S + b.val) / S]'(by omega) = chunks[0]'(by omega) := by
            simp only [hdiv]
          rw [hseg_eq, ← hst1]
          congr 1
          exact Fin.ext hmod
      | succ q ih =>
          intro hq b
          rw [M.evalGate_eq]
          dsimp only [M, buildGate]
          have hSpos : 0 < S := lt_of_le_of_lt (Nat.zero_le _) b.isLt
          have hlt : (q + 1) * S + b.val < (t - 1) * S := by
            have h1 : (q + 1) * S + b.val < (q + 2) * S := by
              have hq2 : q + 2 = (q + 1) + 1 := by omega
              conv_rhs => rw [hq2, Nat.add_mul, Nat.one_mul]
              have := b.isLt; omega
            have h2 : (q + 2) * S ≤ (t - 1) * S := Nat.mul_le_mul_right S (by omega)
            omega
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          dsimp only
          have hdiv : ((q + 1) * S + b.val) / S = q + 1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hSpos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
          have hmod : ((q + 1) * S + b.val) % S = b.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
          have hread : readPrevState (((q + 1) * S + b.val) / S)
              (fun j : Fin ((q + 1) * S + b.val) =>
                M.evalGate x ⟨j.val, lt_trans j.isLt (Nat.lt_succ_of_lt hlt)⟩) =
              stateAfter (q + 1) := by
            dsimp only [readPrevState]
            have hne : ((q + 1) * S + b.val) / S ≠ 0 := by rw [hdiv]; omega
            rw [dite_eq_right_of_eq_false (eq_false hne)]
            apply Fin.ext
            have hbits : (fun b' : Fin S =>
                if hb : ((((q + 1) * S + b.val) / S - 1) * S + b'.val) < (q + 1) * S + b.val then
                  M.evalGate x ⟨(((q + 1) * S + b.val) / S - 1) * S + b'.val,
                    lt_trans hb (Nat.lt_succ_of_lt hlt)⟩
                else false) = natToBits S (stateAfter (q + 1)).val := by
              funext b'
              have hidx_eq : (((q + 1) * S + b.val) / S - 1) * S + b'.val = q * S + b'.val := by
                rw [hdiv]; simp
              have hlt' : (((q + 1) * S + b.val) / S - 1) * S + b'.val < (q + 1) * S + b.val := by
                rw [hidx_eq, Nat.add_mul, Nat.one_mul]; omega
              rw [dite_eq_left_of_eq_true (eq_true hlt')]
              have hfin : (⟨(((q + 1) * S + b.val) / S - 1) * S + b'.val,
                  lt_trans hlt' (Nat.lt_succ_of_lt hlt)⟩ : Fin totalGates) =
                  ⟨q * S + b'.val, by
                    have h1 : q * S + b'.val < (q + 1) * S := by rw [Nat.add_mul, Nat.one_mul]; omega
                    have h2 : (q + 1) * S ≤ (t - 1) * S := Nat.mul_le_mul_right S (by omega)
                    dsimp only [totalGates]; omega⟩ := Fin.ext hidx_eq
              rw [hfin]
              exact ih (by omega) b'
            dsimp only
            rw [hbits]
            exact bitsToNat_natToBits (stateAfter (q + 1)).isLt
          rw [hread]
          have hseg_eq : chunks[((q + 1) * S + b.val) / S]'(by omega) = chunks[q + 1]'(by omega) := by
            simp only [hdiv]
          rw [hseg_eq, ← hstate_step (q + 1) (by omega)]
          congr 1
          exact Fin.ext hmod
    -- Final output gate evaluates `bp.accept (stateAfter t) = bp.eval (liftBitInput x)`.
    change M.evalGate x ⟨(t - 1) * S, Nat.lt_succ_self _⟩ = bp.eval (liftBitInput x)
    rw [M.evalGate_eq]
    dsimp only [M, buildGate]
    rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _))]
    dsimp only
    have hread_last : readPrevState (t - 1)
        (fun j : Fin ((t - 1) * S) => M.evalGate x ⟨j.val, lt_trans j.isLt (Nat.lt_succ_self _)⟩) =
        stateAfter (t - 1) := by
      dsimp only [readPrevState]
      by_cases ht1 : t - 1 = 0
      · rw [dite_eq_left_of_eq_true (eq_true ht1), ht1]
        rfl
      · rw [dite_eq_right_of_eq_false (eq_false ht1)]
        apply Fin.ext
        have hbits : (fun b' : Fin S =>
            if hb : (t - 1 - 1) * S + b'.val < (t - 1) * S then
              M.evalGate x ⟨(t - 1 - 1) * S + b'.val, lt_trans hb (Nat.lt_succ_self _)⟩
            else false) = natToBits S (stateAfter (t - 1)).val := by
          funext b'
          have hlt' : (t - 1 - 1) * S + b'.val < (t - 1) * S := by
            have hteq : (t - 1) * S = (t - 1 - 1) * S + S := by
              have : t - 1 = (t - 1 - 1) + 1 := by omega
              conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
            omega
          rw [dite_eq_left_of_eq_true (eq_true hlt')]
          have hfin : (⟨(t - 1 - 1) * S + b'.val, lt_trans hlt' (Nat.lt_succ_self _)⟩ : Fin totalGates) =
              ⟨(t - 1 - 1) * S + b'.val, by dsimp only [totalGates]; omega⟩ := rfl
          have h1 := hgate_bits (t - 1 - 1) (by omega) b'
          have heq : t - 1 - 1 + 1 = t - 1 := by omega
          simpa [heq] using h1
        dsimp only
        rw [hbits]
        exact bitsToNat_natToBits (stateAfter (t - 1)).isLt
    rw [hread_last, ← hstate_step (t - 1) (by omega)]
    have hteq : t - 1 + 1 = t := by omega
    rw [hteq]
    dsimp only [stateAfter, ObliviousBP.eval]
    rw [List.take_of_length_le le_rfl, bpRunSteps_flatten, hflat]

/-- **Time-Space Trade-Off Combining `Theorem 1` + `Proposition 8` (HR '15 §4.2, p. 389):**
For every `0 < ε < 1`, there exists `ℓ₀ : Nat` such that for every `ℓ ≥ ℓ₀` and every oblivious
branching program `bp : ObliviousBP (gipN ℓ) S 1` of space `1 ≤ S ≤ ⌊ε * gipN ℓ / 2⌋` computing
`gipHardFn ℓ`:
`((1 - ε) * ε / 80000) * gipN ℓ * (Nat.log 2 (gipN ℓ))² ≤ bp.steps.length * S`
(`ℓ · log w = Ω(n log² n)`). -/
theorem hr15_prop8_oblivious_bp_timespace_lb {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ ℓ₀ : Nat, ∀ {ℓ : Nat}, ℓ₀ ≤ ℓ →
      ∀ {S : Nat} (bp : ObliviousBP (gipN ℓ) S 1),
        1 ≤ S → S ≤ Nat.floor (ε * (gipN ℓ : ℝ) / 2) →
        (∀ z : Fin (gipN ℓ) → Bool, bp.eval (liftBitInput z) = gipHardFn ℓ z) →
        ((1 - ε) * ε / 80000) * (gipN ℓ : ℝ) * ((Nat.log 2 (gipN ℓ) : Nat) : ℝ) ^ 2 ≤
          (bp.steps.length : ℝ) * (S : ℝ) := by
  have hγ0 : 0 < 1 - ε := by linarith
  have hγ1 : 1 - ε < 1 := by linarith
  obtain ⟨ℓ₁, hℓ₁⟩ := hr15_theorem1_gip_circuit_lb.2 hγ0 hγ1
  let K : Nat := max (Nat.ceil (4 / ε)) (Nat.ceil (20000 / (1 - ε)))
  let ℓ₀ : Nat := max ℓ₁ (max (K + 1) (2 ^ (K + 10)))
  refine ⟨ℓ₀, fun {ℓ} hℓ {S} bp hS1 hS_le heval => ?_⟩
  let n := gipN ℓ
  let c := Nat.floor (ε * (n : ℝ) / 2)
  have hℓ_ge_K : K + 1 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ
  have hℓ_le_n : ℓ ≤ n := Nat.le_add_right _ _
  have h4ε : 4 / ε ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (4 / ε)
    have h2 : Nat.ceil (4 / ε) ≤ n :=
      le_trans (le_max_left (Nat.ceil (4 / ε)) (Nat.ceil (20000 / (1 - ε)))) (by omega)
    exact le_trans h1 (by exact_mod_cast h2)
  have hc_ge1 : 1 ≤ c := by
    refine Nat.le_floor ?_
    have hmul := mul_le_mul_of_nonneg_left h4ε hε0.le
    have hsimp : ε * (4 / ε) = 4 := by field_simp
    linarith
  have hc_lb : ε * (n : ℝ) / 4 ≤ (c : ℝ) := by
    have h1 : ε * (n : ℝ) / 2 - 1 < (c : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 1 ≤ ε * (n : ℝ) / 4 := by
      have hmul := mul_le_mul_of_nonneg_left h4ε hε0.le
      have hsimp : ε * (4 / ε) = 4 := by field_simp
      linarith
    linarith
  obtain ⟨M, hMfan, hMsz1, hMsz2, hMev⟩ := hr15_prop8_oblivious_bp_bridge hc_ge1 bp
  have hfan_in : M.HasInputFanIn (Nat.floor ((1 - (1 - ε)) * (n : ℝ))) := by
    intro i
    have h1 : (M.gates i).inputVars.card ≤ c + S :=
      le_trans (Nat.le_add_right _ _) (hMfan i)
    have hS_le' : S ≤ c := hS_le
    have h2 : c + S ≤ 2 * c := by omega
    have h3 : 2 * c ≤ Nat.floor ((1 - (1 - ε)) * (n : ℝ)) := by
      refine Nat.le_floor ?_
      have hc_le : (c : ℝ) ≤ ε * (n : ℝ) / 2 := Nat.floor_le (by positivity)
      have hcast : ((2 * c : Nat) : ℝ) = 2 * (c : ℝ) := by push_cast; ring
      rw [hcast]
      linarith
    exact le_trans h1 (le_trans h2 h3)
  have hM_eq : ∀ z : Fin n → Bool, M.eval z = gipHardFn ℓ z := fun z => (hMev z).trans (heval z)
  have hT1 := (hℓ₁ (le_trans (le_max_left _ _) hℓ) M hfan_in hM_eq).2
  -- Show `bp.steps.length > c` (otherwise `M.size ≤ 1 < (1 - ε) / 10000 * (log₂ n)^2`).
  have hlogn_gt : (20000 / (1 - ε)) ≤ ((Nat.log 2 n : Nat) : ℝ) ^ 2 := by
    have hpow : 2 ^ (K + 10) ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans hℓ hℓ_le_n)
    have hlog_ge : K + 10 ≤ Nat.log 2 n := by
      have := Nat.log_mono_right (b := 2) hpow
      rwa [Nat.log_pow (by omega)] at this
    have h1 : 20000 / (1 - ε) ≤ (K : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right (Nat.ceil (4 / ε)) _)
    have h2 : (K : ℝ) ≤ ((Nat.log 2 n : Nat) : ℝ) := by exact_mod_cast (by omega : K ≤ Nat.log 2 n)
    have h3 : (1 : ℝ) ≤ ((Nat.log 2 n : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 n)
    nlinarith
  have hMsz_gt1 : (2 : ℝ) ≤ (M.size : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlogn_gt (by positivity : (0 : ℝ) ≤ (1 - ε) / 10000)
    have hsimp : (1 - ε) / 10000 * (20000 / (1 - ε)) = 2 := by field_simp; ring
    linarith
  have hL_gt_c : c < bp.steps.length := by
    by_contra hle
    push Not at hle
    by_cases hz : bp.steps.length = 0
    · simp only [hz, ↓reduceIte] at hMsz1
      rw [hMsz1] at hMsz_gt1; norm_num at hMsz_gt1
    · simp only [hz, ↓reduceIte] at hMsz1
      have hdiv : (bp.steps.length + c - 1) / c ≤ 1 := by
        have hlt2c : bp.steps.length + c - 1 < c * 2 := by omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt2c)
      have hle1 : M.size ≤ 1 := by
        have hsub : (bp.steps.length + c - 1) / c - 1 = 0 := by omega
        rw [hsub, Nat.zero_mul, Nat.zero_add] at hMsz1
        exact hMsz1
      have hle1_r : (M.size : ℝ) ≤ 1 := by exact_mod_cast hle1
      linarith
  have hceil_le : (((bp.steps.length + c - 1) / c : Nat) : ℝ) ≤ 2 * (bp.steps.length : ℝ) / (c : ℝ) := by
    have hc_rpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    rw [le_div_iff₀ hc_rpos]
    have hnat : ((bp.steps.length + c - 1) / c) * c ≤ bp.steps.length + c - 1 :=
      Nat.div_mul_le_self _ _
    have h2L : bp.steps.length + c - 1 ≤ 2 * bp.steps.length := by omega
    exact_mod_cast le_trans hnat h2L
  have hM_ub : (M.size : ℝ) ≤ (2 * (bp.steps.length : ℝ) / (c : ℝ)) * (S : ℝ) := by
    have h1 : (M.size : ℝ) ≤ (((bp.steps.length + c - 1) / c : Nat) : ℝ) * (S : ℝ) := by
      exact_mod_cast hMsz2 hS1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hceil_le (Nat.cast_nonneg S))
  have hc_rpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hprod_lb : (c : ℝ) * ((1 - ε) / 10000 * ((Nat.log 2 n : Nat) : ℝ) ^ 2) ≤
      2 * ((bp.steps.length : ℝ) * (S : ℝ)) := by
    have h1 : (1 - ε) / 10000 * ((Nat.log 2 n : Nat) : ℝ) ^ 2 ≤
        (2 * (bp.steps.length : ℝ) / (c : ℝ)) * (S : ℝ) := le_trans hT1 hM_ub
    have hmul := mul_le_mul_of_nonneg_left h1 hc_rpos.le
    have hsimp : (c : ℝ) * (2 * (bp.steps.length : ℝ) / (c : ℝ) * (S : ℝ)) =
        2 * ((bp.steps.length : ℝ) * (S : ℝ)) := by field_simp
    linarith
  have h2 : (ε * (n : ℝ) / 4) * ((1 - ε) / 10000 * ((Nat.log 2 n : Nat) : ℝ) ^ 2) ≤
      (c : ℝ) * ((1 - ε) / 10000 * ((Nat.log 2 n : Nat) : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hc_lb (by positivity)
  have hrew : (ε * (n : ℝ) / 4) * ((1 - ε) / 10000 * ((Nat.log 2 n : Nat) : ℝ) ^ 2) =
      2 * (((1 - ε) * ε / 80000) * (n : ℝ) * ((Nat.log 2 n : Nat) : ℝ) ^ 2) := by ring
  linarith

/-! ### `Proposition 9`: Depth-3 `AC⁰` (`OR-AND-OR`) Simulation -/

/-- Explicit depth-3 `OR-AND-OR` Boolean formula over `n` variables (`AC⁰` depth-3 circuit):
a disjunction (`topOr`) of conjunctions (`midAnd`) of disjunctions (`botOr`) of literals
`(v, neg)` where `(v, false)` denotes `x_v` and `(v, true)` denotes `¬x_v`. -/
structure Depth3OrAndOr (n : Nat) where
  -- List of middle-AND terms, each a list of bottom-OR clauses of `(var, negated)` literals.
  terms : List (List (List (Fin n × Bool)))

/-- Evaluate a literal `(v, neg)` on `x : Fin n → Bool`. -/
def evalLiteral {n : Nat} (x : Fin n → Bool) (l : Fin n × Bool) : Bool :=
  xor (x l.1) l.2

/-- Evaluate a `Depth3OrAndOr n` formula on `x : Fin n → Bool`. -/
def Depth3OrAndOr.eval {n : Nat} (F : Depth3OrAndOr n) (x : Fin n → Bool) : Bool :=
  F.terms.any (fun clauses => clauses.all (fun clause => clause.any (evalLiteral x)))

/-- Total number of bottom-OR clauses across all middle-AND terms of `F`. -/
def Depth3OrAndOr.clauseCount {n : Nat} (F : Depth3OrAndOr n) : Nat :=
  (F.terms.map List.length).sum

/-- Total number of literal leaves across `F`. -/
def Depth3OrAndOr.leafCount {n : Nat} (F : Depth3OrAndOr n) : Nat :=
  (F.terms.map fun clauses => (clauses.map List.length).sum).sum

-- Canonical CNF clauses for any `LocalBoolFn n`: for each falsifying assignment `a` on `g.vars`,
-- emits the clause `⋁_{v ∈ g.vars} (x_v ≠ a v)` (at most `2 ^ |g.vars|` clauses of width `|g.vars|`).
private noncomputable def localBoolFnCNF {n : Nat} (g : LocalBoolFn n) :
    List (List (Fin n × Bool)) := by
  classical
  let varsList : List (Fin n) := g.vars.toList
  let assigns : List ({v : Fin n // v ∈ g.vars} → Bool) := (Finset.univ : Finset _).toList
  let falsifying := assigns.filter fun a =>
    !(g.fn (fun v => if hv : v ∈ g.vars then a ⟨v, hv⟩ else false))
  exact falsifying.map fun a => varsList.map fun v =>
    (v, if hv : v ∈ g.vars then a ⟨v, hv⟩ else false)

/-- Exact correctness and size bounds for `localBoolFnCNF g`. -/
private theorem localBoolFnCNF_spec {n : Nat} (g : LocalBoolFn n) :
    (localBoolFnCNF g).length ≤ 2 ^ g.vars.card ∧
    (∀ cl ∈ localBoolFnCNF g, cl.length = g.vars.card) ∧
    (∀ x : Fin n → Bool,
      (localBoolFnCNF g).all (fun cl => cl.any (evalLiteral x)) = g.fn x) := by
  classical
  let varsList : List (Fin n) := g.vars.toList
  let assigns : List ({v : Fin n // v ∈ g.vars} → Bool) := (Finset.univ : Finset _).toList
  let falsifying := assigns.filter fun a =>
    !(g.fn (fun v => if hv : v ∈ g.vars then a ⟨v, hv⟩ else false))
  have hlen_vars : varsList.length = g.vars.card := Finset.length_toList g.vars
  have hlen_assigns : assigns.length = 2 ^ g.vars.card := by
    dsimp only [assigns]
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [localBoolFnCNF]
    rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (le_of_eq hlen_assigns)
  · intro cl hcl
    dsimp only [localBoolFnCNF] at hcl
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hcl
    rw [List.length_map, hlen_vars]
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [localBoolFnCNF, List.all_eq_true, List.mem_map, List.mem_filter,
      Finset.mem_toList, Finset.mem_univ, true_and, Bool.not_eq_true', forall_exists_index,
      and_imp]
    let xR : {v : Fin n // v ∈ g.vars} → Bool := fun v => x v.1
    have hgxR : g.fn (fun v => if hv : v ∈ g.vars then xR ⟨v, hv⟩ else false) = g.fn x :=
      g.dependsOnly _ _ fun v hv => by rw [dite_eq_left_of_eq_true (eq_true hv)]
    constructor
    · intro hall
      by_contra hfalse
      have hgf : g.fn x = false := Bool.eq_false_iff.mpr hfalse
      have hgfR : g.fn (fun v => if hv : v ∈ g.vars then xR ⟨v, hv⟩ else false) = false := by
        rw [hgxR, hgf]
      have hcl := hall _ xR hgfR rfl
      rw [List.any_eq_true] at hcl
      obtain ⟨l, hl_mem, hl_ev⟩ := hcl
      obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hl_mem
      have hv : v ∈ g.vars := Finset.mem_toList.mp hv_mem
      dsimp only [evalLiteral] at hl_ev
      rw [dite_eq_left_of_eq_true (eq_true hv)] at hl_ev
      dsimp only [xR] at hl_ev
      simp at hl_ev
    · intro hgtrue _ a haf rfl
      rw [List.any_eq_true]
      have hne : ∃ v : {v : Fin n // v ∈ g.vars}, x v.1 ≠ a v := by
        by_contra hsame
        push Not at hsame
        have heq : g.fn (fun v => if hv : v ∈ g.vars then a ⟨v, hv⟩ else false) = g.fn x :=
          g.dependsOnly _ _ fun v hv => by
            rw [dite_eq_left_of_eq_true (eq_true hv)]
            exact (hsame ⟨v, hv⟩).symm
        rw [haf] at heq
        rw [hgtrue] at heq
        exact Bool.noConfusion heq
      obtain ⟨⟨v, hv⟩, hvne⟩ := hne
      refine ⟨(v, if hv' : v ∈ g.vars then a ⟨v, hv'⟩ else false),
        List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩, ?_⟩
      dsimp only [evalLiteral]
      rw [dite_eq_left_of_eq_true (eq_true hv)]
      cases h1 : x v <;> cases h2 : a ⟨v, hv⟩ <;> simp_all

/-- Helper: sum of list lengths is bounded by `length * maxLen`. -/
private theorem sum_map_length_le {α : Type*} (L : List (List α)) (M : Nat)
    (h : ∀ x ∈ L, x.length ≤ M) :
    (L.map List.length).sum ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- **`Proposition 9` (Depth-3 `AC⁰` Simulation, HR '15 §4.3, p. 389):**
Every `MedFanInCircuit n` `C` of input fan-in `≤ k` and `s = C.starSize` input-reading gates is
computed by an explicit depth-3 `OR-AND-OR` formula `F : Depth3OrAndOr n` with:
- at most `2 ^ s` middle-AND terms,
- at most `s * 2 ^ (s + k)` bottom-OR clauses (`F.clauseCount ≤ s * 2 ^ (s + k)`), and
- at most `k * s * 2 ^ (s + k)` literal leaves (`F.leafCount ≤ k * s * 2 ^ (s + k)`). -/
theorem hr15_prop9_depth3_ac0_simulation {n k : Nat} (C : MedFanInCircuit n)
    (hfan : C.HasInputFanIn k) :
    ∃ F : Depth3OrAndOr n,
      F.terms.length ≤ 2 ^ C.starSize ∧
      F.clauseCount ≤ C.starSize * 2 ^ (C.starSize + k) ∧
      F.leafCount ≤ k * C.starSize * 2 ^ (C.starSize + k) ∧
      ∀ x : Fin n → Bool, F.eval x = C.eval x := by
  classical
  let I := {i : Fin C.size // i ∈ C.inputReadingGates}
  let Assign := I → Bool
  let gatesList : List I := (Finset.univ : Finset I).toList
  let trueAssigns : List Assign :=
    (Finset.univ : Finset Assign).toList.filter (fun σ => C.evalOutUnderStar σ)
  let mkTerm : Assign → List (List (Fin n × Bool)) := fun σ =>
    gatesList.flatMap fun i => localBoolFnCNF (C.starGateConsistency σ i)
  let F : Depth3OrAndOr n := { terms := trueAssigns.map mkTerm }
  have hI_len : gatesList.length = C.starSize := by
    dsimp only [gatesList, I]
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_coe]
    rfl
  have hA_len : trueAssigns.length ≤ 2 ^ C.starSize := by
    dsimp only [trueAssigns]
    have h1 := List.length_filter_le (fun σ => C.evalOutUnderStar σ)
      (Finset.univ : Finset Assign).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe] at h1
    exact h1
  have hterm_len : ∀ σ : Assign, (mkTerm σ).length ≤ C.starSize * 2 ^ k := by
    intro σ
    dsimp only [mkTerm]
    rw [List.length_flatMap]
    have hle : ∀ i ∈ gatesList, (localBoolFnCNF (C.starGateConsistency σ i)).length ≤ 2 ^ k := by
      intro i _
      have h1 := (localBoolFnCNF_spec (C.starGateConsistency σ i)).1
      have h2 : (C.starGateConsistency σ i).vars.card ≤ k := hfan i.1
      exact le_trans h1 (Nat.pow_le_pow_right (by omega) h2)
    have hsum := sum_map_length_le (gatesList.map fun i => localBoolFnCNF (C.starGateConsistency σ i))
      (2 ^ k) (by
        intro cl hcl
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcl
        exact hle i hi)
    simp only [List.map_map, Function.comp_def, List.length_map, hI_len] at hsum
    exact hsum
  have hclause_width : ∀ (σ : Assign) (cl : List (Fin n × Bool)),
      cl ∈ mkTerm σ → cl.length ≤ k := by
    intro σ cl hcl
    dsimp only [mkTerm] at hcl
    obtain ⟨i, _, hcl_i⟩ := List.mem_flatMap.mp hcl
    have heq := (localBoolFnCNF_spec (C.starGateConsistency σ i)).2.1 cl hcl_i
    rw [heq]
    exact hfan i.1
  have hF_clauses : F.clauseCount ≤ C.starSize * 2 ^ (C.starSize + k) := by
    dsimp only [Depth3OrAndOr.clauseCount, F]
    have hsum := sum_map_length_le (trueAssigns.map mkTerm) (C.starSize * 2 ^ k) (by
      intro t ht
      obtain ⟨σ, _, rfl⟩ := List.mem_map.mp ht
      exact hterm_len σ)
    rw [List.length_map] at hsum
    calc ((trueAssigns.map mkTerm).map List.length).sum
        ≤ trueAssigns.length * (C.starSize * 2 ^ k) := hsum
      _ ≤ 2 ^ C.starSize * (C.starSize * 2 ^ k) := Nat.mul_le_mul_right _ hA_len
      _ = C.starSize * 2 ^ (C.starSize + k) := by rw [pow_add]; ring
  have hF_leaves : F.leafCount ≤ k * C.starSize * 2 ^ (C.starSize + k) := by
    dsimp only [Depth3OrAndOr.leafCount, F]
    have hper : ∀ σ ∈ trueAssigns, ((mkTerm σ).map List.length).sum ≤ k * (C.starSize * 2 ^ k) := by
      intro σ _
      have h1 := sum_map_length_le (mkTerm σ) k (hclause_width σ)
      calc ((mkTerm σ).map List.length).sum
          ≤ (mkTerm σ).length * k := h1
        _ ≤ (C.starSize * 2 ^ k) * k := Nat.mul_le_mul_right k (hterm_len σ)
        _ = k * (C.starSize * 2 ^ k) := Nat.mul_comm _ _
    have hsum : ∀ L : List Assign, (∀ σ ∈ L, ((mkTerm σ).map List.length).sum ≤ k * (C.starSize * 2 ^ k)) →
        (L.map fun σ => ((mkTerm σ).map List.length).sum).sum ≤ L.length * (k * (C.starSize * 2 ^ k)) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a rest ih =>
          have h1 := hL a (List.mem_cons_self ..)
          have h2 := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
    have h2 := hsum trueAssigns hper
    rw [List.map_map]
    calc (trueAssigns.map ((fun clauses => (clauses.map List.length).sum) ∘ mkTerm)).sum
        ≤ trueAssigns.length * (k * (C.starSize * 2 ^ k)) := h2
      _ ≤ 2 ^ C.starSize * (k * (C.starSize * 2 ^ k)) := Nat.mul_le_mul_right _ hA_len
      _ = k * C.starSize * 2 ^ (C.starSize + k) := by rw [pow_add]; ring
  refine ⟨F, by dsimp only [F]; rw [List.length_map]; exact hA_len, hF_clauses, hF_leaves, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [C.eval_eq_true_iff_exists_starAssign x]
  dsimp only [Depth3OrAndOr.eval, F, trueAssigns]
  simp only [List.any_eq_true, List.mem_map, List.all_eq_true, List.mem_filter,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨σ, hσ_out, rfl⟩, hall⟩
    refine ⟨σ, hσ_out, fun i => ?_⟩
    rw [← (localBoolFnCNF_spec (C.starGateConsistency σ i)).2.2 x]
    rw [List.all_eq_true]
    intro cl hcl
    exact List.any_eq_true.mpr
      (hall cl (List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), hcl⟩))
  · rintro ⟨σ, hσ_out, hall⟩
    refine ⟨mkTerm σ, ⟨σ, hσ_out, rfl⟩, fun cl hcl => ?_⟩
    obtain ⟨i, _, hcl_i⟩ := List.mem_flatMap.mp hcl
    have hcnf := (localBoolFnCNF_spec (C.starGateConsistency σ i)).2.2 x
    rw [hall i] at hcnf
    exact List.any_eq_true.mp ((List.all_eq_true.mp hcnf) cl hcl_i)

/-! ### `Proposition 10`: `𝔽₂` Variety Extractor Bridge (`MvPolynomial (Fin n) (ZMod 2)`) -/

/-- Convert `Bool` to `ZMod 2`: `false ↦ 0`, `true ↦ 1`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Convert `ZMod 2` to `Bool`: `1 ↦ true`, `0 ↦ false`. -/
def zmod2ToBool (z : ZMod 2) : Bool := (z == 1)

/-- Round-trip: `zmod2ToBool (boolToZMod2 b) = b`. -/
@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

/-- Round-trip: `boolToZMod2 (zmod2ToBool z) = z`. -/
@[simp] theorem boolToZMod2_zmod2ToBool (z : ZMod 2) : boolToZMod2 (zmod2ToBool z) = z := by
  rcases z with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ => rfl
  | 1, _ => rfl

/-- Bijection `(Fin n → Bool) ≃ (Fin n → ZMod 2)`. -/
def boolVecEquivZMod2 (n : Nat) : (Fin n → Bool) ≃ (Fin n → ZMod 2) where
  toFun x v := boolToZMod2 (x v)
  invFun x v := zmod2ToBool (x v)
  left_inv x := by funext v; simp
  right_inv x := by funext v; simp

/-- Multilinear `𝔽₂`-polynomial (`MvPolynomial (Fin n) (ZMod 2)`) vanishing at `x` iff
`g.fn (zmod2ToBool ∘ x) = true`, with `totalDegree ≤ g.vars.card`. -/
noncomputable def localBoolFnDefectPoly {n : Nat} (g : LocalBoolFn n) :
    MvPolynomial (Fin n) (ZMod 2) := by
  classical
  exact ∑ a : {v : Fin n // v ∈ g.vars} → Bool,
    if g.fn (fun v => if hv : v ∈ g.vars then a ⟨v, hv⟩ else false) = false then
      ∏ v : {v : Fin n // v ∈ g.vars},
        if a v then MvPolynomial.X v.1 else (1 + MvPolynomial.X v.1)
    else 0

/-- Exact degree bound and zero-locus specification of `localBoolFnDefectPoly g`. -/
theorem localBoolFnDefectPoly_spec {n : Nat} (g : LocalBoolFn n) :
    (localBoolFnDefectPoly g).totalDegree ≤ g.vars.card ∧
    ∀ x : Fin n → ZMod 2,
      MvPolynomial.eval x (localBoolFnDefectPoly g) = 0 ↔
        g.fn (fun v => zmod2ToBool (x v)) = true := by
  classical
  constructor
  · unfold localBoolFnDefectPoly
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun a _ => ?_)
    split_ifs
    · refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
      have hterm : ∀ v : {v : Fin n // v ∈ g.vars},
          (if a v then (MvPolynomial.X v.1 : MvPolynomial (Fin n) (ZMod 2))
           else 1 + MvPolynomial.X v.1).totalDegree ≤ 1 := by
        intro v
        split_ifs
        · exact (MvPolynomial.totalDegree_X v.1).le
        · refine le_trans (MvPolynomial.totalDegree_add _ _)
            (max_le ?_ (MvPolynomial.totalDegree_X v.1).le)
          simp
      calc (∑ v : {v : Fin n // v ∈ g.vars},
              (if a v then (MvPolynomial.X v.1 : MvPolynomial (Fin n) (ZMod 2))
               else 1 + MvPolynomial.X v.1).totalDegree)
          ≤ ∑ _v : {v : Fin n // v ∈ g.vars}, 1 := Finset.sum_le_sum fun v _ => hterm v
        _ = g.vars.card := by simp [Fintype.card_coe]
    · simp
  · intro x
    let xB : Fin n → Bool := fun v => zmod2ToBool (x v)
    let xR : {v : Fin n // v ∈ g.vars} → Bool := fun v => xB v.1
    have hprod_ind : ∀ a : {v : Fin n // v ∈ g.vars} → Bool,
        MvPolynomial.eval x (∏ v : {v : Fin n // v ∈ g.vars},
          if a v then MvPolynomial.X v.1 else (1 + MvPolynomial.X v.1)) =
          if a = xR then (1 : ZMod 2) else 0 := by
      intro a
      rw [map_prod]
      have hfac : ∀ v : {v : Fin n // v ∈ g.vars},
          MvPolynomial.eval x (if a v then MvPolynomial.X v.1 else (1 + MvPolynomial.X v.1)) =
            if a v = xR v then (1 : ZMod 2) else 0 := by
        intro v
        have hx_eq : x v.1 = boolToZMod2 (xR v) := (boolToZMod2_zmod2ToBool (x v.1)).symm
        split_ifs with ha hax
        · have hxT : xR v = true := by rw [← hax, ha]
          simp [MvPolynomial.eval_X, hx_eq, hxT, boolToZMod2]
        · have hxF : xR v = false := by cases h : xR v <;> simp_all
          simp [MvPolynomial.eval_X, hx_eq, hxF, boolToZMod2]
        · have hxF : xR v = false := by cases h : a v <;> cases h' : xR v <;> simp_all
          simp [map_add, map_one, MvPolynomial.eval_X, hx_eq, hxF, boolToZMod2]
        · have hxT : xR v = true := by cases h : a v <;> cases h' : xR v <;> simp_all
          simp [map_add, map_one, MvPolynomial.eval_X, hx_eq, hxT, boolToZMod2]
          decide
      simp_rw [hfac]
      by_cases heq : a = xR
      · subst heq
        simp
      · simp only [heq, ↓reduceIte]
        have hne : ∃ v : {v : Fin n // v ∈ g.vars}, a v ≠ xR v := by
          by_contra hall
          push Not at hall
          exact heq (funext hall)
        obtain ⟨v₀, hv₀⟩ := hne
        exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])
    unfold localBoolFnDefectPoly
    rw [map_sum]
    have hterm_ev : ∀ a : {v : Fin n // v ∈ g.vars} → Bool,
        MvPolynomial.eval x
          (if g.fn (fun v => if hv : v ∈ g.vars then a ⟨v, hv⟩ else false) = false then
            ∏ v : {v : Fin n // v ∈ g.vars},
              if a v then MvPolynomial.X v.1 else (1 + MvPolynomial.X v.1)
          else 0) =
          if a = xR then
            (if g.fn (fun v => if hv : v ∈ g.vars then xR ⟨v, hv⟩ else false) = false then 1 else 0)
          else 0 := by
      intro a
      by_cases ha : a = xR
      · subst ha
        simp only [↓reduceIte]
        by_cases hg : g.fn (fun v => if hv : v ∈ g.vars then xR ⟨v, hv⟩ else false) = false
        · simp only [hg, ↓reduceIte]; rw [hprod_ind xR]; simp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hg),
            ite_eq_right_of_eq_false _ _ (eq_false hg), map_zero]
      · simp only [ha, ↓reduceIte]
        by_cases hg : g.fn (fun v => if hv : v ∈ g.vars then a ⟨v, hv⟩ else false) = false
        · simp only [hg, ↓reduceIte]; rw [hprod_ind a]; simp [ha]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hg), map_zero]
    simp_rw [hterm_ev]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hgxR : g.fn (fun v => if hv : v ∈ g.vars then xR ⟨v, hv⟩ else false) = g.fn xB :=
      g.dependsOnly _ _ fun v hv => by rw [dite_eq_left_of_eq_true (eq_true hv)]
    rw [hgxR]
    cases hg : g.fn xB
    · simp
    · simp

/-- Predicate asserting that `f : (Fin n → Bool) → Bool` is a deterministic extractor for
`𝔽₂`-varieties of size `≥ 2 ^ (ρ * n)` cut out by polynomials of degree `≤ k`: on every
non-degenerate variety `V = {x | ∀ i, eval x (P i) = 0}` with `|V| ≥ 2 ^ (ρ * n)` and
`∀ i, (P i).totalDegree ≤ k`, `f` takes both values `false` and `true` (is non-constant). -/
def IsF2VarietyExtractor (n k : Nat) (ρ : ℝ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (m : Nat) (P : Fin m → MvPolynomial (Fin n) (ZMod 2)),
    (∀ i : Fin m, (P i).totalDegree ≤ k) →
    (2 : ℝ) ^ (ρ * (n : ℝ)) ≤
      ((Finset.univ.filter fun x : Fin n → ZMod 2 =>
          ∀ i : Fin m, MvPolynomial.eval x (P i) = 0).card : ℝ) →
    ∃ x₀ x₁ : Fin n → ZMod 2,
      (∀ i : Fin m, MvPolynomial.eval x₀ (P i) = 0) ∧
      (∀ i : Fin m, MvPolynomial.eval x₁ (P i) = 0) ∧
      f (fun v => zmod2ToBool (x₀ v)) ≠ f (fun v => zmod2ToBool (x₁ v))

/-- **`Proposition 10` (`𝔽₂` Variety Extractor Bridge, HR '15 §4.4, p. 390):**
1. Every `MedFanInCircuit n` `C` of input fan-in `≤ k` and `s = C.starSize` produces a family of
   `s` polynomials `P : Fin s → MvPolynomial (Fin n) (ZMod 2)` of degree `≤ k` whose zero-locus
   variety `V` satisfies `2 ^ n ≤ |V| * 2 ^ s` (`|V| ≥ 2 ^ (n - s)` when `s ≤ n`) and on which
   `C.eval` is constant.
2. Consequently, if `f` is an `IsF2VarietyExtractor n k ρ f`, then every `MedFanInCircuit n`
   of input fan-in `≤ k` computing `f` satisfies `(1 - ρ) * n < C.starSize` (and hence
   `(1 - ρ) * n < C.size`). -/
theorem hr15_prop10_f2_variety_extractor_bridge {n k : Nat} (C : MedFanInCircuit n)
    (hfan : C.HasInputFanIn k) :
    (∃ (P : Fin C.starSize → MvPolynomial (Fin n) (ZMod 2)) (c_out : Bool),
      (∀ i : Fin C.starSize, (P i).totalDegree ≤ k) ∧
      2 ^ n ≤ (Finset.univ.filter fun x : Fin n → ZMod 2 =>
        ∀ i : Fin C.starSize, MvPolynomial.eval x (P i) = 0).card * 2 ^ C.starSize ∧
      ∀ x : Fin n → ZMod 2,
        (∀ i : Fin C.starSize, MvPolynomial.eval x (P i) = 0) →
        C.eval (fun v => zmod2ToBool (x v)) = c_out) ∧
    (∀ {ρ : ℝ} {f : (Fin n → Bool) → Bool},
      IsF2VarietyExtractor n k ρ f →
      (∀ x : Fin n → Bool, C.eval x = f x) →
      (1 - ρ) * (n : ℝ) < (C.starSize : ℝ) ∧ (1 - ρ) * (n : ℝ) < (C.size : ℝ)) := by
  classical
  let I := {i : Fin C.size // i ∈ C.inputReadingGates}
  let Assign := I → Bool
  -- Pigeonhole over the `2 ^ C.starSize` fibers of `C.actualStarAssign : (Fin n → Bool) → Assign`.
  let fiber : Assign → Finset (Fin n → Bool) := fun σ =>
    Finset.univ.filter fun x : Fin n → Bool => C.actualStarAssign x = σ
  have hsum_fibers : (∑ σ : Assign, (fiber σ).card) = 2 ^ n := by
    have hbi : (Finset.univ : Finset Assign).biUnion fiber = Finset.univ := by
      ext x; simp [fiber]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Assign)) fiber := by
      intro σ₁ _ σ₂ _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj, hbi, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hcardA : Fintype.card Assign = 2 ^ C.starSize := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; rfl
  have hex_σ : ∃ σ : Assign, 2 ^ n ≤ (fiber σ).card * 2 ^ C.starSize := by
    by_contra hall
    push Not at hall
    have hApos : (Finset.univ : Finset Assign).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
    have hlt : (∑ σ : Assign, (fiber σ).card * 2 ^ C.starSize) < ∑ _σ : Assign, 2 ^ n :=
      Finset.sum_lt_sum_of_nonempty hApos (fun σ _ => hall σ)
    rw [← Finset.sum_mul, hsum_fibers, Finset.sum_const, Finset.card_univ, hcardA, smul_eq_mul,
      Nat.mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨σ, hσ_fib⟩ := hex_σ
  -- Enumerate `I` via `Fin C.starSize ≃ I`.
  have hcardI : Fintype.card I = C.starSize := Fintype.card_coe _
  let eI : Fin C.starSize ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
  let P : Fin C.starSize → MvPolynomial (Fin n) (ZMod 2) := fun r =>
    localBoolFnDefectPoly (C.starGateConsistency σ (eI r))
  have hP_deg : ∀ r : Fin C.starSize, (P r).totalDegree ≤ k := fun r =>
    le_trans (localBoolFnDefectPoly_spec _).1 (hfan (eI r).1)
  have hV_iff : ∀ x : Fin n → ZMod 2,
      (∀ r : Fin C.starSize, MvPolynomial.eval x (P r) = 0) ↔
      (∀ i : I, (C.starGateConsistency σ i).fn (fun v => zmod2ToBool (x v)) = true) := by
    intro x
    constructor
    · intro hall i
      have hr := (localBoolFnDefectPoly_spec (C.starGateConsistency σ i)).2 x
      have h0 : MvPolynomial.eval x (P (eI.symm i)) = 0 := hall (eI.symm i)
      dsimp only [P] at h0
      rw [Equiv.apply_symm_apply] at h0
      exact hr.mp h0
    · intro hall r
      exact ((localBoolFnDefectPoly_spec (C.starGateConsistency σ (eI r))).2 x).mpr (hall (eI r))
  -- Every `x` in the variety satisfies `C.eval (zmod2ToBool ∘ x) = C.evalOutUnderStar σ`.
  have hV_const : ∀ x : Fin n → ZMod 2,
      (∀ r : Fin C.starSize, MvPolynomial.eval x (P r) = 0) →
      C.eval (fun v => zmod2ToBool (x v)) = C.evalOutUnderStar σ := by
    intro x hx
    have hcons := (hV_iff x).mp hx
    have heq := (C.all_starGateConsistency_iff σ (fun v => zmod2ToBool (x v))).mp hcons
    unfold MedFanInCircuit.eval MedFanInCircuit.evalOutUnderStar
    cases hout : C.out with
    | inl b => rfl
    | inr g => exact (heq g).symm
  -- Every `y ∈ fiber σ` maps injectively via `boolVecEquivZMod2 n` into the variety `V`.
  let V : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x : Fin n → ZMod 2 => ∀ r : Fin C.starSize, MvPolynomial.eval x (P r) = 0
  have hfib_le_V : (fiber σ).card ≤ V.card := by
    have hsub : (fiber σ).image (boolVecEquivZMod2 n) ⊆ V := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hyσ : C.actualStarAssign y = σ := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hV_iff _).mpr ?_⟩
      have hback : (fun v => zmod2ToBool (boolVecEquivZMod2 n y v)) = y := by
        funext v; simp [boolVecEquivZMod2]
      rw [hback, ← hyσ]
      exact (C.all_starGateConsistency_iff (C.actualStarAssign y) y).mpr
        (C.evalUnderStar_actualStarAssign y)
    rw [← Finset.card_image_of_injective _ (boolVecEquivZMod2 n).injective]
    exact Finset.card_le_card hsub
  have hV_size : 2 ^ n ≤ V.card * 2 ^ C.starSize :=
    le_trans hσ_fib (Nat.mul_le_mul_right _ hfib_le_V)
  refine ⟨⟨P, C.evalOutUnderStar σ, hP_deg, hV_size, hV_const⟩, ?_⟩
  intro ρ f hext heval
  have hV_lt : (V.card : ℝ) < (2 : ℝ) ^ (ρ * (n : ℝ)) := by
    by_contra hge
    push Not at hge
    obtain ⟨x₀, x₁, hx0, hx1, hne⟩ := hext C.starSize P hP_deg hge
    rw [← heval _, ← heval _, hV_const x₀ hx0, hV_const x₁ hx1] at hne
    exact hne rfl
  have hpow_lt : (2 : ℝ) ^ (n : ℝ) < (2 : ℝ) ^ (ρ * (n : ℝ) + (C.starSize : ℝ)) := by
    have hV_r : (2 : ℝ) ^ (n : Nat) ≤ (V.card : ℝ) * (2 : ℝ) ^ (C.starSize : Nat) := by
      exact_mod_cast hV_size
    have h1 : (V.card : ℝ) * (2 : ℝ) ^ (C.starSize : Nat) <
        (2 : ℝ) ^ (ρ * (n : ℝ)) * (2 : ℝ) ^ (C.starSize : Nat) :=
      mul_lt_mul_of_pos_right hV_lt (by positivity)
    have h2 : (2 : ℝ) ^ (ρ * (n : ℝ)) * (2 : ℝ) ^ (C.starSize : Nat) =
        (2 : ℝ) ^ (ρ * (n : ℝ) + (C.starSize : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    have h3 : (2 : ℝ) ^ (n : ℝ) = (2 : ℝ) ^ (n : Nat) := Real.rpow_natCast 2 n
    linarith
  have hexp_lt : (n : ℝ) < ρ * (n : ℝ) + (C.starSize : ℝ) :=
    (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
  have hstar_gt : (1 - ρ) * (n : ℝ) < (C.starSize : ℝ) := by linarith
  exact ⟨hstar_gt, lt_of_lt_of_le hstar_gt (by exact_mod_cast C.starSize_le_size)⟩

end BridgesProp7To10

/-! ## Section 2: Physical Clocked `Type 0` `BinaryMachine` Witnesses -/

section Type0Witnesses

private theorem bmPolyTimeBool_to_bmDecidableInP {L : PNP.HeytingRefutationLattice.Word → Bool}
    (h : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x])) :
    PNP.HeytingFPBinaryBridge.BMDecidableInP L := by
  rcases h with ⟨w⟩
  refine ⟨⟨w.prog, w.coeff, w.deg, fun x => ?_⟩⟩
  have hspec := w.spec x
  dsimp only [PNP.HeytingFPBinaryBridge.evalTransducer,
    PNP.HeytingFPBinaryBridge.haltWordOutput, PNP.HeytingFPBinaryBridge.isHaltConfig] at hspec
  dsimp only [PNP.BinaryMachine.evaluate, PNP.BinaryMachine.haltOutput]
  cases hl : PNP.BinaryMachine.lookup w.prog
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.1
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.2.2.1 with
  | none => simp [hl] at hspec
  | some ins =>
      simp only [hl] at hspec
      by_cases h0 : ins.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hspec
        dsimp only [PNP.HeytingFPBinaryBridge.tapeWord] at hspec
        cases hhd : (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
            (PNP.BinaryMachine.initial x)).1.2.2.1 with
        | none => simp [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix] at hspec
        | some b =>
            simp only [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix, List.cons.injEq] at hspec
            simp [h0, hspec.1]
      · simp [h0] at hspec

/-- Canonical `Type 0` medium-fan-in pointer-pair language on self-delimiting binary words:
accepts well-formed pairs `pairWord x y` with equal components (`x = y`). -/
def hr15PointerPairLang (u : PNP.HeytingRefutationLattice.Word) : Bool :=
  PNP.HeytingRefutationLattice.isPairWord u &&
    (PNP.HeytingRefutationLattice.fstWord u == PNP.HeytingRefutationLattice.sndWord u)

/-- Canonical `Type 0` medium-fan-in pair-normalizing transducer on `Word`: swaps well-formed pairs
and duplicates unpaired words into self-paired fixed points of `hr15PointerPairLang`. -/
def hr15NormalizePair (u : PNP.HeytingRefutationLattice.Word) : PNP.HeytingRefutationLattice.Word :=
  if PNP.HeytingRefutationLattice.isPairWord u then
    PNP.HeytingRefutationLattice.pairWord
      (PNP.HeytingRefutationLattice.sndWord u)
      (PNP.HeytingRefutationLattice.fstWord u)
  else
    PNP.HeytingRefutationLattice.pairWord u u

/-- **`Section 2` Physical Clocked `Type 0` `BinaryMachine` Realizations:**
Constructive polynomial-time `BinaryMachine` decider (`BMDecidableInP hr15PointerPairLang`) and
transducer (`BMPolyTimeFn hr15NormalizePair`) over `PNP.HeytingFPBinaryBridge`, choice-free. -/
theorem hr15_type0_binaryMachine_witnesses :
    PNP.HeytingFPBinaryBridge.BMDecidableInP hr15PointerPairLang ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn hr15NormalizePair ∧
    (∀ u : PNP.HeytingRefutationLattice.Word,
      hr15PointerPairLang u = true → hr15NormalizePair u = u) ∧
    (∀ u : PNP.HeytingRefutationLattice.Word,
      PNP.HeytingRefutationLattice.isPairWord u = false →
      hr15PointerPairLang (hr15NormalizePair u) = true) := by
  have hdec_fn : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun u => [hr15PointerPairLang u]) := by
    refine (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_iteBool
      PNP.HeytingFPBinaryBridge.bmPolyTimeFn_isPairWord
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_eq
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_fst
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd)
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_const [false])).of_eq fun u => ?_
    dsimp only [hr15PointerPairLang]
    cases PNP.HeytingRefutationLattice.isPairWord u <;> rfl
  have hnorm_fn : PNP.HeytingFPBinaryBridge.BMPolyTimeFn hr15NormalizePair :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_iteBool
      PNP.HeytingFPBinaryBridge.bmPolyTimeFn_isPairWord
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_pair
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_fst)
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_pair
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_id
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_id)
  refine ⟨bmPolyTimeBool_to_bmDecidableInP hdec_fn, hnorm_fn, ?_, ?_⟩
  · intro u hu
    dsimp only [hr15PointerPairLang] at hu
    rw [Bool.and_eq_true, beq_iff_eq] at hu
    have hpair : PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.fstWord u)
        (PNP.HeytingRefutationLattice.sndWord u) = u := by
      simpa [PNP.HeytingRefutationLattice.isPairWord, beq_iff_eq] using hu.1
    rw [← hu.2] at hpair
    dsimp only [hr15NormalizePair]
    simp only [hu.1, ↓reduceIte, ← hu.2, hpair]
  · intro u hu
    simp only [hr15NormalizePair, hr15PointerPairLang, hu, Bool.false_eq_true, ↓reduceIte,
      PNP.HeytingRefutationLattice.isPairWord_pairWord,
      PNP.HeytingRefutationLattice.fstWord_pairWord,
      PNP.HeytingRefutationLattice.sndWord_pairWord, beq_self_eq_true]
    rfl

end Type0Witnesses

end PNP.HR15CrossModelBridgesTheorem
