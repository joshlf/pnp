/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Lee02BMMToCFGParsingTheorem
import PNP.FM71CircuitAndComplexityTheorem
import PNP.EditDistanceSETHAndKCliqueCFGCore
import PNP.HypercliqueAndFineGrainedCryptoAtlas
import PNP.CFGParsingBMMValiant75Lee02Atlas

/-!
# Clocked Gate-Charged Repair for Lee (`2002`) CFG Parsing and `BMM`

This module provides an additive, zero-tracked-edit soundness audit and clocked circuit repair for
the unclocked `CFGCParser` and `BMMSolver` abstractions in `PNP.Lee02BMMToCFGParsingTheorem`
(**Lillian Lee**, *J. ACM* 49(1):1–15, 2002, `https://doi.org/10.1145/505241.505242`; *ACL 1997*,
pp. 9–15, `https://doi.org/10.3115/976909.979619`), preserving `PNP.FM71CircuitAndComplexityTheorem`
(`https://doi.org/10.1109/swat.1971.4`) and `PNP.Val75CNFNonAssocClosureCore`
(`https://doi.org/10.1016/s0022-0000(75)80046-8`) completely untouched:

1. **Refutations of Unclocked `cost = 0` Legacy Predicates (`Section 1`):**
   - `vacuousCFGCParserZeroCost` (`cost := fun _ _ => 0`) witnesses
     `Lee02BMMToCFGParsingTheorem.HasSubcubicCFGCParser` and
     `Lee02BMMToCFGParsingTheorem.HasPolyGrammarSubcubicCFGCParser c` for every `c : ℝ`.
   - `vacuousBMMSolverZeroCost` (`cost := fun _ _ => 0`) witnesses
     `Lee02BMMToCFGParsingTheorem.HasSubcubicBMM`, collapsing
     `HasSubcubicCFGCParser ↔ HasSubcubicBMM` into an unconditional `True ↔ True` tautology.

2. **Gate-Charged Straight-Line `Type 0` Carriers & Anti-Collapse (`Section 2`):**
   - `ClockedBMMSolver` packages concrete straight-line Boolean circuits `FM71.BmmCirc m` where
     operation cost is the exact gate count `(circ m).gates.length` of the circuit evaluating
     `bmmMul`.
   - Proves `clockedBMMSolver_gateCount_ge_input_size` (`2 * m² ≤ gateCount m` for `1 ≤ m`) via
     input-wire sensitivity, constructs the cubic `naiveSchoolbookBMMSolver` (`m³ ≤ gateCount m`),
     and refutes subcubic bounds `(gateCount m) ^ 100 ≤ C ^ 100 * m ^ 299` on schoolbook `BMM`.
   - `ClockedCFGCParser` packages straight-line Boolean circuits over sparse binary-encoded
     CNF rule lists `(binRules, termRules, w)` and is inhabited constructively by
     `cykClockedCFGCParser`.
   - Subcubic complexity is expressed cleanly via pure `Nat` rational exponents `(num, den)`
     (`HasClockedBMMExp`, `HasClockedSubcubicBMM`, `HasClockedSubcubicCFGCParserExp`,
     `HasClockedSubcubicCFGCParser`), proved equivalent to `FM71.HasSubcubicBmmCirc`.

3. **Constructive Lee (`2002`) Reduction & Caller Bridges (`Sections 3–4`):**
   - Compiles `leeGrammar` and `leeString (leeEll m)` into `rewireBoolGates` over a
     `ClockedCFGCParser` circuit with zero added gates, proving
     `HasClockedSubcubicCFGCParserExp num den → HasClockedBMMExp (2 * num - 1) (6 * den)` and
     `HasClockedSubcubicCFGCParser → HasClockedSubcubicBMM ∧ FM71.HasSubcubicBmmCirc`.
   - Re-anchors callers in `EditDistanceSETHAndKCliqueCFGCore`, `HypercliqueAndFineGrainedCryptoAtlas`,
     and `CFGParsingBMMValiant75Lee02Atlas` without modifying any upstream file.
-/

set_option autoImplicit false

namespace PNP.ClockedLee02CFGParsingAndBMMRepairCore

open PNP.Val75CNFNonAssocClosureCore
open PNP.Val75SubcubicDivideConquerCore
open PNP.Lee02BMMToCFGParsingTheorem
open PNP.FM71 hiding BoolMat bmmMul padBoolMat

/-! ## Section 1: Refutations of `cost = 0` Legacy `CFGCParser` and `BMMSolver` -/

section LegacyRefutations

/-- Vacuous zero-cost `CFGCParser`: computes `nonAssocClosure G (initWordMat G w)` while
declaring `cost := 0` on every grammar and input word. -/
noncomputable def vacuousCFGCParserZeroCost : CFGCParser where
  parse G w := nonAssocClosure G (initWordMat G w)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
  correct _ _ := rfl

/-- `vacuousCFGCParserZeroCost` declares zero cost on every grammar and word. -/
theorem vacuousCFGCParserZeroCost_cost_eq_zero {Alpha V : Type} [Fintype V] [Fintype Alpha]
    [DecidableEq V] [DecidableEq Alpha] (G : CNFGrammar Alpha V) (w : List Alpha) :
    vacuousCFGCParserZeroCost.cost G w = 0 := rfl

/-- Refutation of `HasPolyGrammarSubcubicCFGCParser c`: holds unconditionally for every `c : ℝ`
via `vacuousCFGCParserZeroCost` (`C = 0`, `ε = 1`). -/
theorem lee02_legacy_hasPolyGrammarSubcubicCFGCParser_vacuous (c : ℝ) :
    HasPolyGrammarSubcubicCFGCParser c := by
  refine ⟨vacuousCFGCParserZeroCost, 0, 1, le_rfl, zero_lt_one, ?_⟩
  intro Alpha V _ _ _ _ G w
  simp [vacuousCFGCParserZeroCost]

/-- Refutation of `HasSubcubicCFGCParser`: holds unconditionally via `cost = 0`. -/
theorem lee02_legacy_hasSubcubicCFGCParser_vacuous : HasSubcubicCFGCParser :=
  lee02_legacy_hasPolyGrammarSubcubicCFGCParser_vacuous 1

/-- Vacuous zero-cost `BMMSolver`: computes `bmmMul` while declaring `cost := 0`. -/
def vacuousBMMSolverZeroCost : BMMSolver where
  solve A B := bmmMul A B
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl
  correct _ _ := rfl

/-- `vacuousBMMSolverZeroCost` declares zero cost on all matrix pairs. -/
theorem vacuousBMMSolverZeroCost_cost_eq_zero {m : Nat} (A B : BoolMat m) :
    vacuousBMMSolverZeroCost.cost A B = 0 := rfl

/-- Refutation of `HasSubcubicBMM`: holds unconditionally at `C = 0`, `ω = 2` via
`vacuousBMMSolverZeroCost`. -/
theorem lee02_legacy_hasSubcubicBMM_vacuous : HasSubcubicBMM := by
  refine ⟨vacuousBMMSolverZeroCost, 0, 2, le_rfl, le_rfl, by norm_num, ?_⟩
  intro m _hm A B
  simp only [vacuousBMMSolverZeroCost, zero_mul, le_refl]

/-- Combined refutation showing that both sides of `HasSubcubicCFGCParser ↔ HasSubcubicBMM` in
`PNP.Lee02BMMToCFGParsingTheorem` are unconditionally `True` at `cost = 0`. -/
theorem lee02_legacy_equivalence_vacuous_collapse :
    Nonempty CFGCParser ∧
    Nonempty BMMSolver ∧
    HasSubcubicCFGCParser ∧
    HasSubcubicBMM ∧
    (∀ c : ℝ, HasPolyGrammarSubcubicCFGCParser c) ∧
    (HasSubcubicCFGCParser ↔ HasSubcubicBMM) :=
  ⟨⟨vacuousCFGCParserZeroCost⟩, ⟨vacuousBMMSolverZeroCost⟩,
   lee02_legacy_hasSubcubicCFGCParser_vacuous,
   lee02_legacy_hasSubcubicBMM_vacuous,
   lee02_legacy_hasPolyGrammarSubcubicCFGCParser_vacuous,
   ⟨fun _ => lee02_legacy_hasSubcubicBMM_vacuous,
    fun _ => lee02_legacy_hasSubcubicCFGCParser_vacuous⟩⟩

end LegacyRefutations

/-! ## Section 2: Straight-Line `BoolGate` Helpers, Clocked `BMM`, and Anti-Collapse -/

section BoolGateHelpers

private theorem fm71_bmmMul_eq {m : Nat} (A B : BoolMat m) :
    FM71.bmmMul A B = bmmMul A B := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [FM71.bmmMul_iff, bmmMul_eq_true_iff]

/-- Output wire evaluation depends only on input wires actually occurring as `.input w` in
`gates`. -/
theorem evalBoolGate_eq_of_not_mem_input {m : Nat} (gates : List (BoolGate m))
    {w : Fin m} (hnot : BoolGate.input w ∉ gates) {x y : Fin m → Bool}
    (hxy : ∀ v : Fin m, v ≠ w → x v = y v) :
    ∀ t : Nat, evalBoolGate gates x t = evalBoolGate gates y t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [evalBoolGate, evalBoolGate]
    cases hg : gates[t]? with
    | none => rfl
    | some gate =>
      cases gate with
      | input i =>
        have hmem : BoolGate.input i ∈ gates := List.mem_of_getElem? hg
        have hne : i ≠ w := fun heq => hnot (heq ▸ hmem)
        exact hxy i hne
      | const _ => rfl
      | not u =>
        by_cases hu : u < t
        · simp [hu, ih u hu]
        · simp [hu]
      | and u v =>
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp [hu, hv, ih u hu, ih v hv]
          · simp [hu, hv]
        · simp [hu]
      | or u v =>
        by_cases hu : u < t
        · by_cases hv : v < t
          · simp [hu, hv, ih u hu, ih v hv]
          · simp [hu, hv]
        · simp [hu]

/-- Every input wire `leftMatIdx i k` (`i, k : Fin m`) must appear in `C.gates` whenever
`1 ≤ m` and `C.Computes`. -/
theorem bmmCirc_mem_leftInput {m : Nat} (hm : 1 ≤ m) {C : BmmCirc m}
    (hC : C.Computes) (i k : Fin m) :
    BoolGate.input (leftMatIdx i k) ∈ C.gates := by
  by_contra hnot
  let j0 : Fin m := ⟨0, hm⟩
  let A1 : BoolMat m := fun r c => decide (r = i ∧ c = k)
  let A0 : BoolMat m := fun _ _ => false
  let B : BoolMat m := fun r c => decide (r = k ∧ c = j0)
  have hagree : ∀ v : Fin (2 * (m * m)), v ≠ leftMatIdx i k →
      encodePairMat A1 B v = encodePairMat A0 B v := by
    intro v hne
    by_cases hv : v.val < m * m
    · simp only [encodePairMat, hv, ↓reduceDIte, encodeSingleMat]
      have hne_pair : (matRow ⟨v.val, hv⟩, matCol ⟨v.val, hv⟩) ≠ (i, k) := by
        intro heq
        apply hne
        apply Fin.ext
        have hr : matRow ⟨v.val, hv⟩ = i := congrArg Prod.fst heq
        have hc : matCol ⟨v.val, hv⟩ = k := congrArg Prod.snd heq
        simp only [leftMatIdx, matIdx]
        have hdm := Nat.div_add_mod v.val m
        have hrval : v.val / m = i.val := congrArg Fin.val hr
        have hcval : v.val % m = k.val := congrArg Fin.val hc
        rw [← hrval, ← hcval, Nat.mul_comm (v.val / m) m]
        exact hdm.symm
      simp only [A1, A0, decide_eq_false_iff_not]
      intro hpair
      exact hne_pair (Prod.ext hpair.1 hpair.2)
    · simp only [encodePairMat, hv, ↓reduceDIte]
  have hev := evalBoolGate_eq_of_not_mem_input C.gates hnot hagree (C.out i j0)
  rw [hC A1 B i j0, hC A0 B i j0, fm71_bmmMul_eq, fm71_bmmMul_eq] at hev
  have ht : bmmMul A1 B i j0 = true := by
    rw [bmmMul_eq_true_iff]
    exact ⟨k, by simp [A1], by simp [B]⟩
  have hf : bmmMul A0 B i j0 = false := by
    cases h : bmmMul A0 B i j0 with
    | false => rfl
    | true =>
      rw [bmmMul_eq_true_iff] at h
      obtain ⟨_, hk, _⟩ := h
      simp [A0] at hk
  rw [ht, hf] at hev
  exact Bool.noConfusion hev

/-- Every input wire `rightMatIdx k j` (`k, j : Fin m`) must appear in `C.gates` whenever
`1 ≤ m` and `C.Computes`. -/
theorem bmmCirc_mem_rightInput {m : Nat} (hm : 1 ≤ m) {C : BmmCirc m}
    (hC : C.Computes) (k j : Fin m) :
    BoolGate.input (rightMatIdx k j) ∈ C.gates := by
  by_contra hnot
  let i0 : Fin m := ⟨0, hm⟩
  let A : BoolMat m := fun r c => decide (r = i0 ∧ c = k)
  let B1 : BoolMat m := fun r c => decide (r = k ∧ c = j)
  let B0 : BoolMat m := fun _ _ => false
  have hagree : ∀ v : Fin (2 * (m * m)), v ≠ rightMatIdx k j →
      encodePairMat A B1 v = encodePairMat A B0 v := by
    intro v hne
    by_cases hv : v.val < m * m
    · simp only [encodePairMat, hv, ↓reduceDIte]
    · simp only [encodePairMat, hv, ↓reduceDIte, encodeSingleMat]
      have hne_pair :
          (matRow ⟨v.val - m * m, by omega⟩, matCol ⟨v.val - m * m, by omega⟩) ≠ (k, j) := by
        intro heq
        apply hne
        apply Fin.ext
        have hr : matRow ⟨v.val - m * m, by omega⟩ = k := congrArg Prod.fst heq
        have hc : matCol ⟨v.val - m * m, by omega⟩ = j := congrArg Prod.snd heq
        simp only [rightMatIdx, matIdx]
        have hdm := Nat.div_add_mod (v.val - m * m) m
        have hrval : (v.val - m * m) / m = k.val := congrArg Fin.val hr
        have hcval : (v.val - m * m) % m = j.val := congrArg Fin.val hc
        rw [← hrval, ← hcval, Nat.mul_comm ((v.val - m * m) / m) m, hdm]
        exact (Nat.add_sub_cancel' (Nat.le_of_not_lt hv)).symm
      simp only [B1, B0, decide_eq_false_iff_not]
      intro hpair
      exact hne_pair (Prod.ext hpair.1 hpair.2)
  have hev := evalBoolGate_eq_of_not_mem_input C.gates hnot hagree (C.out i0 j)
  rw [hC A B1 i0 j, hC A B0 i0 j, fm71_bmmMul_eq, fm71_bmmMul_eq] at hev
  have ht : bmmMul A B1 i0 j = true := by
    rw [bmmMul_eq_true_iff]
    exact ⟨k, by simp [A], by simp [B1]⟩
  have hf : bmmMul A B0 i0 j = false := by
    cases h : bmmMul A B0 i0 j with
    | false => rfl
    | true =>
      rw [bmmMul_eq_true_iff] at h
      obtain ⟨_, _, hk⟩ := h
      simp [B0] at hk
  rw [ht, hf] at hev
  exact Bool.noConfusion hev

private theorem length_ge_of_nodup_sub {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, ys, hnd, hsub => by
    have hcons := List.nodup_cons.mp hnd
    have hmem : a ∈ ys := hsub a List.mem_cons_self
    have hfilt : (ys.filter (fun z => decide (z ≠ a))).length < ys.length := by
      clear hnd hsub
      induction ys with
      | nil => cases hmem
      | cons y ys ih =>
        by_cases hy : y = a
        · subst hy
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.length_cons]
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)
        · rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd rfl hy
          · simp only [List.filter_cons, decide_eq_true hy, ↓reduceIte, List.length_cons]
            exact Nat.succ_lt_succ (ih htl)
    have ih := length_ge_of_nodup_sub hcons.2 (ys := ys.filter (fun z => decide (z ≠ a)))
      fun z hz => List.mem_filter.mpr ⟨hsub z (List.mem_cons_of_mem _ hz),
        decide_eq_true fun heq => hcons.1 (heq ▸ hz)⟩
    simp only [List.length_cons]
    omega

/-- Unconditional anti-collapse lower bound: every valid `BmmCirc m` (`1 ≤ m`) contains at
least `2 * (m * m)` gates (`0`-cost circuits are impossible). -/
theorem bmmCirc_gateCount_ge_two_mul_sq {m : Nat} (hm : 1 ≤ m) {C : BmmCirc m}
    (hC : C.Computes) : 2 * (m * m) ≤ C.gates.length := by
  let inputs : List (BoolGate (2 * (m * m))) :=
    (List.finRange (2 * (m * m))).map BoolGate.input
  have hnd : inputs.Nodup :=
    List.Nodup.map (fun _ _ h => BoolGate.input.inj h) (List.nodup_finRange _)
  have hsub : ∀ g ∈ inputs, g ∈ C.gates := by
    intro g hg
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
    by_cases hv : v.val < m * m
    · let idx : Fin (m * m) := ⟨v.val, hv⟩
      have hv_eq : v = leftMatIdx (matRow idx) (matCol idx) := by
        apply Fin.ext
        simp only [leftMatIdx, matIdx, matRow, matCol, idx]
        have hdm := Nat.div_add_mod v.val m
        rw [Nat.mul_comm (v.val / m) m]
        exact hdm.symm
      rw [hv_eq]
      exact bmmCirc_mem_leftInput hm hC (matRow idx) (matCol idx)
    · let idx : Fin (m * m) := ⟨v.val - m * m, by omega⟩
      have hv_eq : v = rightMatIdx (matRow idx) (matCol idx) := by
        apply Fin.ext
        simp only [rightMatIdx, matIdx, matRow, matCol, idx]
        have hdm := Nat.div_add_mod (v.val - m * m) m
        rw [Nat.mul_comm ((v.val - m * m) / m) m, hdm]
        exact (Nat.add_sub_cancel' (Nat.le_of_not_lt hv)).symm
      rw [hv_eq]
      exact bmmCirc_mem_rightInput hm hC (matRow idx) (matCol idx)
  have hle := length_ge_of_nodup_sub hnd hsub
  simpa [inputs] using hle

/-- A straight-line gate-charged `Type 0` Boolean matrix multiplication solver: each dimension `m`
is realized by an explicit `FM71.BmmCirc m` whose operation cost is its exact gate count
`(circ m).gates.length`. -/
structure ClockedBMMSolver where
  -- Explicit Boolean circuit for `m × m` BMM.
  circ : ∀ m : Nat, BmmCirc m
  -- Exact correctness against `bmmMul`.
  computes : ∀ m : Nat, (circ m).Computes

/-- Gate count (exact circuit cost) of a `ClockedBMMSolver` at dimension `m`. -/
def ClockedBMMSolver.gateCount (S : ClockedBMMSolver) (m : Nat) : Nat :=
  (S.circ m).gates.length

/-- Every `ClockedBMMSolver` requires at least `2 * m²` gates at dimension `m ≥ 1`. -/
theorem clockedBMMSolver_gateCount_ge_input_size (S : ClockedBMMSolver) {m : Nat} (hm : 1 ≤ m) :
    2 * (m * m) ≤ S.gateCount m :=
  bmmCirc_gateCount_ge_two_mul_sq hm (S.computes m)

/-- A `ClockedBMMSolver` runs within rational exponent `(3 * den - num) / den` when
`gateCount m ^ den ≤ C ^ den * m ^ (3 * den - num)` for all `1 ≤ m`. -/
def HasClockedBMMExp (num den : Nat) : Prop :=
  0 < den ∧ num ≤ 3 * den ∧
    ∃ (S : ClockedBMMSolver) (C : Nat),
      ∀ m : Nat, 1 ≤ m → (S.gateCount m) ^ den ≤ C ^ den * m ^ (3 * den - num)

/-- Existence of a strictly subcubic gate-charged Boolean matrix multiplication solver
(rational exponent `3 - num / den < 3` with `0 < num`). -/
def HasClockedSubcubicBMM : Prop :=
  ∃ num den : Nat, 0 < num ∧ HasClockedBMMExp num den

/-- Any `ClockedBMMSolver` achieving `HasClockedBMMExp num den` with `0 < num` automatically
satisfies `num ≤ den` (i.e. `2 ≤ 3 - num / den < 3`), because `2 * m² ≤ gateCount m`. -/
theorem hasClockedBMMExp_num_le_den {num den : Nat} (_hnum : 0 < num)
    (h : HasClockedBMMExp num den) : num ≤ den := by
  rcases h with ⟨hden, _, S, C, hbound⟩
  by_contra hlt
  have hgt : den < num := Nat.lt_of_not_le hlt
  have hexp : 3 * den - num ≤ 2 * den - 1 := by omega
  let m := C ^ den + 2
  have hm : 1 ≤ m := by omega
  have h1 := Nat.pow_le_pow_left (clockedBMMSolver_gateCount_ge_input_size S hm) den
  have h2 := hbound m hm
  have h3 : m ^ (3 * den - num) ≤ m ^ (2 * den - 1) :=
    Nat.pow_le_pow_right hm hexp
  have h4 : (2 * (m * m)) ^ den = 2 ^ den * m ^ (2 * den) := by
    rw [mul_pow, ← pow_two, ← pow_mul]
  have h5 : m ^ (2 * den) = m * m ^ (2 * den - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have hle : 2 ^ den * (m * m ^ (2 * den - 1)) ≤ C ^ den * m ^ (2 * den - 1) := by
    calc 2 ^ den * (m * m ^ (2 * den - 1))
        = (2 * (m * m)) ^ den := by rw [h4, h5]
      _ ≤ (S.gateCount m) ^ den := h1
      _ ≤ C ^ den * m ^ (3 * den - num) := h2
      _ ≤ C ^ den * m ^ (2 * den - 1) := Nat.mul_le_mul_left _ h3
  have hpos_p : 0 < m ^ (2 * den - 1) := Nat.pow_pos hm
  have hcm : 2 ^ den * m ≤ C ^ den := by
    have hmul : 2 ^ den * m * m ^ (2 * den - 1) ≤ C ^ den * m ^ (2 * den - 1) := by
      simpa [Nat.mul_assoc] using hle
    exact Nat.le_of_mul_le_mul_right hmul hpos_p
  have h2pos : 1 ≤ 2 ^ den := Nat.one_le_two_pow
  have hm_le : m ≤ 2 ^ den * m := Nat.le_mul_of_pos_left m h2pos
  omega

/-- Exact bidirectional equivalence between `HasClockedSubcubicBMM` and `FM71.HasSubcubicBmmCirc`. -/
theorem hasClockedSubcubicBMM_iff_fm71_hasSubcubicBmmCirc :
    HasClockedSubcubicBMM ↔ FM71.HasSubcubicBmmCirc := by
  constructor
  · rintro ⟨num, den, hnum, hden, _, S, C, hbound⟩
    have hle_den := hasClockedBMMExp_num_le_den hnum ⟨hden, by omega, S, C, hbound⟩
    refine ⟨3 * den - num, den, hden, by omega, by omega,
      ⟨C ^ den, S.circ, S.computes, hbound⟩⟩
  · rintro ⟨p, q, hq, hpq, hlt, C, circ, hcomp, hbound⟩
    refine ⟨3 * q - p, q, by omega, hq, by omega, ⟨circ, hcomp⟩, C + 1, fun m hm => ?_⟩
    have hC_le : C ≤ (C + 1) ^ q :=
      le_trans (Nat.le_succ C) (Nat.le_self_pow (Nat.ne_of_gt hq) (C + 1))
    have hsub : 3 * q - (3 * q - p) = p := by omega
    rw [hsub]
    exact le_trans (hbound m hm) (Nat.mul_le_mul_right _ hC_le)

end BoolGateHelpers

/-! ### Explicit `O(m³)` Schoolbook `ClockedBMMSolver` and Subcubic Refutation -/

section SchoolbookBMM

/-- Append gates computing the scalar inner product `⋁_{k < m} (A_{i, k} ∧ B_{k, j})` onto `acc`,
returning the extended gate list and the index of the output gate. -/
def appendInnerProdGates {m : Nat} (i j : Fin m) :
    Nat → List (BoolGate (2 * (m * m))) → List (BoolGate (2 * (m * m))) × ℕ
  | 0, acc => (acc ++ [.const false], acc.length)
  | k + 1, acc =>
    let prev := appendInnerProdGates i j k acc
    let gA := prev.1.length
    let gB := gA + 1
    let gAnd := gB + 1
    let gOr := gAnd + 1
    if hk' : k < m then
      let kFin : Fin m := ⟨k, hk'⟩
      (prev.1 ++
        [.input (leftMatIdx i kFin), .input (rightMatIdx kFin j),
         .and gA gB, .or prev.2 gAnd], gOr)
    else
      (prev.1 ++ [.const false, .const false, .const false, .or prev.2 (gA + 2)], gOr)

private theorem appendInnerProdGates_out_lt {m : Nat} (i j : Fin m) :
    ∀ k acc, (appendInnerProdGates i j k acc).2 < (appendInnerProdGates i j k acc).1.length ∧
      acc.length ≤ (appendInnerProdGates i j k acc).1.length
  | 0, acc => by simp [appendInnerProdGates]
  | k + 1, acc => by
    have ih := appendInnerProdGates_out_lt i j k acc
    dsimp only [appendInnerProdGates]
    split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem appendInnerProdGates_length {m : Nat} (i j : Fin m) :
    ∀ k acc, (appendInnerProdGates i j k acc).1.length = acc.length + 4 * k + 1
  | 0, acc => by simp [appendInnerProdGates]
  | k + 1, acc => by
    have ih := appendInnerProdGates_length i j k acc
    dsimp only [appendInnerProdGates]
    split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem appendInnerProdGates_prefix {m : Nat} (i j : Fin m) :
    ∀ (k : Nat) (acc : List (BoolGate (2 * (m * m)))) {t : Nat}, t < acc.length →
      ∀ x, evalBoolGate (appendInnerProdGates i j k acc).1 x t = evalBoolGate acc x t
  | 0, acc, t, ht, x => by
    dsimp only [appendInnerProdGates]
    exact evalBoolGate_append_left acc [.const false] x t ht
  | k + 1, acc, t, ht, x => by
    have ih := appendInnerProdGates_prefix i j k acc ht x
    have hlt := lt_of_lt_of_le ht (appendInnerProdGates_out_lt i j k acc).2
    dsimp only [appendInnerProdGates]
    split_ifs
    · rw [evalBoolGate_append_left _ _ x t hlt, ih]
    · rw [evalBoolGate_append_left _ _ x t hlt, ih]

private theorem evalBoolGate_append_innerProd {m : Nat} (i j : Fin m) (A B : BoolMat m) :
    ∀ (k : Nat) (acc : List (BoolGate (2 * (m * m)))) (hk : k ≤ m),
      evalBoolGate (appendInnerProdGates i j k acc).1 (encodePairMat A B)
        (appendInnerProdGates i j k acc).2 =
        (List.finRange k).any (fun t =>
          A i ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ &&
          B ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ j) := by
  intro k acc hk
  induction k generalizing acc with
  | zero =>
    dsimp only [appendInnerProdGates]
    rw [evalBoolGate, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  | succ k ih =>
    have hkm : k < m := hk
    have ih' := ih acc (Nat.le_of_lt hk)
    let prev := appendInnerProdGates i j k acc
    have hp_lt : prev.2 < prev.1.length := (appendInnerProdGates_out_lt i j k acc).1
    dsimp only [appendInnerProdGates]
    simp only [hkm, ↓reduceDIte]
    set gA := prev.1.length
    set gB := gA + 1
    set gAnd := gB + 1
    set gOr := gAnd + 1
    let tail : List (BoolGate (2 * (m * m))) :=
      [.input (leftMatIdx i ⟨k, hkm⟩), .input (rightMatIdx ⟨k, hkm⟩ j),
       .and gA gB, .or prev.2 gAnd]
    have hlen_gt : prev.2 < gOr := by dsimp only [gOr, gAnd, gB, gA]; omega
    have hevOr : evalBoolGate (prev.1 ++ tail) (encodePairMat A B) gOr =
        (evalBoolGate (prev.1 ++ tail) (encodePairMat A B) prev.2 ||
         evalBoolGate (prev.1 ++ tail) (encodePairMat A B) gAnd) := by
      rw [evalBoolGate, List.getElem?_append_right (by dsimp only [gOr, gAnd, gB, gA]; omega)]
      have hidx : gOr - prev.1.length = 3 := by dsimp only [gOr, gAnd, gB, gA]; omega
      rw [hidx]
      have h1 : prev.2 < gOr := hlen_gt
      have h2 : gAnd < gOr := by dsimp only [gOr, gAnd]; omega
      dsimp only [tail]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
    have hevPrev : evalBoolGate (prev.1 ++ tail) (encodePairMat A B) prev.2 =
        evalBoolGate prev.1 (encodePairMat A B) prev.2 :=
      evalBoolGate_append_left prev.1 tail _ prev.2 hp_lt
    have hevAnd : evalBoolGate (prev.1 ++ tail) (encodePairMat A B) gAnd =
        (A i ⟨k, hkm⟩ && B ⟨k, hkm⟩ j) := by
      rw [evalBoolGate, List.getElem?_append_right (by dsimp only [gAnd, gB, gA]; omega)]
      have hidx : gAnd - prev.1.length = 2 := by dsimp only [gAnd, gB, gA]; omega
      rw [hidx]
      have h1 : gA < gAnd := by dsimp only [gAnd, gB]; omega
      have h2 : gB < gAnd := by dsimp only [gAnd, gB]; omega
      dsimp only [tail]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      have hevA : evalBoolGate (prev.1 ++ tail) (encodePairMat A B) gA = A i ⟨k, hkm⟩ := by
        rw [evalBoolGate, List.getElem?_append_right (by dsimp only [gA]; omega)]
        have hia : gA - prev.1.length = 0 := by dsimp only [gA]; omega
        rw [hia]
        simp [tail, encodePairMat_left]
      have hevB : evalBoolGate (prev.1 ++ tail) (encodePairMat A B) gB = B ⟨k, hkm⟩ j := by
        rw [evalBoolGate, List.getElem?_append_right (by dsimp only [gB, gA]; omega)]
        have hib : gB - prev.1.length = 1 := by dsimp only [gB, gA]; omega
        rw [hib]
        simp [tail, encodePairMat_right]
      rw [hevA, hevB]
    rw [hevOr, hevPrev, hevAnd, ih']
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
    constructor
    · rintro (⟨t, ht⟩ | hcur)
      · exact ⟨t.castSucc, ht⟩
      · exact ⟨Fin.last k, hcur⟩
    · rintro ⟨t, ht⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t.isLt) with hlt | heq
      · left; exact ⟨⟨t.val, hlt⟩, ht⟩
      · right
        have hfin : (⟨t.val, lt_of_lt_of_le t.isLt hk⟩ : Fin m) = ⟨k, hkm⟩ := Fin.ext heq
        simpa [hfin] using ht

/-- Sequential builder emitting `appendInnerProdGates` across the first `t` matrix entries
`idx ∈ Fin (m * m)`. -/
def buildSchoolbookGates (m : Nat) :
    Nat → List (BoolGate (2 * (m * m))) × (Nat → ℕ)
  | 0 => ([], fun _ => 0)
  | t + 1 =>
    let prev := buildSchoolbookGates m t
    if ht : t < m * m then
      let i := matRow ⟨t, ht⟩
      let j := matCol ⟨t, ht⟩
      let res := appendInnerProdGates i j m prev.1
      (res.1, fun idx => if idx = t then res.2 else prev.2 idx)
    else
      prev

private theorem buildSchoolbookGates_spec (m : Nat) (A B : BoolMat m) :
    ∀ t : Nat,
      (buildSchoolbookGates m t).1.length = min t (m * m) * (4 * m + 1) ∧
      ∀ (idx : Nat) (hidx : idx < min t (m * m)),
        (buildSchoolbookGates m t).2 idx < (buildSchoolbookGates m t).1.length ∧
        evalBoolGate (buildSchoolbookGates m t).1 (encodePairMat A B)
          ((buildSchoolbookGates m t).2 idx) =
          bmmMul A B (matRow ⟨idx, lt_of_lt_of_le hidx (Nat.min_le_right _ _)⟩)
            (matCol ⟨idx, lt_of_lt_of_le hidx (Nat.min_le_right _ _)⟩) := by
  intro t
  induction t with
  | zero => simp [buildSchoolbookGates]
  | succ t ih =>
    rcases ih with ⟨hlen_ih, hspec_ih⟩
    dsimp only [buildSchoolbookGates]
    by_cases ht : t < m * m
    · simp only [ht, ↓reduceDIte]
      set i := matRow ⟨t, ht⟩
      set j := matCol ⟨t, ht⟩
      set prev := buildSchoolbookGates m t
      set res := appendInnerProdGates i j m prev.1
      have hlen_res : res.1.length = prev.1.length + 4 * m + 1 :=
        appendInnerProdGates_length i j m prev.1
      have hmin_t : min t (m * m) = t := Nat.min_eq_left (Nat.le_of_lt ht)
      have hmin_s : min (t + 1) (m * m) = t + 1 := Nat.min_eq_left ht
      refine ⟨?_, ?_⟩
      · rw [hlen_res, hlen_ih, hmin_t, hmin_s]; ring
      · intro idx hidx
        rw [hmin_s] at hidx
        by_cases hcur : idx = t
        · subst hcur
          simp only [↓reduceIte]
          refine ⟨(appendInnerProdGates_out_lt i j m prev.1).1, ?_⟩
          rw [evalBoolGate_append_innerProd i j A B m prev.1 le_rfl]
          apply Bool.eq_iff_iff.mpr
          rw [List.any_eq_true, bmmMul_eq_true_iff]
          constructor
          · rintro ⟨k, _, hk⟩
            exact ⟨k, by simpa using hk⟩
          · rintro ⟨k, hk1, hk2⟩
            exact ⟨k, List.mem_finRange k, by simpa using ⟨hk1, hk2⟩⟩
        · have hne : idx ≠ t := hcur
          have hlt_t : idx < min t (m * m) := by rw [hmin_t]; omega
          obtain ⟨hlt_prev, hev_prev⟩ := hspec_ih idx hlt_t
          simp only [hne, ↓reduceIte]
          refine ⟨lt_of_lt_of_le hlt_prev (appendInnerProdGates_out_lt i j m prev.1).2, ?_⟩
          rw [appendInnerProdGates_prefix i j m prev.1 hlt_prev (encodePairMat A B)]
          exact hev_prev
    · simp only [ht, ↓reduceDIte]
      have hmin : min (t + 1) (m * m) = min t (m * m) := by
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      refine ⟨by rwa [hmin], fun idx hidx => hspec_ih idx (hmin ▸ hidx)⟩

/-- Explicit cubic schoolbook Boolean matrix multiplication circuit (`naiveSchoolbookBmmCirc m`). -/
def naiveSchoolbookBmmCirc (m : Nat) : BmmCirc m where
  gates := if m = 0 then [.const false] else (buildSchoolbookGates m (m * m)).1
  out i j := (buildSchoolbookGates m (m * m)).2 (matIdx i j).val
  out_lt i j := by
    by_cases hm : m = 0
    · subst hm; exact absurd i.isLt (Nat.not_lt_zero _)
    · simp only [hm, ↓reduceIte]
      have hlt : (matIdx i j).val < min (m * m) (m * m) := by
        rw [Nat.min_self]; exact (matIdx i j).isLt
      exact ((buildSchoolbookGates_spec m (fun _ _ => false) (fun _ _ => false) (m * m)).2
        (matIdx i j).val hlt).1

/-- Exact gate count of `naiveSchoolbookBmmCirc m`: `(4 * m + 1) * m²` for `1 ≤ m`. -/
theorem naiveSchoolbookBmmCirc_size {m : Nat} (hm : 1 ≤ m) :
    (naiveSchoolbookBmmCirc m).gates.length = (m * m) * (4 * m + 1) := by
  have hm0 : m ≠ 0 := by omega
  simp only [naiveSchoolbookBmmCirc, hm0, ↓reduceIte]
  have h := (buildSchoolbookGates_spec m (fun _ _ => false) (fun _ _ => false) (m * m)).1
  rwa [Nat.min_self] at h

/-- `naiveSchoolbookBmmCirc m` computes `bmmMul` exactly for every `m`. -/
theorem naiveSchoolbookBmmCirc_computes (m : Nat) : (naiveSchoolbookBmmCirc m).Computes := by
  intro A B i j
  by_cases hm : m = 0
  · subst hm; exact absurd i.isLt (Nat.not_lt_zero _)
  · simp only [naiveSchoolbookBmmCirc, hm, ↓reduceIte]
    have hlt : (matIdx i j).val < min (m * m) (m * m) := by
      rw [Nat.min_self]; exact (matIdx i j).isLt
    have hev := ((buildSchoolbookGates_spec m A B (m * m)).2 (matIdx i j).val hlt).2
    rw [fm71_bmmMul_eq]
    simpa [matRow_matIdx, matCol_matIdx] using hev

/-- Genuine cubic `ClockedBMMSolver` backed by `naiveSchoolbookBmmCirc`. -/
def naiveSchoolbookBMMSolver : ClockedBMMSolver where
  circ := naiveSchoolbookBmmCirc
  computes := naiveSchoolbookBmmCirc_computes

/-- Cubic gate-count lower bound `m³ ≤ naiveSchoolbookBMMSolver.gateCount m` for all `m ≥ 1`. -/
theorem naiveSchoolbookBMMSolver_gateCount_ge_cube {m : Nat} (hm : 1 ≤ m) :
    m ^ 3 ≤ naiveSchoolbookBMMSolver.gateCount m := by
  change m ^ 3 ≤ (naiveSchoolbookBmmCirc m).gates.length
  rw [naiveSchoolbookBmmCirc_size hm]
  have hle : m ≤ 4 * m + 1 := by omega
  calc m ^ 3 = (m * m) * m := by ring
    _ ≤ (m * m) * (4 * m + 1) := Nat.mul_le_mul_left _ hle

/-- **Negative Control (Clean Universal Form):** `naiveSchoolbookBMMSolver` violates every
subcubic rational bound `(num, den)` (`0 < num`, `0 < den`) at `m = C ^ den + 2`. -/
theorem naiveSchoolbookBMMSolver_violates_subcubic {num den : Nat}
    (hnum : 0 < num) (hden : 0 < den) (C : Nat) :
    ¬ (∀ m : Nat, 1 ≤ m →
        (naiveSchoolbookBMMSolver.gateCount m) ^ den ≤ C ^ den * m ^ (3 * den - num)) := by
  intro hall
  let m := C ^ den + 2
  have hm : 1 ≤ m := by omega
  have hbound := hall m hm
  have hcube := Nat.pow_le_pow_left (naiveSchoolbookBMMSolver_gateCount_ge_cube hm) den
  rw [← pow_mul] at hcube
  have hle_m : m ^ (3 * den) ≤ C ^ den * m ^ (3 * den - num) := le_trans hcube hbound
  by_cases hle : num ≤ 3 * den
  · have hsplit : 3 * den = (3 * den - num) + num := by omega
    conv_lhs at hle_m => rw [hsplit, pow_add, Nat.mul_comm]
    have hm_num : m ^ num ≤ C ^ den := Nat.le_of_mul_le_mul_right hle_m (Nat.pow_pos hm)
    have hm_le : m ≤ m ^ num := Nat.le_self_pow (Nat.ne_of_gt hnum) m
    omega
  · have hsub : 3 * den - num = 0 := by omega
    rw [hsub, pow_zero, Nat.mul_one] at hle_m
    have h1 : 1 ≤ 3 * den := by omega
    have hm_le : m ≤ m ^ (3 * den) := Nat.le_self_pow (Nat.ne_of_gt h1) m
    omega

/-- Concrete `n^(299/100)` negative control: `naiveSchoolbookBMMSolver` violates
`ops ^ 100 ≤ C ^ 100 * m ^ 299` for every `C : Nat` at `m = C ^ 100 + 2`. -/
theorem naiveSchoolbookBMMSolver_violates_299_over_100 (C : Nat) :
    ¬ (∀ m : Nat, 1 ≤ m →
        (naiveSchoolbookBMMSolver.gateCount m) ^ 100 ≤ C ^ 100 * m ^ 299) := by
  have h := naiveSchoolbookBMMSolver_violates_subcubic (num := 1) (den := 100)
    Nat.one_pos (by decide) C
  rw [show 3 * 100 - 1 = 299 from rfl] at h
  exact h

end SchoolbookBMM

/-! ## Section 3: Sparse-Grammar Straight-Line `ClockedCFGCParser` & CYK Witness -/

section ClockedCFG

/-- Binary bit-width of natural numbers `< k`, floored at `1`. -/
def bitWidth (k : Nat) : Nat :=
  Nat.clog 2 (max 2 k)

/-- `1 ≤ bitWidth k` for all `k`. -/
theorem bitWidth_pos (k : Nat) : 1 ≤ bitWidth k := by
  unfold bitWidth
  exact Nat.clog_pos (by decide) (by omega)

/-- Every `x < k` satisfies `x < 2 ^ bitWidth k`. -/
theorem lt_two_pow_bitWidth {k x : Nat} (hx : x < k) : x < 2 ^ bitWidth k := by
  unfold bitWidth
  exact lt_of_lt_of_le hx (le_trans (le_max_right 2 k) (Nat.le_pow_clog (by decide) (max 2 k)))

/-- Extract bit `b` of natural number `x`. -/
def natBit (x b : Nat) : Bool :=
  (x / 2 ^ b) % 2 == 1

/-- Reconstruct natural number from its first `w` bits. -/
def bitsToNat {w : Nat} (f : Fin w → Bool) : Nat :=
  (List.finRange w).foldr (fun b acc => 2 * acc + if f b then 1 else 0) 0

private theorem natBit_inj_aux : ∀ (w x y : Nat),
    x < 2 ^ w → y < 2 ^ w → (∀ b : Nat, b < w → natBit x b = natBit y b) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | w + 1, x, y, hx, hy, hbit => by
    have h0 := hbit 0 (Nat.zero_lt_succ w)
    simp only [natBit, pow_zero, Nat.div_one] at h0
    have hx' : x / 2 < 2 ^ w := by rw [pow_succ'] at hx; omega
    have hy' : y / 2 < 2 ^ w := by rw [pow_succ'] at hy; omega
    have hrest : ∀ b : Nat, b < w → natBit (x / 2) b = natBit (y / 2) b := by
      intro b hb
      have hb' := hbit (b + 1) (Nat.succ_lt_succ hb)
      simp only [natBit, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hb'
      exact hb'
    have hdiv := natBit_inj_aux w (x / 2) (y / 2) hx' hy' hrest
    have hmod : x % 2 = y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with hxm | hxm <;>
        rcases Nat.mod_two_eq_zero_or_one y with hym | hym <;>
        simp_all
    omega

/-- Bitwise agreement across `bitWidth k` bits implies equality for `< k`. -/
theorem eq_of_natBit_eq {k x y : Nat} (hx : x < k) (hy : y < k)
    (h : ∀ b : Fin (bitWidth k), natBit x b.val = natBit y b.val) : x = y :=
  natBit_inj_aux (bitWidth k) x y (lt_two_pow_bitWidth hx) (lt_two_pow_bitWidth hy)
    fun b hb => h ⟨b, hb⟩

/-- Input wire budget for a sparse grammar with `rBin` binary rule slots, `rTerm` terminal rule
slots, `vCard` nonterminals, `aCard` terminals, and word length `n`. -/
def cfgInputWidth (aCard vCard rBin rTerm n : Nat) : Nat :=
  let vW := bitWidth vCard
  let aW := bitWidth aCard
  rBin * (1 + 3 * vW) + rTerm * (1 + vW + aW) + n * aW

/-- Grammar-only bit-length budget `O((rBin + rTerm + 1) * (log vCard + log aCard))`. -/
def cfgGrammarBits (aCard vCard rBin rTerm : Nat) : Nat :=
  (rBin + rTerm + 1) * (3 * bitWidth vCard + bitWidth aCard + 2)

/-- `cfgInputWidth` decomposition bounds for binary-rule slots, terminal-rule slots, and word bits. -/
def binSlotBase (_aCard vCard : Nat) (idx : Nat) : Nat :=
  idx * (1 + 3 * bitWidth vCard)

/-- Base wire offset of terminal rule `idx` inside `cfgInputWidth`. -/
def termSlotBase (aCard vCard rBin : Nat) (idx : Nat) : Nat :=
  rBin * (1 + 3 * bitWidth vCard) + idx * (1 + bitWidth vCard + bitWidth aCard)

/-- Base wire offset of word position `pos` inside `cfgInputWidth`. -/
def wordSlotBase (aCard vCard rBin rTerm : Nat) (pos : Nat) : Nat :=
  rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard) +
    pos * bitWidth aCard

/-- Explicit wire assignment encoding sparse binary rules `binRules`, terminal rules `termRules`,
and input word `w` into `Fin (cfgInputWidth aCard vCard rBin rTerm n) → Bool`. -/
def encodeCFGInput (aCard vCard rBin rTerm n : Nat)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (w : Fin n → Fin aCard) :
    Fin (cfgInputWidth aCard vCard rBin rTerm n) → Bool :=
  fun wire =>
    let vW := bitWidth vCard
    let aW := bitWidth aCard
    let binBlock := rBin * (1 + 3 * vW)
    let termBlock := rTerm * (1 + vW + aW)
    if h1 : wire.val < binBlock then
      let s := 1 + 3 * vW
      have hs : 0 < s := by omega
      let idx : Fin rBin := ⟨wire.val / s, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let off := wire.val % s
      let r := binRules idx
      if off = 0 then r.1
      else if off < 1 + vW then natBit r.2.1.val (off - 1)
      else if off < 1 + 2 * vW then natBit r.2.2.1.val (off - (1 + vW))
      else natBit r.2.2.2.val (off - (1 + 2 * vW))
    else if h2 : wire.val < binBlock + termBlock then
      let rel := wire.val - binBlock
      let s := 1 + vW + aW
      have hs : 0 < s := by omega
      let idx : Fin rTerm := ⟨rel / s, Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2)⟩
      let off := rel % s
      let r := termRules idx
      if off = 0 then r.1
      else if off < 1 + vW then natBit r.2.1.val (off - 1)
      else natBit r.2.2.val (off - (1 + vW))
    else
      let rel := wire.val - (binBlock + termBlock)
      have haW : 0 < aW := bitWidth_pos aCard
      have hrel : rel < n * aW := by
        have hw : wire.val < binBlock + termBlock + n * aW := wire.isLt
        omega
      let pos : Fin n := ⟨rel / aW, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let off := rel % aW
      natBit (w pos).val off

private theorem lt_cfgInputWidth_bin (aCard vCard rBin rTerm n idx off : Nat)
    (hidx : idx < rBin) (hoff : off < 1 + 3 * bitWidth vCard) :
    binSlotBase aCard vCard idx + off < cfgInputWidth aCard vCard rBin rTerm n := by
  unfold binSlotBase cfgInputWidth
  dsimp only
  set s := 1 + 3 * bitWidth vCard
  have h1 : idx * s + off < (idx + 1) * s := by rw [Nat.succ_mul]; omega
  have h2 : (idx + 1) * s ≤ rBin * s := Nat.mul_le_mul_right s hidx
  omega

private theorem lt_cfgInputWidth_term (aCard vCard rBin rTerm n idx off : Nat)
    (hidx : idx < rTerm) (hoff : off < 1 + bitWidth vCard + bitWidth aCard) :
    termSlotBase aCard vCard rBin idx + off < cfgInputWidth aCard vCard rBin rTerm n := by
  unfold termSlotBase cfgInputWidth
  dsimp only
  set s := 1 + bitWidth vCard + bitWidth aCard
  have h1 : idx * s + off < (idx + 1) * s := by rw [Nat.succ_mul]; omega
  have h2 : (idx + 1) * s ≤ rTerm * s := Nat.mul_le_mul_right s hidx
  omega

private theorem le_cfgInputWidth_bin (aCard vCard rBin rTerm n idx off : Nat)
    (hidx : idx < rBin) (hoff : off ≤ 1 + 3 * bitWidth vCard) :
    binSlotBase aCard vCard idx + off ≤ cfgInputWidth aCard vCard rBin rTerm n := by
  unfold binSlotBase cfgInputWidth
  dsimp only
  set s := 1 + 3 * bitWidth vCard
  have h1 : idx * s + off ≤ (idx + 1) * s := by rw [Nat.succ_mul]; omega
  have h2 : (idx + 1) * s ≤ rBin * s := Nat.mul_le_mul_right s hidx
  omega

private theorem le_cfgInputWidth_term (aCard vCard rBin rTerm n idx off : Nat)
    (hidx : idx < rTerm) (hoff : off ≤ 1 + bitWidth vCard + bitWidth aCard) :
    termSlotBase aCard vCard rBin idx + off ≤ cfgInputWidth aCard vCard rBin rTerm n := by
  unfold termSlotBase cfgInputWidth
  dsimp only
  set s := 1 + bitWidth vCard + bitWidth aCard
  have h1 : idx * s + off ≤ (idx + 1) * s := by rw [Nat.succ_mul]; omega
  have h2 : (idx + 1) * s ≤ rTerm * s := Nat.mul_le_mul_right s hidx
  omega

private theorem le_cfgInputWidth_word (aCard vCard rBin rTerm n pos off : Nat)
    (hpos : pos < n) (hoff : off ≤ bitWidth aCard) :
    wordSlotBase aCard vCard rBin rTerm pos + off ≤ cfgInputWidth aCard vCard rBin rTerm n := by
  unfold wordSlotBase cfgInputWidth
  dsimp only
  set aW := bitWidth aCard
  have h1 : pos * aW + off ≤ (pos + 1) * aW := by rw [Nat.succ_mul]; omega
  have h2 : (pos + 1) * aW ≤ n * aW := Nat.mul_le_mul_right aW hpos
  omega

private theorem lt_cfgInputWidth_word (aCard vCard rBin rTerm n pos off : Nat)
    (hpos : pos < n) (hoff : off < bitWidth aCard) :
    wordSlotBase aCard vCard rBin rTerm pos + off < cfgInputWidth aCard vCard rBin rTerm n := by
  unfold wordSlotBase cfgInputWidth
  dsimp only
  set aW := bitWidth aCard
  have h1 : pos * aW + off < (pos + 1) * aW := by rw [Nat.succ_mul]; omega
  have h2 : (pos + 1) * aW ≤ n * aW := Nat.mul_le_mul_right aW hpos
  omega

private theorem div_mod_add_right {q r s : Nat} (hr : r < s) :
    (q * s + r) / s = q ∧ (q * s + r) % s = r := by
  have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hr
  have heq : q * s + r = r + s * q := by ring
  rw [heq, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

private theorem encodeCFGInput_bin_branch (aCard vCard rBin rTerm n : Nat)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (w : Fin n → Fin aCard) (wire : Fin (cfgInputWidth aCard vCard rBin rTerm n))
    (h1 : wire.val < rBin * (1 + 3 * bitWidth vCard)) :
    encodeCFGInput aCard vCard rBin rTerm n binRules termRules w wire =
      (let vW := bitWidth vCard
       let s := 1 + 3 * vW
       let idx : Fin rBin := ⟨wire.val / s, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
       let off := wire.val % s
       let r := binRules idx
       if off = 0 then r.1
       else if off < 1 + vW then natBit r.2.1.val (off - 1)
       else if off < 1 + 2 * vW then natBit r.2.2.1.val (off - (1 + vW))
       else natBit r.2.2.2.val (off - (1 + 2 * vW))) := by
  unfold encodeCFGInput; exact dite_eq_left_of_eq_true (eq_true h1)

private theorem encodeCFGInput_term_branch (aCard vCard rBin rTerm n : Nat)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (w : Fin n → Fin aCard) (wire : Fin (cfgInputWidth aCard vCard rBin rTerm n))
    (hn1 : ¬ wire.val < rBin * (1 + 3 * bitWidth vCard))
    (h2 : wire.val < rBin * (1 + 3 * bitWidth vCard) +
      rTerm * (1 + bitWidth vCard + bitWidth aCard)) :
    encodeCFGInput aCard vCard rBin rTerm n binRules termRules w wire =
      (let vW := bitWidth vCard
       let aW := bitWidth aCard
       let rel := wire.val - rBin * (1 + 3 * vW)
       let s := 1 + vW + aW
       let idx : Fin rTerm := ⟨rel / s, Nat.div_lt_of_lt_mul (by
         rw [Nat.mul_comm]; exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hn1) h2)⟩
       let off := rel % s
       let r := termRules idx
       if off = 0 then r.1
       else if off < 1 + vW then natBit r.2.1.val (off - 1)
       else natBit r.2.2.val (off - (1 + vW))) := by
  unfold encodeCFGInput
  exact (dite_eq_right_of_eq_false (eq_false hn1)).trans (dite_eq_left_of_eq_true (eq_true h2))

private theorem encodeCFGInput_word_branch (aCard vCard rBin rTerm n : Nat)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (w : Fin n → Fin aCard) (wire : Fin (cfgInputWidth aCard vCard rBin rTerm n))
    (hn1 : ¬ wire.val < rBin * (1 + 3 * bitWidth vCard))
    (hn2 : ¬ wire.val < rBin * (1 + 3 * bitWidth vCard) +
      rTerm * (1 + bitWidth vCard + bitWidth aCard)) :
    encodeCFGInput aCard vCard rBin rTerm n binRules termRules w wire =
      (let aW := bitWidth aCard
       let rel := wire.val - (rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + aW))
       have _haW : 0 < aW := bitWidth_pos aCard
       have hrel : rel < n * aW := by
         have hw := wire.isLt; unfold cfgInputWidth at hw; dsimp only at hw
         change wire.val - (rBin * (1 + 3 * bitWidth vCard) +
           rTerm * (1 + bitWidth vCard + bitWidth aCard)) < n * bitWidth aCard
         omega
       let pos : Fin n := ⟨rel / aW, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
       let off := rel % aW
       natBit (w pos).val off) := by
  unfold encodeCFGInput
  exact (dite_eq_right_of_eq_false (eq_false hn1)).trans (dite_eq_right_of_eq_false (eq_false hn2))

private theorem encodeCFGInput_bin_active (aCard vCard rBin rTerm n : Nat)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (w : Fin n → Fin aCard) (idx : Fin rBin) :
    encodeCFGInput aCard vCard rBin rTerm n binRules termRules w
      ⟨binSlotBase aCard vCard idx.val,
        lt_cfgInputWidth_bin aCard vCard rBin rTerm n idx.val 0 idx.isLt (by omega)⟩ =
      (binRules idx).1 := by
  have hs0 : 0 < 1 + 3 * bitWidth vCard := by omega
  have h1 : idx.val * (1 + 3 * bitWidth vCard) < rBin * (1 + 3 * bitWidth vCard) :=
    Nat.mul_lt_mul_of_pos_right idx.isLt hs0
  rw [show (⟨binSlotBase aCard vCard idx.val, _⟩ : Fin (cfgInputWidth aCard vCard rBin rTerm n)) =
      ⟨idx.val * (1 + 3 * bitWidth vCard),
        lt_of_lt_of_le h1 (by unfold cfgInputWidth; dsimp only; omega)⟩ from Fin.ext rfl]
  rw [encodeCFGInput_bin_branch _ _ _ _ _ _ _ _ _ h1]; dsimp only
  have hfin : ∀ p, (⟨idx.val * (1 + 3 * bitWidth vCard) / (1 + 3 * bitWidth vCard), p⟩ :
      Fin rBin) = idx := fun _ => Fin.ext (Nat.mul_div_cancel _ hs0)
  rw [Nat.mul_mod_left, hfin]
  simp only [↓reduceIte]

private theorem encodeCFGInput_bin_nt (aCard vCard rBin rTerm n : Nat)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (w : Fin n → Fin aCard) (idx : Fin rBin) (slot : Fin 3) (b : Fin (bitWidth vCard)) :
    encodeCFGInput aCard vCard rBin rTerm n binRules termRules w
      ⟨binSlotBase aCard vCard idx.val + 1 + slot.val * bitWidth vCard + b.val, by
        rw [Nat.add_assoc (binSlotBase aCard vCard idx.val),
          Nat.add_assoc (binSlotBase aCard vCard idx.val)]
        refine lt_cfgInputWidth_bin aCard vCard rBin rTerm n idx.val _ idx.isLt ?_
        have hb := b.isLt; have hs2 := Nat.le_of_lt_succ slot.isLt
        have hsm := Nat.mul_le_mul_right (bitWidth vCard) hs2; omega⟩ =
      natBit (match slot.val with
        | 0 => (binRules idx).2.1.val
        | 1 => (binRules idx).2.2.1.val
        | _ => (binRules idx).2.2.2.val) b.val := by
  have hb := b.isLt; have hs2 := Nat.le_of_lt_succ slot.isLt
  have hsm := Nat.mul_le_mul_right (bitWidth vCard) hs2
  have hlt_s : 1 + slot.val * bitWidth vCard + b.val < 1 + 3 * bitWidth vCard := by omega
  have h1 : idx.val * (1 + 3 * bitWidth vCard) + (1 + slot.val * bitWidth vCard + b.val) <
      rBin * (1 + 3 * bitWidth vCard) := by
    have hmul : (idx.val + 1) * (1 + 3 * bitWidth vCard) ≤ rBin * (1 + 3 * bitWidth vCard) :=
      Nat.mul_le_mul_right _ idx.isLt
    rw [Nat.succ_mul] at hmul; omega
  rw [show (⟨binSlotBase aCard vCard idx.val + 1 + slot.val * bitWidth vCard + b.val, _⟩ :
      Fin (cfgInputWidth aCard vCard rBin rTerm n)) =
      ⟨idx.val * (1 + 3 * bitWidth vCard) + (1 + slot.val * bitWidth vCard + b.val),
        lt_of_lt_of_le h1 (by unfold cfgInputWidth; dsimp only; omega)⟩ from Fin.ext (by
          dsimp only [binSlotBase]; omega)]
  rw [encodeCFGInput_bin_branch _ _ _ _ _ _ _ _ _ h1]; dsimp only
  have ⟨hdiv, hmod⟩ := div_mod_add_right (q := idx.val) hlt_s
  have hfin : ∀ p, (⟨(idx.val * (1 + 3 * bitWidth vCard) +
      (1 + slot.val * bitWidth vCard + b.val)) / (1 + 3 * bitWidth vCard), p⟩ :
      Fin rBin) = idx := fun _ => Fin.ext hdiv
  rw [hmod, hfin]
  rcases slot with ⟨sv, hsv⟩
  rcases (show sv = 0 ∨ sv = 1 ∨ sv = 2 by omega) with rfl | rfl | rfl <;> dsimp only
  · simp only [show 1 + 0 * bitWidth vCard + b.val ≠ 0 by omega,
      show 1 + 0 * bitWidth vCard + b.val < 1 + bitWidth vCard by omega, ↓reduceIte]
    rw [show 1 + 0 * bitWidth vCard + b.val - 1 = b.val by omega]
  · simp only [show 1 + 1 * bitWidth vCard + b.val ≠ 0 by omega,
      show ¬ (1 + 1 * bitWidth vCard + b.val < 1 + bitWidth vCard) by omega,
      show 1 + 1 * bitWidth vCard + b.val < 1 + 2 * bitWidth vCard by omega, ↓reduceIte]
    rw [show 1 + 1 * bitWidth vCard + b.val - (1 + bitWidth vCard) = b.val by omega]
  · simp only [show 1 + 2 * bitWidth vCard + b.val ≠ 0 by omega,
      show ¬ (1 + 2 * bitWidth vCard + b.val < 1 + bitWidth vCard) by omega,
      show ¬ (1 + 2 * bitWidth vCard + b.val < 1 + 2 * bitWidth vCard) by omega, ↓reduceIte]
    rw [show 1 + 2 * bitWidth vCard + b.val - (1 + 2 * bitWidth vCard) = b.val by omega]

private theorem encodeCFGInput_term_active (aCard vCard rBin rTerm n : Nat)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (w : Fin n → Fin aCard) (idx : Fin rTerm) :
    encodeCFGInput aCard vCard rBin rTerm n binRules termRules w
      ⟨termSlotBase aCard vCard rBin idx.val,
        lt_cfgInputWidth_term aCard vCard rBin rTerm n idx.val 0 idx.isLt (by omega)⟩ =
      (termRules idx).1 := by
  have hs0 : 0 < 1 + bitWidth vCard + bitWidth aCard := by omega
  have hn1 : ¬ (rBin * (1 + 3 * bitWidth vCard) +
      idx.val * (1 + bitWidth vCard + bitWidth aCard) < rBin * (1 + 3 * bitWidth vCard)) := by omega
  have h2 : rBin * (1 + 3 * bitWidth vCard) + idx.val * (1 + bitWidth vCard + bitWidth aCard) <
      rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard) :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right idx.isLt hs0) _
  rw [show (⟨termSlotBase aCard vCard rBin idx.val, _⟩ :
      Fin (cfgInputWidth aCard vCard rBin rTerm n)) =
      ⟨rBin * (1 + 3 * bitWidth vCard) + idx.val * (1 + bitWidth vCard + bitWidth aCard),
        lt_of_lt_of_le h2 (by unfold cfgInputWidth; dsimp only; omega)⟩ from Fin.ext rfl]
  rw [encodeCFGInput_term_branch _ _ _ _ _ _ _ _ _ hn1 h2]; dsimp only
  have hsub := Nat.add_sub_cancel_left (rBin * (1 + 3 * bitWidth vCard))
    (idx.val * (1 + bitWidth vCard + bitWidth aCard))
  have hmod : (rBin * (1 + 3 * bitWidth vCard) + idx.val * (1 + bitWidth vCard + bitWidth aCard) -
      rBin * (1 + 3 * bitWidth vCard)) % (1 + bitWidth vCard + bitWidth aCard) = 0 := by
    rw [hsub, Nat.mul_mod_left]
  have hq : (rBin * (1 + 3 * bitWidth vCard) + idx.val * (1 + bitWidth vCard + bitWidth aCard) -
      rBin * (1 + 3 * bitWidth vCard)) / (1 + bitWidth vCard + bitWidth aCard) = idx.val := by
    rw [hsub, Nat.mul_div_cancel _ hs0]
  have hfin : ∀ p, (⟨(rBin * (1 + 3 * bitWidth vCard) +
      idx.val * (1 + bitWidth vCard + bitWidth aCard) - rBin * (1 + 3 * bitWidth vCard)) /
      (1 + bitWidth vCard + bitWidth aCard), p⟩ : Fin rTerm) = idx := fun _ => Fin.ext hq
  rw [hfin, hmod]; simp only [↓reduceIte]

private theorem encodeCFGInput_term_nt (aCard vCard rBin rTerm n : Nat)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (w : Fin n → Fin aCard) (idx : Fin rTerm) (b : Fin (bitWidth vCard)) :
    encodeCFGInput aCard vCard rBin rTerm n binRules termRules w
      ⟨termSlotBase aCard vCard rBin idx.val + 1 + b.val, by
        rw [Nat.add_assoc (termSlotBase aCard vCard rBin idx.val)]
        refine lt_cfgInputWidth_term aCard vCard rBin rTerm n idx.val _ idx.isLt ?_
        have hb := b.isLt; have haW := bitWidth_pos aCard; omega⟩ =
      natBit (termRules idx).2.1.val b.val := by
  have hb := b.isLt; have haW : 1 ≤ bitWidth aCard := bitWidth_pos aCard
  have hlt_s : 1 + b.val < 1 + bitWidth vCard + bitWidth aCard := by omega
  have hn1 : ¬ (rBin * (1 + 3 * bitWidth vCard) +
      (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + b.val)) <
      rBin * (1 + 3 * bitWidth vCard)) := by omega
  have h2 : rBin * (1 + 3 * bitWidth vCard) +
      (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + b.val)) <
      rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard) := by
    have hmul : (idx.val + 1) * (1 + bitWidth vCard + bitWidth aCard) ≤
        rTerm * (1 + bitWidth vCard + bitWidth aCard) := Nat.mul_le_mul_right _ idx.isLt
    rw [Nat.succ_mul] at hmul; omega
  rw [show (⟨termSlotBase aCard vCard rBin idx.val + 1 + b.val, _⟩ :
      Fin (cfgInputWidth aCard vCard rBin rTerm n)) =
      ⟨rBin * (1 + 3 * bitWidth vCard) +
          (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + b.val)),
        lt_of_lt_of_le h2 (by unfold cfgInputWidth; dsimp only; omega)⟩ from Fin.ext (by
          dsimp only [termSlotBase]; omega)]
  rw [encodeCFGInput_term_branch _ _ _ _ _ _ _ _ _ hn1 h2]; dsimp only
  have hsub := Nat.add_sub_cancel_left (rBin * (1 + 3 * bitWidth vCard))
    (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + b.val))
  have ⟨hdiv, hmod'⟩ := div_mod_add_right (q := idx.val) hlt_s
  have hmod : (rBin * (1 + 3 * bitWidth vCard) +
      (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + b.val)) -
      rBin * (1 + 3 * bitWidth vCard)) % (1 + bitWidth vCard + bitWidth aCard) = 1 + b.val := by
    rw [hsub, hmod']
  have hq : (rBin * (1 + 3 * bitWidth vCard) +
      (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + b.val)) -
      rBin * (1 + 3 * bitWidth vCard)) / (1 + bitWidth vCard + bitWidth aCard) = idx.val := by
    rw [hsub, hdiv]
  have hfin : ∀ p, (⟨(rBin * (1 + 3 * bitWidth vCard) +
      (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + b.val)) -
      rBin * (1 + 3 * bitWidth vCard)) / (1 + bitWidth vCard + bitWidth aCard), p⟩ :
      Fin rTerm) = idx := fun _ => Fin.ext hq
  have hc0 : 1 + b.val ≠ 0 := by omega
  have hc1 : 1 + b.val < 1 + bitWidth vCard := by omega
  rw [hfin, hmod]; simp only [hc0, hc1, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem encodeCFGInput_term_sym (aCard vCard rBin rTerm n : Nat)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (w : Fin n → Fin aCard) (idx : Fin rTerm) (b : Fin (bitWidth aCard)) :
    encodeCFGInput aCard vCard rBin rTerm n binRules termRules w
      ⟨termSlotBase aCard vCard rBin idx.val + 1 + bitWidth vCard + b.val, by
        rw [Nat.add_assoc (termSlotBase aCard vCard rBin idx.val),
          Nat.add_assoc (termSlotBase aCard vCard rBin idx.val)]
        refine lt_cfgInputWidth_term aCard vCard rBin rTerm n idx.val _ idx.isLt ?_
        have hb := b.isLt; omega⟩ = natBit (termRules idx).2.2.val b.val := by
  have hb := b.isLt
  have hlt_s : 1 + bitWidth vCard + b.val < 1 + bitWidth vCard + bitWidth aCard := by omega
  have hn1 : ¬ (rBin * (1 + 3 * bitWidth vCard) +
      (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + bitWidth vCard + b.val)) <
      rBin * (1 + 3 * bitWidth vCard)) := by omega
  have h2 : rBin * (1 + 3 * bitWidth vCard) +
      (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + bitWidth vCard + b.val)) <
      rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard) := by
    have hmul : (idx.val + 1) * (1 + bitWidth vCard + bitWidth aCard) ≤
        rTerm * (1 + bitWidth vCard + bitWidth aCard) := Nat.mul_le_mul_right _ idx.isLt
    rw [Nat.succ_mul] at hmul; omega
  rw [show (⟨termSlotBase aCard vCard rBin idx.val + 1 + bitWidth vCard + b.val, _⟩ :
      Fin (cfgInputWidth aCard vCard rBin rTerm n)) =
      ⟨rBin * (1 + 3 * bitWidth vCard) +
          (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + bitWidth vCard + b.val)),
        lt_of_lt_of_le h2 (by unfold cfgInputWidth; dsimp only; omega)⟩ from Fin.ext (by
          dsimp only [termSlotBase]; omega)]
  rw [encodeCFGInput_term_branch _ _ _ _ _ _ _ _ _ hn1 h2]; dsimp only
  have hsub := Nat.add_sub_cancel_left (rBin * (1 + 3 * bitWidth vCard))
    (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + bitWidth vCard + b.val))
  have ⟨hdiv, hmod'⟩ := div_mod_add_right (q := idx.val) hlt_s
  have hmod : (rBin * (1 + 3 * bitWidth vCard) +
      (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + bitWidth vCard + b.val)) -
      rBin * (1 + 3 * bitWidth vCard)) % (1 + bitWidth vCard + bitWidth aCard) =
      1 + bitWidth vCard + b.val := by rw [hsub, hmod']
  have hq : (rBin * (1 + 3 * bitWidth vCard) +
      (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + bitWidth vCard + b.val)) -
      rBin * (1 + 3 * bitWidth vCard)) / (1 + bitWidth vCard + bitWidth aCard) = idx.val := by
    rw [hsub, hdiv]
  have hfin : ∀ p, (⟨(rBin * (1 + 3 * bitWidth vCard) +
      (idx.val * (1 + bitWidth vCard + bitWidth aCard) + (1 + bitWidth vCard + b.val)) -
      rBin * (1 + 3 * bitWidth vCard)) / (1 + bitWidth vCard + bitWidth aCard), p⟩ :
      Fin rTerm) = idx := fun _ => Fin.ext hq
  have hc0 : 1 + bitWidth vCard + b.val ≠ 0 := by omega
  have hc1 : ¬ (1 + bitWidth vCard + b.val < 1 + bitWidth vCard) := by omega
  rw [hfin, hmod]; simp only [hc0, hc1, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem encodeCFGInput_word_sym (aCard vCard rBin rTerm n : Nat)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (w : Fin n → Fin aCard) (pos : Fin n) (b : Fin (bitWidth aCard)) :
    encodeCFGInput aCard vCard rBin rTerm n binRules termRules w
      ⟨wordSlotBase aCard vCard rBin rTerm pos.val + b.val,
        lt_cfgInputWidth_word aCard vCard rBin rTerm n pos.val b.val pos.isLt b.isLt⟩ =
      natBit (w pos).val b.val := by
  have hb := b.isLt
  have hn1 : ¬ (wordSlotBase aCard vCard rBin rTerm pos.val + b.val <
      rBin * (1 + 3 * bitWidth vCard)) := by dsimp only [wordSlotBase]; omega
  have hn2 : ¬ (wordSlotBase aCard vCard rBin rTerm pos.val + b.val <
      rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard)) := by
    dsimp only [wordSlotBase]; omega
  rw [encodeCFGInput_word_branch _ _ _ _ _ _ _ _ _ hn1 hn2]; dsimp only [wordSlotBase]
  have hsub : (rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard) +
      pos.val * bitWidth aCard + b.val) -
      (rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard)) =
      pos.val * bitWidth aCard + b.val := by omega
  have ⟨hdiv, hmod⟩ := div_mod_add_right (q := pos.val) hb
  have hdiv' : (rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard) +
      pos.val * bitWidth aCard + b.val -
      (rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard))) /
      bitWidth aCard = pos.val := by rw [hsub, hdiv]
  have hmod' : (rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard) +
      pos.val * bitWidth aCard + b.val -
      (rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard))) %
      bitWidth aCard = b.val := by rw [hsub, hmod]
  have hfin : ∀ p, (⟨(rBin * (1 + 3 * bitWidth vCard) +
      rTerm * (1 + bitWidth vCard + bitWidth aCard) + pos.val * bitWidth aCard + b.val -
      (rBin * (1 + 3 * bitWidth vCard) + rTerm * (1 + bitWidth vCard + bitWidth aCard))) /
      bitWidth aCard, p⟩ : Fin n) = pos := fun _ => Fin.ext hdiv'
  rw [hfin, hmod']

/-- A gate-charged straight-line Boolean circuit `ClockedCFGCParser` computing the full
`(n + 1) × (n + 1) × vCard` non-associative closure table `nonAssocClosure G (initWordMat G w)`
from sparse binary-encoded rule lists `(binRules, termRules)` and word `w`. -/
structure ClockedCFGCParser where
  -- Straight-line Boolean circuit parameterized by `(aCard, vCard, rBin, rTerm, n)`.
  circ : (aCard vCard rBin rTerm n : Nat) →
    List (BoolGate (cfgInputWidth aCard vCard rBin rTerm n))
  -- Output gate index for table entry `(i, j, nt)`.
  out : (aCard vCard rBin rTerm n : Nat) →
    Fin (n + 1) → Fin (n + 1) → Fin vCard → Nat
  -- Every output gate lies strictly within `circ`.
  out_lt : ∀ aCard vCard rBin rTerm n i j nt,
    out aCard vCard rBin rTerm n i j nt < (circ aCard vCard rBin rTerm n).length
  -- Exact semantic agreement with `nonAssocClosure G (initWordMat G w)`.
  correct : ∀ (aCard vCard rBin rTerm n : Nat) (_ha : 1 ≤ aCard) (_hv : 1 ≤ vCard)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (G : CNFGrammar (Fin aCard) (Fin vCard))
    (_hBin : ∀ A B C, G.binary A B C = true ↔
      ∃ idx, (binRules idx).1 = true ∧ (binRules idx).2 = (A, B, C))
    (_hTerm : ∀ A a, G.terminal A a = true ↔
      ∃ idx, (termRules idx).1 = true ∧ (termRules idx).2 = (A, a))
    (w : Fin n → Fin aCard)
    (i j : Fin (n + 1)) (nt : Fin vCard),
    evalBoolGate (circ aCard vCard rBin rTerm n)
      (encodeCFGInput aCard vCard rBin rTerm n binRules termRules w)
      (out aCard vCard rBin rTerm n i j nt) =
      decide (nt ∈ nonAssocClosure G (initWordMat G (List.ofFn w))
        ⟨i.val, by simpa [List.length_ofFn] using i.isLt⟩
        ⟨j.val, by simpa [List.length_ofFn] using j.isLt⟩)

/-- Gate count (exact circuit cost) of `ClockedCFGCParser`. -/
def ClockedCFGCParser.gateCount (P : ClockedCFGCParser)
    (aCard vCard rBin rTerm n : Nat) : Nat :=
  (P.circ aCard vCard rBin rTerm n).length

/-- Every `ClockedCFGCParser` requires at least `1` gate whenever `1 ≤ vCard`. -/
theorem clockedCFGCParser_gateCount_pos (P : ClockedCFGCParser)
    (aCard vCard rBin rTerm n : Nat) (hv : 1 ≤ vCard) :
    1 ≤ P.gateCount aCard vCard rBin rTerm n :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (P.out_lt aCard vCard rBin rTerm n 0 0 ⟨0, hv⟩)

/-- A `ClockedCFGCParser` runs in subcubic rational time `O(|G|_{bits} · (n + 1)^{3 - num/den})`
(`0 < num`, `0 < den`, `num ≤ 3 * den`) when `(gateCount)^den ≤ C^den · (cfgGrammarBits + 1)^den ·
(n + 1)^(3 * den - num)` across all non-empty alphabets and nonterminal sets. -/
def HasClockedSubcubicCFGCParserExp (num den : Nat) : Prop :=
  0 < num ∧ 0 < den ∧ num ≤ 3 * den ∧
    ∃ (P : ClockedCFGCParser) (C : Nat),
      ∀ (aCard vCard rBin rTerm n : Nat), 1 ≤ aCard → 1 ≤ vCard →
        (P.gateCount aCard vCard rBin rTerm n) ^ den ≤
          C ^ den * (cfgGrammarBits aCard vCard rBin rTerm + 1) ^ den *
            (n + 1) ^ (3 * den - num)

/-- Existence of a gate-charged subcubic `ClockedCFGCParser`. -/
def HasClockedSubcubicCFGCParser : Prop :=
  ∃ num den : Nat, HasClockedSubcubicCFGCParserExp num den

end ClockedCFG

/-! ### Constructive CYK `ClockedCFGCParser` Witness (`Nonempty ClockedCFGCParser`) -/

section CYKWitness

/-- Reusable Boolean expression over input wires `Fin inp` and existing gate indices `Nat`
for clean straight-line `BoolGate` compilation. -/
inductive GateExpr (inp : Nat) : Type where
  | wire (g : Nat)
  | input (i : Fin inp)
  | const (b : Bool)
  | not (e : GateExpr inp)
  | and (e₁ e₂ : GateExpr inp)
  | or (e₁ e₂ : GateExpr inp)

/-- Semantics of `GateExpr` relative to an evaluation `evalG` of existing gates and input `x`. -/
def GateExpr.eval {inp : Nat} (evalG : Nat → Bool) (x : Fin inp → Bool) : GateExpr inp → Bool
  | .wire g => evalG g
  | .input i => x i
  | .const b => b
  | .not e => !(e.eval evalG x)
  | .and e₁ e₂ => e₁.eval evalG x && e₂.eval evalG x
  | .or e₁ e₂ => e₁.eval evalG x || e₂.eval evalG x

/-- Well-formedness condition ensuring every `.wire g` inside `GateExpr` lies below `bound`. -/
def GateExpr.WF {inp : Nat} (bound : Nat) : GateExpr inp → Prop
  | .wire g => g < bound
  | .input _ => True
  | .const _ => True
  | .not e => e.WF bound
  | .and e₁ e₂ => e₁.WF bound ∧ e₂.WF bound
  | .or e₁ e₂ => e₁.WF bound ∧ e₂.WF bound

/-- Monotonicity of `GateExpr.WF` in the wire bound. -/
theorem GateExpr.WF.mono {inp b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {e : GateExpr inp}, e.WF b₁ → e.WF b₂ := by
  intro e
  induction e with
  | wire _ => exact fun hg => lt_of_lt_of_le hg hle
  | input _ => exact fun _ => trivial
  | const _ => exact fun _ => trivial
  | not _ ih => exact fun h => ih h
  | and _ _ iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
  | or _ _ iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩

/-- Compile a `GateExpr` onto an existing `BoolGate inp` list, returning the extended list and
root gate index. -/
def compileGateExpr {inp : Nat} (acc : List (BoolGate inp)) :
    GateExpr inp → List (BoolGate inp) × Nat
  | .wire g => (acc ++ [.or g g], acc.length)
  | .input i => (acc ++ [.input i], acc.length)
  | .const b => (acc ++ [.const b], acc.length)
  | .not e =>
    let r := compileGateExpr acc e
    (r.1 ++ [.not r.2], r.1.length)
  | .and e₁ e₂ =>
    let r₁ := compileGateExpr acc e₁
    let r₂ := compileGateExpr r₁.1 e₂
    (r₂.1 ++ [.and r₁.2 r₂.2], r₂.1.length)
  | .or e₁ e₂ =>
    let r₁ := compileGateExpr acc e₁
    let r₂ := compileGateExpr r₁.1 e₂
    (r₂.1 ++ [.or r₁.2 r₂.2], r₂.1.length)

private theorem compileGateExpr_bounds {inp : Nat} :
    ∀ (e : GateExpr inp) (acc : List (BoolGate inp)),
      acc.length < (compileGateExpr acc e).1.length ∧
      (compileGateExpr acc e).2 < (compileGateExpr acc e).1.length
  | .wire _, acc => by simp [compileGateExpr]
  | .input _, acc => by simp [compileGateExpr]
  | .const _, acc => by simp [compileGateExpr]
  | .not e, acc => by
    have ih := compileGateExpr_bounds e acc
    simp only [compileGateExpr, List.length_append, List.length_cons, List.length_nil]
    omega
  | .and e₁ e₂, acc => by
    have ih1 := compileGateExpr_bounds e₁ acc
    have ih2 := compileGateExpr_bounds e₂ (compileGateExpr acc e₁).1
    simp only [compileGateExpr, List.length_append, List.length_cons, List.length_nil]
    omega
  | .or e₁ e₂, acc => by
    have ih1 := compileGateExpr_bounds e₁ acc
    have ih2 := compileGateExpr_bounds e₂ (compileGateExpr acc e₁).1
    simp only [compileGateExpr, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem compileGateExpr_prefix {inp : Nat} :
    ∀ (e : GateExpr inp) (acc : List (BoolGate inp)) {t : Nat}, t < acc.length →
      ∀ x, evalBoolGate (compileGateExpr acc e).1 x t = evalBoolGate acc x t
  | .wire _, acc, t, ht, x => evalBoolGate_append_left acc _ x t ht
  | .input _, acc, t, ht, x => evalBoolGate_append_left acc _ x t ht
  | .const _, acc, t, ht, x => evalBoolGate_append_left acc _ x t ht
  | .not e, acc, t, ht, x => by
    have hlt := lt_trans ht (compileGateExpr_bounds e acc).1
    dsimp only [compileGateExpr]
    rw [evalBoolGate_append_left _ _ x t hlt, compileGateExpr_prefix e acc ht x]
  | .and e₁ e₂, acc, t, ht, x => by
    have hlt1 := lt_trans ht (compileGateExpr_bounds e₁ acc).1
    have hlt2 := lt_trans hlt1 (compileGateExpr_bounds e₂ (compileGateExpr acc e₁).1).1
    dsimp only [compileGateExpr]
    rw [evalBoolGate_append_left _ _ x t hlt2,
      compileGateExpr_prefix e₂ (compileGateExpr acc e₁).1 hlt1 x,
      compileGateExpr_prefix e₁ acc ht x]
  | .or e₁ e₂, acc, t, ht, x => by
    have hlt1 := lt_trans ht (compileGateExpr_bounds e₁ acc).1
    have hlt2 := lt_trans hlt1 (compileGateExpr_bounds e₂ (compileGateExpr acc e₁).1).1
    dsimp only [compileGateExpr]
    rw [evalBoolGate_append_left _ _ x t hlt2,
      compileGateExpr_prefix e₂ (compileGateExpr acc e₁).1 hlt1 x,
      compileGateExpr_prefix e₁ acc ht x]

private theorem gateExpr_eval_congr_of_wf {inp b : Nat} {f₁ f₂ : Nat → Bool}
    (x : Fin inp → Bool) (hagree : ∀ t, t < b → f₁ t = f₂ t) :
    ∀ e : GateExpr inp, e.WF b → e.eval f₁ x = e.eval f₂ x := by
  intro e
  induction e with
  | wire g => exact fun hg => hagree g hg
  | input _ => exact fun _ => rfl
  | const _ => exact fun _ => rfl
  | not _ ih => exact fun h => congrArg Bool.not (ih h)
  | and _ _ iha ihb => exact fun h => congrArg₂ (· && ·) (iha h.1) (ihb h.2)
  | or _ _ iha ihb => exact fun h => congrArg₂ (· || ·) (iha h.1) (ihb h.2)

private theorem compileGateExpr_eval {inp : Nat} (x : Fin inp → Bool) :
    ∀ (e : GateExpr inp) (acc : List (BoolGate inp)), e.WF acc.length →
      evalBoolGate (compileGateExpr acc e).1 x (compileGateExpr acc e).2 =
        e.eval (evalBoolGate acc x) x
  | .wire g, acc, hwf => by
    change g < acc.length at hwf
    dsimp only [compileGateExpr, GateExpr.eval]
    rw [evalBoolGate, List.getElem?_append_right le_rfl, Nat.sub_self]
    simp only [List.getElem?_cons_zero, hwf, ↓reduceDIte,
      evalBoolGate_append_left acc [BoolGate.or g g] x g hwf, Bool.or_self]
  | .input i, acc, _ => by
    dsimp only [compileGateExpr, GateExpr.eval]
    rw [evalBoolGate, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  | .const b, acc, _ => by
    dsimp only [compileGateExpr, GateExpr.eval]
    rw [evalBoolGate, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  | .not e, acc, hwf => by
    have ih := compileGateExpr_eval x e acc hwf
    have hlt := (compileGateExpr_bounds e acc).2
    dsimp only [compileGateExpr, GateExpr.eval]
    rw [evalBoolGate, List.getElem?_append_right le_rfl, Nat.sub_self]
    simp only [List.getElem?_cons_zero, hlt, ↓reduceDIte,
      evalBoolGate_append_left _ _ x (compileGateExpr acc e).2 hlt, ih]
  | .and e₁ e₂, acc, hwf => by
    dsimp only [compileGateExpr, GateExpr.eval]
    set r₁ := compileGateExpr acc e₁
    set r₂ := compileGateExpr r₁.1 e₂
    have hlen1 := (compileGateExpr_bounds e₁ acc).1
    have hr1_lt : r₁.2 < r₁.1.length := (compileGateExpr_bounds e₁ acc).2
    have hr2_lt : r₂.2 < r₂.1.length := (compileGateExpr_bounds e₂ r₁.1).2
    have hlen2 := (compileGateExpr_bounds e₂ r₁.1).1
    have ih1 := compileGateExpr_eval x e₁ acc hwf.1
    have ih2 := compileGateExpr_eval x e₂ r₁.1 (hwf.2.mono (le_of_lt hlen1))
    have hpre : ∀ t, t < acc.length → evalBoolGate r₁.1 x t = evalBoolGate acc x t :=
      fun t ht => compileGateExpr_prefix e₁ acc ht x
    have hev2_eq := gateExpr_eval_congr_of_wf x hpre e₂ hwf.2
    rw [evalBoolGate, List.getElem?_append_right le_rfl, Nat.sub_self]
    have h1 : r₁.2 < r₂.1.length := lt_trans hr1_lt hlen2
    dsimp only [List.getElem?_cons_zero]
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hr2_lt),
      evalBoolGate_append_left r₂.1 _ x r₁.2 h1,
      evalBoolGate_append_left r₂.1 _ x r₂.2 hr2_lt,
      compileGateExpr_prefix e₂ r₁.1 hr1_lt x, ih1, ih2, hev2_eq]
  | .or e₁ e₂, acc, hwf => by
    dsimp only [compileGateExpr, GateExpr.eval]
    set r₁ := compileGateExpr acc e₁
    set r₂ := compileGateExpr r₁.1 e₂
    have hlen1 := (compileGateExpr_bounds e₁ acc).1
    have hr1_lt : r₁.2 < r₁.1.length := (compileGateExpr_bounds e₁ acc).2
    have hr2_lt : r₂.2 < r₂.1.length := (compileGateExpr_bounds e₂ r₁.1).2
    have hlen2 := (compileGateExpr_bounds e₂ r₁.1).1
    have ih1 := compileGateExpr_eval x e₁ acc hwf.1
    have ih2 := compileGateExpr_eval x e₂ r₁.1 (hwf.2.mono (le_of_lt hlen1))
    have hpre : ∀ t, t < acc.length → evalBoolGate r₁.1 x t = evalBoolGate acc x t :=
      fun t ht => compileGateExpr_prefix e₁ acc ht x
    have hev2_eq := gateExpr_eval_congr_of_wf x hpre e₂ hwf.2
    rw [evalBoolGate, List.getElem?_append_right le_rfl, Nat.sub_self]
    have h1 : r₁.2 < r₂.1.length := lt_trans hr1_lt hlen2
    dsimp only [List.getElem?_cons_zero]
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hr2_lt),
      evalBoolGate_append_left r₂.1 _ x r₁.2 h1,
      evalBoolGate_append_left r₂.1 _ x r₂.2 hr2_lt,
      compileGateExpr_prefix e₂ r₁.1 hr1_lt x, ih1, ih2, hev2_eq]

/-- Fold conjunction over a list of `GateExpr`s. -/
def foldAndExpr {inp : Nat} : List (GateExpr inp) → GateExpr inp
  | [] => .const true
  | e :: es => .and e (foldAndExpr es)

/-- Fold disjunction over a list of `GateExpr`s. -/
def foldOrExpr {inp : Nat} : List (GateExpr inp) → GateExpr inp
  | [] => .const false
  | e :: es => .or e (foldOrExpr es)

private theorem foldAndExpr_eval {inp : Nat} (evalG : Nat → Bool) (x : Fin inp → Bool) :
    ∀ es : List (GateExpr inp), (foldAndExpr es).eval evalG x = es.all (fun e => e.eval evalG x)
  | [] => rfl
  | e :: es => by simp [foldAndExpr, GateExpr.eval, foldAndExpr_eval evalG x es]

private theorem foldOrExpr_eval {inp : Nat} (evalG : Nat → Bool) (x : Fin inp → Bool) :
    ∀ es : List (GateExpr inp), (foldOrExpr es).eval evalG x = es.any (fun e => e.eval evalG x)
  | [] => rfl
  | e :: es => by simp [foldOrExpr, GateExpr.eval, foldOrExpr_eval evalG x es]

private theorem foldAndExpr_wf {inp b : Nat} :
    ∀ {es : List (GateExpr inp)}, (∀ e ∈ es, e.WF b) → (foldAndExpr es).WF b
  | [], _ => trivial
  | e :: _es, h => ⟨h e List.mem_cons_self,
    foldAndExpr_wf fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

private theorem foldOrExpr_wf {inp b : Nat} :
    ∀ {es : List (GateExpr inp)}, (∀ e ∈ es, e.WF b) → (foldOrExpr es).WF b
  | [], _ => trivial
  | e :: _es, h => ⟨h e List.mem_cons_self,
    foldOrExpr_wf fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

/-- `GateExpr` comparing wire bit-slice `[base, base + w)` against constant natural `val`. -/
def eqConstSliceExpr (inp base w val : Nat) (hb : base + w ≤ inp) : GateExpr inp :=
  foldAndExpr ((List.finRange w).map fun b =>
    let wire : Fin inp := ⟨base + b.val, by have := b.isLt; omega⟩
    if natBit val b.val then .input wire else .not (.input wire))

private theorem eqConstSliceExpr_wf (inp base w val : Nat) (hb : base + w ≤ inp) (bound : Nat) :
    (eqConstSliceExpr inp base w val hb).WF bound :=
  foldAndExpr_wf fun _ he => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
    split_ifs <;> trivial

private theorem eqConstSliceExpr_eval {inp base w val k : Nat} (hb : base + w ≤ inp)
    (hw : w = bitWidth k) (evalG : Nat → Bool) (x : Fin inp → Bool)
    (v : Nat) (hv : v < k) (hval : val < k)
    (hx : ∀ b : Fin w, x ⟨base + b.val, by have := b.isLt; omega⟩ = natBit v b.val) :
    (eqConstSliceExpr inp base w val hb).eval evalG x = decide (v = val) := by
  unfold eqConstSliceExpr
  rw [foldAndExpr_eval]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index]
  constructor
  · intro h
    apply decide_eq_true
    apply eq_of_natBit_eq hv hval
    intro b
    have hb' : b.val < w := hw ▸ b.isLt
    have hbit := h _ ⟨b.val, hb'⟩ rfl
    have hx' := hx ⟨b.val, hb'⟩
    cases hnv : natBit val b.val with
    | true =>
      simp only [hnv, ↓reduceIte, GateExpr.eval, hx'] at hbit
      exact hbit
    | false =>
      simp only [hnv, Bool.false_eq_true, ↓reduceIte, GateExpr.eval, hx', Bool.not_eq_true'] at hbit
      exact hbit
  · rintro heq _ b rfl
    have hveq : v = val := of_decide_eq_true heq
    subst hveq
    have hx' := hx b
    cases hnv : natBit v b.val <;> simp [hnv, GateExpr.eval, hx']

/-- `GateExpr` comparing two `w`-bit input wire slices `[b1, b1 + w)` and `[b2, b2 + w)`. -/
def eqWireSlicesExpr (inp b1 b2 w : Nat) (h1 : b1 + w ≤ inp) (h2 : b2 + w ≤ inp) : GateExpr inp :=
  foldAndExpr ((List.finRange w).map fun b =>
    let w1 : Fin inp := ⟨b1 + b.val, by have := b.isLt; omega⟩
    let w2 : Fin inp := ⟨b2 + b.val, by have := b.isLt; omega⟩
    .or (.and (.input w1) (.input w2)) (.and (.not (.input w1)) (.not (.input w2))))

private theorem eqWireSlicesExpr_wf (inp b1 b2 w : Nat) (h1 : b1 + w ≤ inp) (h2 : b2 + w ≤ inp)
    (bound : Nat) : (eqWireSlicesExpr inp b1 b2 w h1 h2).WF bound :=
  foldAndExpr_wf fun _ he => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
    trivial

private theorem eqWireSlicesExpr_eval {inp b1 b2 w k : Nat} (h1 : b1 + w ≤ inp) (h2 : b2 + w ≤ inp)
    (hw : w = bitWidth k) (evalG : Nat → Bool) (x : Fin inp → Bool) (v1 v2 : Nat)
    (hv1 : v1 < k) (hv2 : v2 < k)
    (hx1 : ∀ b : Fin w, x ⟨b1 + b.val, by have := b.isLt; omega⟩ = natBit v1 b.val)
    (hx2 : ∀ b : Fin w, x ⟨b2 + b.val, by have := b.isLt; omega⟩ = natBit v2 b.val) :
    (eqWireSlicesExpr inp b1 b2 w h1 h2).eval evalG x = decide (v1 = v2) := by
  unfold eqWireSlicesExpr
  rw [foldAndExpr_eval]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index]
  constructor
  · intro h
    apply decide_eq_true
    apply eq_of_natBit_eq hv1 hv2
    intro b
    have hb' : b.val < w := hw ▸ b.isLt
    have hbit := h _ ⟨b.val, hb'⟩ rfl
    simp only [GateExpr.eval, hx1 ⟨b.val, hb'⟩, hx2 ⟨b.val, hb'⟩] at hbit
    cases h1b : natBit v1 b.val <;> cases h2b : natBit v2 b.val <;> simp [h1b, h2b] at hbit ⊢
  · rintro heq _ b rfl
    have hv : v1 = v2 := of_decide_eq_true heq
    subst hv
    simp only [GateExpr.eval, hx1 b, hx2 b]
    cases natBit v1 b.val <;> simp

/-- Direct unshared `GateExpr` computing `nt ∈ nonAssocClosure G (initWordMat G w) i j` for
span `d = j - i` (with a fuel guard `d` so structural recursion is explicit). -/
def cykGateExpr (aCard vCard rBin rTerm n : Nat) :
    Nat → Nat → Nat → Fin vCard → GateExpr (cfgInputWidth aCard vCard rBin rTerm n)
  | 0, _, _, _ => .const false
  | 1, i, _, nt =>
    if hi : i < n then
      foldOrExpr ((List.finRange rTerm).map fun idx =>
        let activeW : Fin (cfgInputWidth aCard vCard rBin rTerm n) :=
          ⟨termSlotBase aCard vCard rBin idx.val,
            lt_cfgInputWidth_term aCard vCard rBin rTerm n idx.val 0 idx.isLt (by omega)⟩
        let ntEq := eqConstSliceExpr (cfgInputWidth aCard vCard rBin rTerm n)
          (termSlotBase aCard vCard rBin idx.val + 1) (bitWidth vCard) nt.val (by
            rw [Nat.add_assoc]
            exact le_cfgInputWidth_term aCard vCard rBin rTerm n idx.val
              (1 + bitWidth vCard) idx.isLt (by omega))
        let symEq := eqWireSlicesExpr (cfgInputWidth aCard vCard rBin rTerm n)
          (termSlotBase aCard vCard rBin idx.val + 1 + bitWidth vCard)
          (wordSlotBase aCard vCard rBin rTerm i) (bitWidth aCard)
          (by
            rw [show termSlotBase aCard vCard rBin idx.val + 1 + bitWidth vCard + bitWidth aCard =
              termSlotBase aCard vCard rBin idx.val + (1 + bitWidth vCard + bitWidth aCard) by omega]
            exact le_cfgInputWidth_term aCard vCard rBin rTerm n idx.val
              (1 + bitWidth vCard + bitWidth aCard) idx.isLt (le_refl _))
          (le_cfgInputWidth_word aCard vCard rBin rTerm n i (bitWidth aCard) hi (le_refl _))
        .and (.input activeW) (.and ntEq symEq))
    else .const false
  | d + 2, i, j, nt =>
    if _hj : i + (d + 2) ≤ n then
      foldOrExpr ((List.finRange (d + 1)).flatMap fun t =>
        let k := i + (t.val + 1)
        (List.finRange rBin).map fun idx =>
          let activeW : Fin (cfgInputWidth aCard vCard rBin rTerm n) :=
            ⟨binSlotBase aCard vCard idx.val,
              lt_cfgInputWidth_bin aCard vCard rBin rTerm n idx.val 0 idx.isLt (by omega)⟩
          let lhsEq := eqConstSliceExpr (cfgInputWidth aCard vCard rBin rTerm n)
            (binSlotBase aCard vCard idx.val + 1) (bitWidth vCard) nt.val (by
              rw [Nat.add_assoc]
              exact le_cfgInputWidth_bin aCard vCard rBin rTerm n idx.val
                (1 + bitWidth vCard) idx.isLt (by omega))
          let rhsBExpr := foldOrExpr ((List.finRange vCard).map fun bNT =>
            .and
              (eqConstSliceExpr (cfgInputWidth aCard vCard rBin rTerm n)
                (binSlotBase aCard vCard idx.val + 1 + bitWidth vCard) (bitWidth vCard) bNT.val (by
                  rw [show binSlotBase aCard vCard idx.val + 1 + bitWidth vCard + bitWidth vCard =
                    binSlotBase aCard vCard idx.val + (1 + 2 * bitWidth vCard) by omega]
                  exact le_cfgInputWidth_bin aCard vCard rBin rTerm n idx.val
                    (1 + 2 * bitWidth vCard) idx.isLt (by omega)))
              (cykGateExpr aCard vCard rBin rTerm n (t.val + 1) i k bNT))
          let rhsCExpr := foldOrExpr ((List.finRange vCard).map fun cNT =>
            .and
              (eqConstSliceExpr (cfgInputWidth aCard vCard rBin rTerm n)
                (binSlotBase aCard vCard idx.val + 1 + 2 * bitWidth vCard) (bitWidth vCard)
                cNT.val (by
                  rw [show binSlotBase aCard vCard idx.val + 1 + 2 * bitWidth vCard + bitWidth vCard =
                    binSlotBase aCard vCard idx.val + (1 + 3 * bitWidth vCard) by omega]
                  exact le_cfgInputWidth_bin aCard vCard rBin rTerm n idx.val
                    (1 + 3 * bitWidth vCard) idx.isLt (le_refl _)))
              (cykGateExpr aCard vCard rBin rTerm n (d + 1 - t.val) k j cNT))
          .and (.input activeW) (.and lhsEq (.and rhsBExpr rhsCExpr)))
    else .const false
termination_by d _ _ _ => d
decreasing_by
  · have := t.isLt; omega
  · omega

private theorem cykGateExpr_wf (aCard vCard rBin rTerm n : Nat) :
    ∀ d i j nt, (cykGateExpr aCard vCard rBin rTerm n d i j nt).WF 0
  | 0, _, _, _ => by unfold cykGateExpr; trivial
  | 1, i, j, nt => by
    unfold cykGateExpr
    split_ifs
    · refine foldOrExpr_wf fun e he => ?_
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp he
      exact ⟨trivial, eqConstSliceExpr_wf _ _ _ _ _ _, eqWireSlicesExpr_wf _ _ _ _ _ _ _⟩
    · trivial
  | d + 2, i, j, nt => by
    unfold cykGateExpr
    split_ifs
    · refine foldOrExpr_wf fun e he => ?_
      rw [List.mem_flatMap] at he
      obtain ⟨t, _, he2⟩ := he
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp he2
      refine ⟨trivial, eqConstSliceExpr_wf _ _ _ _ _ _, ?_, ?_⟩
      · refine foldOrExpr_wf fun eb heb => ?_
        obtain ⟨bNT, _, rfl⟩ := List.mem_map.mp heb
        exact ⟨eqConstSliceExpr_wf _ _ _ _ _ _,
          cykGateExpr_wf aCard vCard rBin rTerm n (t.val + 1) i (i + (t.val + 1)) bNT⟩
      · refine foldOrExpr_wf fun ec hec => ?_
        obtain ⟨cNT, _, rfl⟩ := List.mem_map.mp hec
        exact ⟨eqConstSliceExpr_wf _ _ _ _ _ _,
          cykGateExpr_wf aCard vCard rBin rTerm n (d + 1 - t.val) (i + (t.val + 1)) j cNT⟩
    · trivial
termination_by d _ _ _ => d
decreasing_by
  · have := t.isLt; omega
  · omega

private theorem le_cfgInputWidth_bin_slot (aCard vCard rBin rTerm n : Nat)
    (idx : Fin rBin) (s : Nat) (hs : s ≤ 2) :
    binSlotBase aCard vCard idx.val + 1 + s * bitWidth vCard + bitWidth vCard ≤
      cfgInputWidth aCard vCard rBin rTerm n := by
  have hmul : (s + 1) * bitWidth vCard ≤ 3 * bitWidth vCard :=
    Nat.mul_le_mul_right _ (by omega)
  rw [show binSlotBase aCard vCard idx.val + 1 + s * bitWidth vCard + bitWidth vCard =
    binSlotBase aCard vCard idx.val + (1 + (s + 1) * bitWidth vCard) by ring]
  exact le_cfgInputWidth_bin aCard vCard rBin rTerm n idx.val _ idx.isLt (by omega)

private theorem cykGateExpr_eval_spec
    (aCard vCard rBin rTerm n : Nat) (_ha : 1 ≤ aCard) (_hv : 1 ≤ vCard)
    (binRules : Fin rBin → Bool × Fin vCard × Fin vCard × Fin vCard)
    (termRules : Fin rTerm → Bool × Fin vCard × Fin aCard)
    (G : CNFGrammar (Fin aCard) (Fin vCard))
    (hBin : ∀ A B C, G.binary A B C = true ↔
      ∃ idx, (binRules idx).1 = true ∧ (binRules idx).2 = (A, B, C))
    (hTerm : ∀ A a, G.terminal A a = true ↔
      ∃ idx, (termRules idx).1 = true ∧ (termRules idx).2 = (A, a))
    (w : Fin n → Fin aCard) :
    ∀ (d i j : Nat) (hi : i < n + 1) (hj : j < n + 1) (_hd : j - i = d) (nt : Fin vCard),
      (cykGateExpr aCard vCard rBin rTerm n d i j nt).eval (fun _ => false)
        (encodeCFGInput aCard vCard rBin rTerm n binRules termRules w) =
        decide (nt ∈ nonAssocClosure G (initWordMat G (List.ofFn w))
          ⟨i, by simpa [List.length_ofFn] using hi⟩
          ⟨j, by simpa [List.length_ofFn] using hj⟩) := by
  intro d; induction d using Nat.strong_induction_on with | h d ih => ?_
  intro i j hi hj hd nt
  let x := encodeCFGInput aCard vCard rBin rTerm n binRules termRules w
  let wl := List.ofFn w
  have hwl : wl.length = n := List.length_ofFn
  let iF : Fin (wl.length + 1) := ⟨i, hwl ▸ hi⟩; let jF : Fin (wl.length + 1) := ⟨j, hwl ▸ hj⟩
  cases d with
    | zero =>
      have hij : ¬ i < j := by omega
      have hle : jF.val ≤ iF.val := by dsimp only [iF, jF]; omega
      rw [nonAssocClosure_strictUpper G _ iF jF hle]; simp [cykGateExpr, GateExpr.eval]
    | succ d' =>
      cases d' with
      | zero =>
        have hij : iF.val < jF.val := by dsimp [iF, jF]; omega
        have hin : i < n := by omega
        have hj_eq : j = i + 1 := by omega
        rw [nonAssocClosure_apply_lt G _ hij]
        have hno_mid : (Finset.univ.filter fun k : Fin (wl.length + 1) =>
            iF.val < k.val ∧ k.val < jF.val) = ∅ := by ext k; simp [iF, jF]; omega
        rw [hno_mid, Finset.biUnion_empty, Finset.union_empty, Nat.zero_add]
        simp only [cykGateExpr, hin, ↓reduceDIte]; rw [foldOrExpr_eval]; apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, decide_eq_true_eq]
        simp only [List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and]
        have hinit : nt ∈ initWordMat G wl iF jF ↔ G.terminal nt (w ⟨i, hin⟩) = true := by
          simp [initWordMat, iF, jF, hj_eq, wl]
        rw [hinit, hTerm]; constructor
        · rintro ⟨idx, hev⟩
          simp only [GateExpr.eval, Bool.and_eq_true] at hev
          have hact : (termRules idx).1 = true := by
            have := encodeCFGInput_term_active aCard vCard rBin rTerm n binRules termRules w idx
            rw [← hev.1]
            exact this.symm
          have hnt : (termRules idx).2.1 = nt := by
            have hle_nt : termSlotBase aCard vCard rBin idx.val + 1 + bitWidth vCard ≤
                cfgInputWidth aCard vCard rBin rTerm n := by
              rw [Nat.add_assoc]
              exact le_cfgInputWidth_term aCard vCard rBin rTerm n idx.val _ idx.isLt (by omega)
            have heq := eqConstSliceExpr_eval (k := vCard) hle_nt rfl (fun _ => false) x
              (termRules idx).2.1.val (termRules idx).2.1.isLt nt.isLt
              (fun b => encodeCFGInput_term_nt aCard vCard rBin rTerm n binRules termRules w idx b)
            rw [hev.2.1] at heq
            exact Fin.ext (of_decide_eq_true heq.symm)
          have hsym : (termRules idx).2.2 = w ⟨i, hin⟩ := by
            have hle_sym : termSlotBase aCard vCard rBin idx.val + 1 + bitWidth vCard +
                bitWidth aCard ≤ cfgInputWidth aCard vCard rBin rTerm n := by
              rw [Nat.add_assoc (termSlotBase aCard vCard rBin idx.val),
                Nat.add_assoc (termSlotBase aCard vCard rBin idx.val)]
              exact le_cfgInputWidth_term aCard vCard rBin rTerm n idx.val _ idx.isLt (le_refl _)
            have heq := eqWireSlicesExpr_eval (k := aCard) hle_sym
              (le_cfgInputWidth_word aCard vCard rBin rTerm n i (bitWidth aCard) hin (le_refl _))
              rfl (fun _ => false) x
              (termRules idx).2.2.val (w ⟨i, hin⟩).val (termRules idx).2.2.isLt (w ⟨i, hin⟩).isLt
              (fun b => encodeCFGInput_term_sym aCard vCard rBin rTerm n binRules termRules w idx b)
              (fun b => encodeCFGInput_word_sym aCard vCard rBin rTerm n binRules termRules w
                ⟨i, hin⟩ b)
            rw [hev.2.2] at heq
            exact Fin.ext (of_decide_eq_true heq.symm)
          exact ⟨idx, hact, Prod.ext hnt hsym⟩
        · rintro ⟨idx, hact, hp⟩
          refine ⟨idx, ?_⟩
          have hnt : (termRules idx).2.1 = nt := congrArg Prod.fst hp
          have hsym : (termRules idx).2.2 = w ⟨i, hin⟩ := congrArg Prod.snd hp
          simp only [GateExpr.eval, Bool.and_eq_true]
          refine ⟨?_, ?_, ?_⟩
          · rw [encodeCFGInput_term_active, hact]
          · have hle_nt : termSlotBase aCard vCard rBin idx.val + 1 + bitWidth vCard ≤
                cfgInputWidth aCard vCard rBin rTerm n := by
              rw [Nat.add_assoc]
              exact le_cfgInputWidth_term aCard vCard rBin rTerm n idx.val _ idx.isLt (by omega)
            have heq := eqConstSliceExpr_eval (k := vCard) hle_nt rfl (fun _ => false) x
              (termRules idx).2.1.val (termRules idx).2.1.isLt nt.isLt
              (fun b => encodeCFGInput_term_nt aCard vCard rBin rTerm n binRules termRules w idx b)
            rw [heq, hnt]
            simp
          · have hle_sym : termSlotBase aCard vCard rBin idx.val + 1 + bitWidth vCard +
                bitWidth aCard ≤ cfgInputWidth aCard vCard rBin rTerm n := by
              rw [Nat.add_assoc (termSlotBase aCard vCard rBin idx.val),
                Nat.add_assoc (termSlotBase aCard vCard rBin idx.val)]
              exact le_cfgInputWidth_term aCard vCard rBin rTerm n idx.val _ idx.isLt (le_refl _)
            have heq := eqWireSlicesExpr_eval (k := aCard) hle_sym
              (le_cfgInputWidth_word aCard vCard rBin rTerm n i (bitWidth aCard) hin (le_refl _))
              rfl (fun _ => false) x
              (termRules idx).2.2.val (w ⟨i, hin⟩).val (termRules idx).2.2.isLt (w ⟨i, hin⟩).isLt
              (fun b => encodeCFGInput_term_sym aCard vCard rBin rTerm n binRules termRules w idx b)
              (fun b => encodeCFGInput_word_sym aCard vCard rBin rTerm n binRules termRules w
                ⟨i, hin⟩ b)
            rw [heq, hsym]
            simp
      | succ d2 =>
        have hjn : i + (d2 + 2) ≤ n := by omega
        have hij : iF.val < jF.val := by dsimp [iF, jF]; omega
        have hj_eq : j = i + (d2 + 2) := by omega
        rw [nonAssocClosure_apply_lt G _ hij]
        have hinit_empty : nt ∉ initWordMat G wl iF jF := by
          unfold initWordMat
          have hne : jF.val ≠ iF.val + 1 := by dsimp only [iF, jF]; omega
          rw [dite_eq_right_of_eq_false (eq_false hne)]
          exact Finset.notMem_empty _
        simp only [cykGateExpr, hjn, ↓reduceDIte]
        rw [foldOrExpr_eval]
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, decide_eq_true_eq, Finset.mem_union]
        constructor
        · rintro ⟨e, he, hev⟩
          rw [List.mem_flatMap] at he
          obtain ⟨t, _, he2⟩ := he
          obtain ⟨idx, _, rfl⟩ := List.mem_map.mp he2
          simp only [GateExpr.eval, Bool.and_eq_true] at hev
          rcases hev with ⟨hact_w, hnt_w, hB_w, hC_w⟩
          have hact : (binRules idx).1 = true := by
            change encodeCFGInput aCard vCard rBin rTerm n binRules termRules w _ = true at hact_w
            rw [← hact_w]
            exact (encodeCFGInput_bin_active aCard vCard rBin rTerm n binRules termRules w idx).symm
          have hntA : (binRules idx).2.1 = nt := by
            have heq := eqConstSliceExpr_eval (k := vCard)
              (by simpa only [Nat.zero_mul, Nat.add_zero] using
                le_cfgInputWidth_bin_slot aCard vCard rBin rTerm n idx 0 (by decide))
              rfl (fun _ => false) x (binRules idx).2.1.val (binRules idx).2.1.isLt nt.isLt
              (fun b => by simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] using
                encodeCFGInput_bin_nt aCard vCard rBin rTerm n binRules termRules w idx 0 b)
            rw [hnt_w] at heq; exact Fin.ext (of_decide_eq_true heq.symm)
          rw [foldOrExpr_eval, List.any_eq_true] at hB_w hC_w
          obtain ⟨eB, heB, hevB⟩ := hB_w; obtain ⟨bNT, _, rfl⟩ := List.mem_map.mp heB
          obtain ⟨eC, heC, hevC⟩ := hC_w; obtain ⟨cNT, _, rfl⟩ := List.mem_map.mp heC
          simp only [GateExpr.eval, Bool.and_eq_true] at hevB hevC
          have hntB : (binRules idx).2.2.1 = bNT := by
            have heq := eqConstSliceExpr_eval (k := vCard)
              (by simpa only [Nat.one_mul] using
                le_cfgInputWidth_bin_slot aCard vCard rBin rTerm n idx 1 (by decide))
              rfl (fun _ => false) x (binRules idx).2.2.1.val (binRules idx).2.2.1.isLt bNT.isLt
              (fun b => by simpa only [Fin.val_one, Nat.one_mul] using
                encodeCFGInput_bin_nt aCard vCard rBin rTerm n binRules termRules w idx 1 b)
            rw [hevB.1] at heq; exact Fin.ext (of_decide_eq_true heq.symm)
          have hntC : (binRules idx).2.2.2 = cNT := by
            have heq := eqConstSliceExpr_eval (k := vCard)
              (le_cfgInputWidth_bin_slot aCard vCard rBin rTerm n idx 2 (by decide))
              rfl (fun _ => false) x (binRules idx).2.2.2.val (binRules idx).2.2.2.isLt cNT.isLt
              (fun b => by simpa only [show (2 : Fin 3).val = 2 from rfl] using
                encodeCFGInput_bin_nt aCard vCard rBin rTerm n binRules termRules w idx 2 b)
            rw [hevC.1] at heq; exact Fin.ext (of_decide_eq_true heq.symm)
          have hbinG : G.binary nt bNT cNT = true :=
            (hBin nt bNT cNT).mpr ⟨idx, hact, Prod.ext hntA (Prod.ext hntB hntC)⟩
          have hk_lt : i + (t.val + 1) < n + 1 := by have := t.isLt; omega
          have ihB := ih (t.val + 1) (by omega) i (i + (t.val + 1)) hi hk_lt (by omega) bNT
          have ihC := ih (d2 + 1 - t.val) (by omega) (i + (t.val + 1)) j hk_lt hj
            (by have := t.isLt; omega) cNT
          rw [ihB, decide_eq_true_eq] at hevB
          rw [ihC, decide_eq_true_eq] at hevC
          right
          rw [Finset.mem_biUnion]
          refine ⟨⟨i + (t.val + 1), hwl ▸ hk_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [iF], by simp [jF]; omega⟩, ?_⟩
          rw [mem_grammarProd]
          exact ⟨bNT, hevB.2, cNT, hevC.2, hbinG⟩
        · intro hmem
          rcases hmem with hmem | hmem
          · exact absurd hmem hinit_empty
          · rw [Finset.mem_biUnion] at hmem
            obtain ⟨k, hk_mem, hprod⟩ := hmem
            rw [Finset.mem_filter] at hk_mem
            obtain ⟨_, hik, hkj⟩ := hk_mem
            rw [mem_grammarProd] at hprod
            obtain ⟨bNT, hbMem, cNT, hcMem, hbinG⟩ := hprod
            obtain ⟨idx, hact, hrule⟩ := (hBin nt bNT cNT).mp hbinG
            have ht_lt : k.val - i - 1 < d2 + 1 := by dsimp only [iF, jF] at hik hkj; omega
            let t : Fin (d2 + 1) := ⟨k.val - i - 1, ht_lt⟩
            have hk_eq : k.val = i + (t.val + 1) := by dsimp only [t]; dsimp only [iF] at hik; omega
            have hk_fin : k = ⟨i + (t.val + 1), hwl ▸ (by omega : i + (t.val + 1) < n + 1)⟩ :=
              Fin.ext hk_eq
            rw [hk_fin] at hbMem hcMem
            refine ⟨_, List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
              List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩⟩, ?_⟩
            simp only [GateExpr.eval, Bool.and_eq_true]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [encodeCFGInput_bin_active, hact]
            · have heq := eqConstSliceExpr_eval (k := vCard)
                (by simpa only [Nat.zero_mul, Nat.add_zero] using
                  le_cfgInputWidth_bin_slot aCard vCard rBin rTerm n idx 0 (by decide))
                rfl (fun _ => false) x (binRules idx).2.1.val (binRules idx).2.1.isLt nt.isLt
                (fun b => by simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] using
                  encodeCFGInput_bin_nt aCard vCard rBin rTerm n binRules termRules w idx 0 b)
              rw [heq, congrArg Prod.fst hrule]; simp
            · rw [foldOrExpr_eval, List.any_eq_true]
              refine ⟨_, List.mem_map.mpr ⟨bNT, List.mem_finRange bNT, rfl⟩, ?_⟩
              simp only [GateExpr.eval, Bool.and_eq_true]; refine ⟨?_, ?_⟩
              · have heq := eqConstSliceExpr_eval (k := vCard)
                  (by simpa only [Nat.one_mul] using
                    le_cfgInputWidth_bin_slot aCard vCard rBin rTerm n idx 1 (by decide))
                  rfl (fun _ => false) x (binRules idx).2.2.1.val (binRules idx).2.2.1.isLt bNT.isLt
                  (fun b => by simpa only [Fin.val_one, Nat.one_mul] using
                    encodeCFGInput_bin_nt aCard vCard rBin rTerm n binRules termRules w idx 1 b)
                rw [heq, congrArg (fun p => p.2.1) hrule]; simp
              · have ihB := ih (t.val + 1) (by omega) i (i + (t.val + 1)) hi (by omega) (by omega) bNT
                rw [ihB]; exact decide_eq_true hbMem
            · rw [foldOrExpr_eval, List.any_eq_true]
              refine ⟨_, List.mem_map.mpr ⟨cNT, List.mem_finRange cNT, rfl⟩, ?_⟩
              simp only [GateExpr.eval, Bool.and_eq_true]; refine ⟨?_, ?_⟩
              · have heq := eqConstSliceExpr_eval (k := vCard)
                  (le_cfgInputWidth_bin_slot aCard vCard rBin rTerm n idx 2 (by decide))
                  rfl (fun _ => false) x (binRules idx).2.2.2.val (binRules idx).2.2.2.isLt cNT.isLt
                  (fun b => by simpa only [show (2 : Fin 3).val = 2 from rfl] using
                    encodeCFGInput_bin_nt aCard vCard rBin rTerm n binRules termRules w idx 2 b)
                rw [heq, congrArg (fun p => p.2.2) hrule]; simp
              · have ihC := ih (d2 + 1 - t.val) (by omega) (i + (t.val + 1)) j (by omega) hj
                  (by omega) cNT
                rw [ihC]; exact decide_eq_true hcMem

private theorem gateExpr_eval_indep_of_wf0 {inp : Nat} (f₁ f₂ : Nat → Bool) (x : Fin inp → Bool) :
    ∀ {e : GateExpr inp}, e.WF 0 → e.eval f₁ x = e.eval f₂ x
  | .wire g, h => absurd h (Nat.not_lt_zero _)
  | .input _, _ => rfl
  | .const _, _ => rfl
  | .not _, h => congrArg Bool.not (gateExpr_eval_indep_of_wf0 f₁ f₂ x h)
  | .and _ _, h => by
    simp [GateExpr.eval, gateExpr_eval_indep_of_wf0 f₁ f₂ x h.1,
      gateExpr_eval_indep_of_wf0 f₁ f₂ x h.2]
  | .or _ _, h => by
    simp [GateExpr.eval, gateExpr_eval_indep_of_wf0 f₁ f₂ x h.1,
      gateExpr_eval_indep_of_wf0 f₁ f₂ x h.2]

/-- Assemble all `(n + 1) * (n + 1) * vCard` CYK output gates into a single `BoolGate` circuit. -/
def buildCYKTableGates (aCard vCard rBin rTerm n : Nat) :
    Nat → List (BoolGate (cfgInputWidth aCard vCard rBin rTerm n)) × (Nat → Nat)
  | 0 => ([.const false], fun _ => 0)
  | idx + 1 =>
    let prev := buildCYKTableGates aCard vCard rBin rTerm n idx
    let totalEntries := (n + 1) * (n + 1) * vCard
    if idx < totalEntries then
      let stride := (n + 1) * vCard
      let i := idx / stride; let rem := idx % stride; let j := rem / vCard; let ntVal := rem % vCard
      if hnt : ntVal < vCard then
        let compiled := compileGateExpr prev.1
          (cykGateExpr aCard vCard rBin rTerm n (j - i) i j ⟨ntVal, hnt⟩)
        (compiled.1, fun k => if k = idx then compiled.2 else prev.2 k)
      else prev
    else prev

private theorem buildCYKTableGates_spec (aCard vCard rBin rTerm n : Nat) (t : Nat) :
    0 < (buildCYKTableGates aCard vCard rBin rTerm n t).1.length ∧
    ∀ idx : Nat, idx < min t ((n + 1) * (n + 1) * vCard) →
      (buildCYKTableGates aCard vCard rBin rTerm n t).2 idx <
        (buildCYKTableGates aCard vCard rBin rTerm n t).1.length ∧
      ∀ (x : Fin (cfgInputWidth aCard vCard rBin rTerm n) → Bool)
          (hnt : (idx % ((n + 1) * vCard)) % vCard < vCard),
        evalBoolGate (buildCYKTableGates aCard vCard rBin rTerm n t).1 x
          ((buildCYKTableGates aCard vCard rBin rTerm n t).2 idx) =
          (cykGateExpr aCard vCard rBin rTerm n
            ((idx % ((n + 1) * vCard)) / vCard - idx / ((n + 1) * vCard))
            (idx / ((n + 1) * vCard)) ((idx % ((n + 1) * vCard)) / vCard)
            ⟨(idx % ((n + 1) * vCard)) % vCard, hnt⟩).eval (fun _ => false) x := by
  induction t with
  | zero => simp [buildCYKTableGates]
  | succ t ih =>
    rcases ih with ⟨hpos_ih, hspec_ih⟩; dsimp only [buildCYKTableGates]
    set totalEntries := (n + 1) * (n + 1) * vCard
    by_cases hlt : t < totalEntries
    · simp only [hlt]
      set stride := (n + 1) * vCard; set i := t / stride; set rem := t % stride
      set j := rem / vCard; set ntVal := rem % vCard
      by_cases hnt : ntVal < vCard
      · simp only [hnt, ↓reduceDIte]
        set prev := buildCYKTableGates aCard vCard rBin rTerm n t
        set e := cykGateExpr aCard vCard rBin rTerm n (j - i) i j ⟨ntVal, hnt⟩
        set compiled := compileGateExpr prev.1 e
        have hcb := compileGateExpr_bounds e prev.1
        have hmin_t : min t totalEntries = t := Nat.min_eq_left (Nat.le_of_lt hlt)
        have hmin_s : min (t + 1) totalEntries = t + 1 := Nat.min_eq_left hlt
        refine ⟨lt_trans hpos_ih hcb.1, fun idx hidx => ?_⟩
        rw [hmin_s] at hidx
        by_cases hcur : idx = t
        · subst hcur; simp only [↓reduceIte]; refine ⟨hcb.2, fun x hnt' => ?_⟩
          have hwf0 := cykGateExpr_wf aCard vCard rBin rTerm n (j - i) i j ⟨ntVal, hnt⟩
          rw [compileGateExpr_eval x e prev.1 (hwf0.mono (Nat.zero_le prev.1.length))]
          exact gateExpr_eval_indep_of_wf0 (evalBoolGate prev.1 x) (fun _ => false) x hwf0
        · have hlt_t : idx < min t totalEntries := by rw [hmin_t]; omega
          obtain ⟨hlt_p, hev_p⟩ := hspec_ih idx hlt_t
          simp only [hcur, ↓reduceIte]
          refine ⟨lt_trans hlt_p hcb.1, fun x hnt' => ?_⟩
          rw [compileGateExpr_prefix e prev.1 hlt_p x]; exact hev_p x hnt'
      · have hv0 : vCard = 0 := by
          by_contra hvp; exact hnt (Nat.mod_lt _ (Nat.pos_of_ne_zero hvp))
        subst hv0; simp [totalEntries] at hlt
    · simp only [hlt]
      have hmin : min (t + 1) totalEntries = min t totalEntries := by
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      rw [hmin]; exact ⟨hpos_ih, hspec_ih⟩

end CYKWitness

section CYKParserInstance

/-- Total entries in the `(n + 1) × (n + 1) × vCard` CYK table. -/
def cykTableSize (vCard n : Nat) : Nat :=
  (n + 1) * (n + 1) * vCard

/-- Flat index of `(i, j, nt)` in `buildCYKTableGates`. -/
def cykFlatIdx {vCard n : Nat} (i j : Fin (n + 1)) (nt : Fin vCard) : Nat :=
  (i.val * (n + 1) + j.val) * vCard + nt.val

private theorem cykFlatIdx_lt {vCard n : Nat} (i j : Fin (n + 1)) (nt : Fin vCard) :
    cykFlatIdx i j nt < cykTableSize vCard n := by
  unfold cykFlatIdx cykTableSize
  have hi : i.val * (n + 1) + j.val < (n + 1) * (n + 1) := by
    calc i.val * (n + 1) + j.val
        < i.val * (n + 1) + (n + 1) := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * (n + 1) := by ring
      _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ i.isLt
  calc (i.val * (n + 1) + j.val) * vCard + nt.val
      < (i.val * (n + 1) + j.val) * vCard + vCard := Nat.add_lt_add_left nt.isLt _
    _ = (i.val * (n + 1) + j.val + 1) * vCard := by ring
    _ ≤ (n + 1) * (n + 1) * vCard := Nat.mul_le_mul_right _ hi

private theorem cykFlatIdx_decode {vCard n : Nat} (i j : Fin (n + 1)) (nt : Fin vCard) :
    let idx := cykFlatIdx i j nt
    let stride := (n + 1) * vCard
    idx / stride = i.val ∧
    (idx % stride) / vCard = j.val ∧
    (idx % stride) % vCard = nt.val := by
  intro idx stride
  have hv : 0 < vCard := lt_of_le_of_lt (Nat.zero_le _) nt.isLt
  have hs : 0 < stride := Nat.mul_pos (Nat.succ_pos n) hv
  have hrem_lt : j.val * vCard + nt.val < stride := by
    calc j.val * vCard + nt.val
        < j.val * vCard + vCard := Nat.add_lt_add_left nt.isLt _
      _ = (j.val + 1) * vCard := by ring
      _ ≤ (n + 1) * vCard := Nat.mul_le_mul_right _ j.isLt
  have hidx_eq : idx = (j.val * vCard + nt.val) + stride * i.val := by dsimp only [idx, cykFlatIdx, stride]; ring
  have hdiv : idx / stride = i.val := by
    rw [hidx_eq, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  have hmod : idx % stride = j.val * vCard + nt.val := by
    rw [hidx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  have hrem2 : j.val * vCard + nt.val = nt.val + vCard * j.val := by ring
  have hdiv2 : (idx % stride) / vCard = j.val := by
    rw [hmod, hrem2, Nat.add_mul_div_left _ _ hv, Nat.div_eq_of_lt nt.isLt, Nat.zero_add]
  have hmod2 : (idx % stride) % vCard = nt.val := by
    rw [hmod, hrem2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt nt.isLt]
  exact ⟨hdiv, hdiv2, hmod2⟩

/-- Explicit CYK straight-line Boolean circuit witness inhabiting `ClockedCFGCParser`
(`Nonempty ClockedCFGCParser`). -/
def cykClockedCFGCParser : ClockedCFGCParser where
  circ aCard vCard rBin rTerm n :=
    (buildCYKTableGates aCard vCard rBin rTerm n (cykTableSize vCard n)).1
  out aCard vCard rBin rTerm n i j nt :=
    (buildCYKTableGates aCard vCard rBin rTerm n (cykTableSize vCard n)).2 (cykFlatIdx i j nt)
  out_lt aCard vCard rBin rTerm n i j nt := by
    have hspec := (buildCYKTableGates_spec aCard vCard rBin rTerm n (cykTableSize vCard n)).2
      (cykFlatIdx i j nt) (by
        unfold cykTableSize
        rw [Nat.min_self]
        exact cykFlatIdx_lt i j nt)
    exact hspec.1
  correct aCard vCard rBin rTerm n ha hv binRules termRules G hBin hTerm w i j nt := by
    have hspec := (buildCYKTableGates_spec aCard vCard rBin rTerm n (cykTableSize vCard n)).2
      (cykFlatIdx i j nt) (by
        unfold cykTableSize
        rw [Nat.min_self]
        exact cykFlatIdx_lt i j nt)
    obtain ⟨hd, hj, hnt⟩ := cykFlatIdx_decode i j nt
    have hev := hspec.2 (encodeCFGInput aCard vCard rBin rTerm n binRules termRules w)
      (by rw [hnt]; exact nt.isLt)
    rw [hd, hj] at hev
    have hfin : (⟨(cykFlatIdx i j nt % ((n + 1) * vCard)) % vCard,
        by rw [hnt]; exact nt.isLt⟩ : Fin vCard) = nt := Fin.ext hnt
    rw [hfin] at hev
    rw [hev]
    exact cykGateExpr_eval_spec aCard vCard rBin rTerm n ha hv binRules termRules G hBin hTerm w
      (j.val - i.val) i.val j.val i.isLt j.isLt rfl nt

/-- Inhabitedness theorem: `ClockedCFGCParser` is constructively nonempty. -/
theorem cykClockedCFGCParser_nonempty : Nonempty ClockedCFGCParser :=
  ⟨cykClockedCFGCParser⟩

end CYKParserInstance

/-! ## Section 4: Constructive Lee (`2002`) Reduction (`ClockedCFGCParser → ClockedBMMSolver`) -/

section Lee02ClockedReduction

/-- Canonical nonterminal cardinality `3 * g² + 3 * ℓ + 1` for `LeeNT g ℓ`. -/
def leeVCard (g ℓ : Nat) : Nat := 3 * (g * g) + 3 * ℓ + 1

/-- `1 ≤ leeVCard g ℓ` unconditionally. -/
theorem leeVCard_pos (g ℓ : Nat) : 1 ≤ leeVCard g ℓ := by unfold leeVCard; omega

/-- Injection `LeeNT g ℓ → Fin (leeVCard g ℓ)`. -/
def leeNTToFin (g ℓ : Nat) : LeeNT g ℓ → Fin (leeVCard g ℓ)
  | .S i j => ⟨i.val * g + j.val, by
    unfold leeVCard; have : i.val * g + j.val < g * g := by nlinarith [i.isLt, j.isLt]
    omega⟩
  | .X i k => ⟨g * g + (i.val * g + k.val), by
    unfold leeVCard; have : i.val * g + k.val < g * g := by nlinarith [i.isLt, k.isLt]
    omega⟩
  | .Y k j => ⟨2 * (g * g) + (k.val * g + j.val), by
    unfold leeVCard; have : k.val * g + j.val < g * g := by nlinarith [k.isLt, j.isLt]
    omega⟩
  | .Z p => ⟨3 * (g * g) + p.val, by unfold leeVCard; have := p.isLt; omega⟩
  | .O q => ⟨3 * (g * g) + ℓ + q.val, by unfold leeVCard; have := q.isLt; omega⟩
  | .T r => ⟨3 * (g * g) + 2 * ℓ + 1 + r.val, by unfold leeVCard; have := r.isLt; omega⟩

/-- Inverse `Fin (leeVCard g ℓ) → LeeNT g ℓ`. -/
def finToLeeNT (g ℓ : Nat) (x : Fin (leeVCard g ℓ)) : LeeNT g ℓ :=
  if h1 : x.val < g * g then
    have hg : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    .S ⟨x.val / g, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ ⟨x.val % g, Nat.mod_lt _ hg⟩
  else if h2 : x.val < 2 * (g * g) then
    have hg : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at h2)
    let u := x.val - g * g; have hu : u < g * g := by omega
    .X ⟨u / g, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ ⟨u % g, Nat.mod_lt _ hg⟩
  else if h3 : x.val < 3 * (g * g) then
    have hg : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at h3)
    let u := x.val - 2 * (g * g); have hu : u < g * g := by omega
    .Y ⟨u / g, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ ⟨u % g, Nat.mod_lt _ hg⟩
  else if h4 : x.val < 3 * (g * g) + ℓ then .Z ⟨x.val - 3 * (g * g), by omega⟩
  else if h5 : x.val < 3 * (g * g) + 2 * ℓ + 1 then .O ⟨x.val - (3 * (g * g) + ℓ), by omega⟩
  else
    .T ⟨x.val - (3 * (g * g) + 2 * ℓ + 1), by
      have hx := x.isLt
      unfold leeVCard at hx
      omega⟩

private theorem finToLeeNT_leeNTToFin (g ℓ : Nat) (nt : LeeNT g ℓ) :
    finToLeeNT g ℓ (leeNTToFin g ℓ nt) = nt := by
  cases nt with
  | S i j =>
    have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hlt : i.val * g + j.val < g * g := by nlinarith [i.isLt, j.isLt]
    unfold leeNTToFin finToLeeNT; rw [dite_eq_left_of_eq_true (eq_true hlt)]; dsimp only
    have hrw : i.val * g + j.val = j.val + g * i.val := by ring
    simp only [LeeNT.S.injEq]
    constructor <;> apply Fin.ext <;> dsimp only <;>
      simp [hrw, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt j.isLt,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  | X i k =>
    have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hlt : i.val * g + k.val < g * g := by nlinarith [i.isLt, k.isLt]
    unfold leeNTToFin finToLeeNT; dsimp only
    rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
    have hsub : g * g + (i.val * g + k.val) - g * g = k.val + g * i.val := by
      rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm i.val g]
    simp only [LeeNT.X.injEq]; constructor <;> apply Fin.ext <;> dsimp only <;>
      simp [hsub, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt k.isLt,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  | Y k j =>
    have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hlt : k.val * g + j.val < g * g := by nlinarith [k.isLt, j.isLt]
    unfold leeNTToFin finToLeeNT; dsimp only
    rw [dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
    have hsub : 2 * (g * g) + (k.val * g + j.val) - 2 * (g * g) = j.val + g * k.val := by
      rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm k.val g]
    simp only [LeeNT.Y.injEq]; constructor <;> apply Fin.ext <;> dsimp only <;>
      simp [hsub, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt j.isLt,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  | Z p =>
    have hp := p.isLt
    unfold leeNTToFin finToLeeNT; dsimp only
    rw [dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
    simp only [LeeNT.Z.injEq]; apply Fin.ext; dsimp only; omega
  | O q =>
    have hq := q.isLt
    unfold leeNTToFin finToLeeNT; dsimp only
    rw [dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
    simp only [LeeNT.O.injEq]; apply Fin.ext; dsimp only; omega
  | T r =>
    have hr := r.isLt
    unfold leeNTToFin finToLeeNT; dsimp only
    rw [dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [LeeNT.T.injEq]; apply Fin.ext; dsimp only; omega

private theorem leeNTToFin_finToLeeNT (g ℓ : Nat) (x : Fin (leeVCard g ℓ)) :
    leeNTToFin g ℓ (finToLeeNT g ℓ x) = x := by
  unfold finToLeeNT
  split_ifs with h1 h2 h3 h4 h5
  · unfold leeNTToFin; apply Fin.ext
    dsimp only; rw [Nat.mul_comm (x.val / g) g, Nat.div_add_mod]
  · unfold leeNTToFin; apply Fin.ext
    dsimp only; rw [Nat.mul_comm ((x.val - g * g) / g) g, Nat.div_add_mod]; omega
  · unfold leeNTToFin; apply Fin.ext
    dsimp only; rw [Nat.mul_comm ((x.val - 2 * (g * g)) / g) g, Nat.div_add_mod]; omega
  · unfold leeNTToFin; apply Fin.ext; dsimp only; omega
  · unfold leeNTToFin; apply Fin.ext; dsimp only; omega
  · unfold leeNTToFin; apply Fin.ext; dsimp only; omega

/-- Explicit equivalence between `LeeNT g ℓ` and `Fin (leeVCard g ℓ)`. -/
def leeNTEquivFin (g ℓ : Nat) : LeeNT g ℓ ≃ Fin (leeVCard g ℓ) where
  toFun := leeNTToFin g ℓ
  invFun := finToLeeNT g ℓ
  left_inv := finToLeeNT_leeNTToFin g ℓ
  right_inv := leeNTToFin_finToLeeNT g ℓ

/-- Transport a `CNFGrammar Alpha V₁` across an equivalence `e : V₁ ≃ V₂`. -/
def transportGrammar {Alpha V₁ V₂ : Type} (G : CNFGrammar Alpha V₁) (e : V₁ ≃ V₂) :
    CNFGrammar Alpha V₂ where
  start := e G.start
  binary A B C := G.binary (e.symm A) (e.symm B) (e.symm C)
  terminal A a := G.terminal (e.symm A) a

private theorem derives_transportGrammar {Alpha V₁ V₂ : Type} (G : CNFGrammar Alpha V₁)
    (e : V₁ ≃ V₂) (A : V₁) (u : List Alpha) :
    Derives (transportGrammar G e) (e A) u ↔ Derives G A u := by
  constructor
  · intro hder
    suffices h : ∀ (B : V₂) (v : List Alpha), Derives (transportGrammar G e) B v →
        Derives G (e.symm B) v by
      simpa using h (e A) u hder
    intro B v h
    induction h with
    | @term B' a ht => exact Derives.term ht
    | @bin _ b c _ _ hbin _ _ ihb ihc => exact Derives.bin hbin ihb ihc
  · intro hder
    induction hder with
    | @term A' a ht =>
      exact Derives.term (by simpa [transportGrammar] using ht)
    | @bin _ b c _ _ hbin _ _ ihb ihc =>
      exact Derives.bin (by simpa [transportGrammar] using hbin) ihb ihc

/-- Exact parse-table preservation under `transportGrammar`. -/
theorem mem_nonAssocClosure_transportGrammar {Alpha V₁ V₂ : Type}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G : CNFGrammar Alpha V₁) (e : V₁ ≃ V₂) (w : List Alpha)
    (i j : Fin (w.length + 1)) (A : V₁) :
    e A ∈ nonAssocClosure (transportGrammar G e) (initWordMat (transportGrammar G e) w) i j ↔
      A ∈ nonAssocClosure G (initWordMat G w) i j := by
  rw [mem_nonAssocClosure_initWordMat_iff, mem_nonAssocClosure_initWordMat_iff,
    derives_transportGrammar]

/-- Exact rule-slot count for Lee (`2002`)'s CNF grammar at matrix size `m`. -/
def leeBinRuleSlots (m : Nat) : Nat :=
  leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m +
    (leeG m * leeEll m) * (leeG m * leeEll m) + (leeG m * leeEll m) * (leeG m * leeEll m)

/-- `leeBinRuleSlots m ≤ 25 * m ^ 2` for all `1 ≤ m`. -/
theorem leeBinRuleSlots_le {m : Nat} (hm : 1 ≤ m) : leeBinRuleSlots m ≤ 25 * m ^ 2 := by
  unfold leeBinRuleSlots
  have hg3 : (leeG m) ^ 3 ≤ 8 * m ^ 2 := leeG_cube_le hm
  have hg3' : leeG m * leeG m * leeG m ≤ 8 * m ^ 2 := by
    have : leeG m * leeG m * leeG m = (leeG m) ^ 3 := by ring
    rwa [this]
  have hgl : (leeG m * leeEll m) * (leeG m * leeEll m) ≤ 4 * m ^ 2 := by
    have h1 := Nat.pow_le_pow_left (leeG_mul_leeEll_le hm) 2
    have h2 : (leeG m * leeEll m) ^ 2 = (leeG m * leeEll m) * (leeG m * leeEll m) := by ring
    have h3 : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
    omega
  have hℓ : leeEll m ≤ m := leeEll_le_self hm
  have hm2 : m ≤ m ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) m
  have h1m2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
  omega

private theorem leeBinRuleSlots_sub_b4_lt {m : Nat} (idx : Fin (leeBinRuleSlots m))
    (hn4 : ¬ idx.val < leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m +
      (leeG m * leeEll m) * (leeG m * leeEll m)) :
    idx.val - (leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m +
      (leeG m * leeEll m) * (leeG m * leeEll m)) < (leeG m * leeEll m) * (leeG m * leeEll m) := by
  have := idx.isLt; unfold leeBinRuleSlots at this; omega

/-- Canonical binary-rule slot assignment for Lee (`2002`) parameterized by `A, B : BoolMat m`. -/
def leeBinRules {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m) :
    Fin (leeBinRuleSlots m) →
      Bool × Fin (leeVCard (leeG m) (leeEll m)) ×
        Fin (leeVCard (leeG m) (leeEll m)) × Fin (leeVCard (leeG m) (leeEll m)) :=
  fun idx =>
    let hg : 0 < leeG m := leeG_pos hm
    let hℓ : 0 < leeEll m := leeEll_pos m
    let e := leeNTEquivFin (leeG m) (leeEll m)
    let b0 := leeEll m
    let b1 := b0 + (leeEll m + 1)
    let b2 := b1 + leeEll m
    let b3 := b2 + leeG m * leeG m * leeG m
    let b4 := b3 + (leeG m * leeEll m) * (leeG m * leeEll m)
    if h0 : idx.val < b0 then
      if hp : idx.val = 0 then
        (false, e (.Z ⟨0, hℓ⟩), e (.Z ⟨0, hℓ⟩), e (.Z ⟨0, hℓ⟩))
      else
        (true, e (.Z ⟨idx.val, h0⟩), e (.Z ⟨0, hℓ⟩), e (.Z ⟨idx.val - 1, by omega⟩))
    else if h1 : idx.val < b1 then
      let q := idx.val - b0
      if hq : q = 0 then
        (false, e (.O ⟨0, Nat.zero_lt_succ (leeEll m)⟩),
          e (.O ⟨0, Nat.zero_lt_succ (leeEll m)⟩), e (.O ⟨0, Nat.zero_lt_succ (leeEll m)⟩))
      else
        (true, e (.O ⟨q, by omega⟩),
          e (.O ⟨0, Nat.zero_lt_succ (leeEll m)⟩), e (.O ⟨q - 1, by omega⟩))
    else if h2 : idx.val < b2 then
      let r := idx.val - b1
      if hr : r = 0 then
        (false, e (.T ⟨0, hℓ⟩), e (.T ⟨0, hℓ⟩), e (.T ⟨0, hℓ⟩))
      else
        (true, e (.T ⟨r, by omega⟩), e (.T ⟨0, hℓ⟩), e (.T ⟨r - 1, by omega⟩))
    else if h3 : idx.val < b3 then
      let u := idx.val - b2
      have hu : u < leeG m * leeG m * leeG m := by dsimp only [u, b2, b1, b0]; omega
      let i₁ : Fin (leeG m) := ⟨u / (leeG m * leeG m), Nat.div_lt_of_lt_mul (by
        have : leeG m * leeG m * leeG m = leeG m * (leeG m * leeG m) := by ring
        omega)⟩
      let rem := u % (leeG m * leeG m)
      have hrem : rem < leeG m * leeG m := Nat.mod_lt _ (Nat.mul_pos hg hg)
      let k₁ : Fin (leeG m) := ⟨rem / leeG m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let j₁ : Fin (leeG m) := ⟨rem % leeG m, Nat.mod_lt _ hg⟩
      (true, e (.S i₁ j₁), e (.X i₁ k₁), e (.Y k₁ j₁))
    else if h4 : idx.val < b4 then
      let u := idx.val - b3
      have hu : u < (leeG m * leeEll m) * (leeG m * leeEll m) := by omega
      let row := u / (leeG m * leeEll m)
      let col := u % (leeG m * leeEll m)
      have hgl : 0 < leeG m * leeEll m := Nat.mul_pos hg hℓ
      have hrow : row < leeG m * leeEll m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hcol : col < leeG m * leeEll m := Nat.mod_lt _ hgl
      let i₁ : Fin (leeG m) := ⟨row / leeEll m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let i₂ : Fin (leeEll m) := ⟨row % leeEll m, Nat.mod_lt _ hℓ⟩
      let k₁ : Fin (leeG m) := ⟨col / leeEll m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let k₂ : Fin (leeEll m + 1) :=
        ⟨col % leeEll m, lt_trans (Nat.mod_lt _ hℓ) (Nat.lt_succ_self (leeEll m))⟩
      let act := if hm_rc : row < m ∧ col < m then
        A ⟨row, hm_rc.1⟩ ⟨col, hm_rc.2⟩ else false
      (act, e (.X i₁ k₁), e (.Z i₂), e (.O k₂))
    else
      let u := idx.val - b4
      have hu : u < (leeG m * leeEll m) * (leeG m * leeEll m) :=
        leeBinRuleSlots_sub_b4_lt idx (by dsimp only [b4, b3, b2, b1, b0] at h4; exact h4)
      let row := u / (leeG m * leeEll m)
      let col := u % (leeG m * leeEll m)
      have hgl : 0 < leeG m * leeEll m := Nat.mul_pos hg hℓ
      have hrow : row < leeG m * leeEll m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hcol : col < leeG m * leeEll m := Nat.mod_lt _ hgl
      let k₁ : Fin (leeG m) := ⟨row / leeEll m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let k₂ : Fin (leeEll m) := ⟨row % leeEll m, Nat.mod_lt _ hℓ⟩
      let k₂' : Fin (leeEll m + 1) := ⟨leeEll m - 1 - k₂.val, by have := k₂.isLt; omega⟩
      let j₁ : Fin (leeG m) := ⟨col / leeEll m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let j₂ : Fin (leeEll m) := ⟨col % leeEll m, Nat.mod_lt _ hℓ⟩
      let act := if hm_rc : row < m ∧ col < m then
        B ⟨row, hm_rc.1⟩ ⟨col, hm_rc.2⟩ else false
      (act, e (.Y k₁ j₁), e (.O k₂'), e (.T j₂))

private theorem leeBinRules_Z0 {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m)
    (idx : Fin (leeBinRuleSlots m)) (hp : idx.val = 0) :
    (leeBinRules hm A B idx).1 = false := by
  have h0 : idx.val < leeEll m := by rw [hp]; exact leeEll_pos m
  unfold leeBinRules; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true h0), dite_eq_left_of_eq_true (eq_true hp)]

private theorem leeBinRules_Z {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m)
    (idx : Fin (leeBinRuleSlots m)) (h0 : idx.val < leeEll m) (hp : idx.val ≠ 0) :
    leeBinRules hm A B idx =
      (true, leeNTEquivFin (leeG m) (leeEll m) (.Z ⟨idx.val, h0⟩),
        leeNTEquivFin (leeG m) (leeEll m) (.Z ⟨0, leeEll_pos m⟩),
        leeNTEquivFin (leeG m) (leeEll m) (.Z ⟨idx.val - 1, by omega⟩)) := by
  unfold leeBinRules; dsimp only
  exact (dite_eq_left_of_eq_true (eq_true h0)).trans (dite_eq_right_of_eq_false (eq_false hp))

private theorem leeBinRules_O0 {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m)
    (idx : Fin (leeBinRuleSlots m)) (hn0 : ¬ idx.val < leeEll m)
    (h1 : idx.val < leeEll m + (leeEll m + 1)) (hq : idx.val - leeEll m = 0) :
    (leeBinRules hm A B idx).1 = false := by
  unfold leeBinRules; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hn0), dite_eq_left_of_eq_true (eq_true h1),
    dite_eq_left_of_eq_true (eq_true hq)]

private theorem leeBinRules_O {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m)
    (idx : Fin (leeBinRuleSlots m)) (hn0 : ¬ idx.val < leeEll m)
    (h1 : idx.val < leeEll m + (leeEll m + 1)) (hq : idx.val - leeEll m ≠ 0) :
    leeBinRules hm A B idx =
      (true, leeNTEquivFin (leeG m) (leeEll m) (.O ⟨idx.val - leeEll m, by omega⟩),
        leeNTEquivFin (leeG m) (leeEll m) (.O ⟨0, Nat.zero_lt_succ _⟩),
        leeNTEquivFin (leeG m) (leeEll m) (.O ⟨idx.val - leeEll m - 1, by omega⟩)) := by
  unfold leeBinRules; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hn0), dite_eq_left_of_eq_true (eq_true h1)]
  exact dite_eq_right_of_eq_false (eq_false hq)

private theorem leeBinRules_T0 {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m)
    (idx : Fin (leeBinRuleSlots m)) (hn0 : ¬ idx.val < leeEll m)
    (hn1 : ¬ idx.val < leeEll m + (leeEll m + 1))
    (h2 : idx.val < leeEll m + (leeEll m + 1) + leeEll m)
    (hr : idx.val - (leeEll m + (leeEll m + 1)) = 0) :
    (leeBinRules hm A B idx).1 = false := by
  unfold leeBinRules; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hn0), dite_eq_right_of_eq_false (eq_false hn1),
    dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true hr)]

private theorem leeBinRules_T {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m)
    (idx : Fin (leeBinRuleSlots m)) (hn0 : ¬ idx.val < leeEll m)
    (hn1 : ¬ idx.val < leeEll m + (leeEll m + 1))
    (h2 : idx.val < leeEll m + (leeEll m + 1) + leeEll m)
    (hr : idx.val - (leeEll m + (leeEll m + 1)) ≠ 0) :
    leeBinRules hm A B idx =
      (true,
        leeNTEquivFin (leeG m) (leeEll m) (.T ⟨idx.val - (leeEll m + (leeEll m + 1)), by omega⟩),
        leeNTEquivFin (leeG m) (leeEll m) (.T ⟨0, leeEll_pos m⟩),
        leeNTEquivFin (leeG m) (leeEll m) (.T ⟨idx.val - (leeEll m + (leeEll m + 1)) - 1, by omega⟩)) := by
  unfold leeBinRules; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hn0), dite_eq_right_of_eq_false (eq_false hn1),
    dite_eq_left_of_eq_true (eq_true h2)]
  exact dite_eq_right_of_eq_false (eq_false hr)

private theorem leeBinRules_S {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m)
    (idx : Fin (leeBinRuleSlots m)) (hn0 : ¬ idx.val < leeEll m)
    (hn1 : ¬ idx.val < leeEll m + (leeEll m + 1))
    (hn2 : ¬ idx.val < leeEll m + (leeEll m + 1) + leeEll m)
    (h3 : idx.val < leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m) :
    leeBinRules hm A B idx =
      (let hg := leeG_pos hm
       let e := leeNTEquivFin (leeG m) (leeEll m)
       let u := idx.val - (leeEll m + (leeEll m + 1) + leeEll m)
       have hu : u < leeG m * leeG m * leeG m := by dsimp only [u]; omega
       let i₁ : Fin (leeG m) := ⟨u / (leeG m * leeG m), Nat.div_lt_of_lt_mul (by
         have : leeG m * leeG m * leeG m = leeG m * (leeG m * leeG m) := by ring
         omega)⟩
       let rem := u % (leeG m * leeG m)
       have hrem : rem < leeG m * leeG m := Nat.mod_lt _ (Nat.mul_pos hg hg)
       let k₁ : Fin (leeG m) := ⟨rem / leeG m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
       let j₁ : Fin (leeG m) := ⟨rem % leeG m, Nat.mod_lt _ hg⟩
       (true, e (.S i₁ j₁), e (.X i₁ k₁), e (.Y k₁ j₁))) := by
  unfold leeBinRules; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hn0), dite_eq_right_of_eq_false (eq_false hn1),
    dite_eq_right_of_eq_false (eq_false hn2), dite_eq_left_of_eq_true (eq_true h3)]

private theorem leeBinRules_X {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m)
    (idx : Fin (leeBinRuleSlots m)) (hn0 : ¬ idx.val < leeEll m)
    (hn1 : ¬ idx.val < leeEll m + (leeEll m + 1))
    (hn2 : ¬ idx.val < leeEll m + (leeEll m + 1) + leeEll m)
    (hn3 : ¬ idx.val < leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m)
    (h4 : idx.val < leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m +
      (leeG m * leeEll m) * (leeG m * leeEll m)) :
    leeBinRules hm A B idx =
      (let hg := leeG_pos hm
       let hℓ := leeEll_pos m
       let e := leeNTEquivFin (leeG m) (leeEll m)
       let u := idx.val - (leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m)
       let row := u / (leeG m * leeEll m)
       let col := u % (leeG m * leeEll m)
       have hgl : 0 < leeG m * leeEll m := Nat.mul_pos hg hℓ
       have hu : u < (leeG m * leeEll m) * (leeG m * leeEll m) := by dsimp only [u]; omega
       have hrow : row < leeG m * leeEll m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
       have hcol : col < leeG m * leeEll m := Nat.mod_lt _ hgl
       let i₁ : Fin (leeG m) := ⟨row / leeEll m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
       let i₂ : Fin (leeEll m) := ⟨row % leeEll m, Nat.mod_lt _ hℓ⟩
       let k₁ : Fin (leeG m) := ⟨col / leeEll m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
       let k₂ : Fin (leeEll m + 1) :=
         ⟨col % leeEll m, lt_trans (Nat.mod_lt _ hℓ) (Nat.lt_succ_self (leeEll m))⟩
       let act := if hm_rc : row < m ∧ col < m then A ⟨row, hm_rc.1⟩ ⟨col, hm_rc.2⟩ else false
       (act, e (.X i₁ k₁), e (.Z i₂), e (.O k₂))) := by
  unfold leeBinRules; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hn0), dite_eq_right_of_eq_false (eq_false hn1),
    dite_eq_right_of_eq_false (eq_false hn2), dite_eq_right_of_eq_false (eq_false hn3),
    dite_eq_left_of_eq_true (eq_true h4)]

private theorem leeBinRules_Y {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m)
    (idx : Fin (leeBinRuleSlots m)) (hn0 : ¬ idx.val < leeEll m)
    (hn1 : ¬ idx.val < leeEll m + (leeEll m + 1))
    (hn2 : ¬ idx.val < leeEll m + (leeEll m + 1) + leeEll m)
    (hn3 : ¬ idx.val < leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m)
    (hn4 : ¬ idx.val < leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m +
      (leeG m * leeEll m) * (leeG m * leeEll m)) :
    leeBinRules hm A B idx =
      (let hg := leeG_pos hm
       let hℓ := leeEll_pos m
       let e := leeNTEquivFin (leeG m) (leeEll m)
       let u := idx.val - (leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m +
         (leeG m * leeEll m) * (leeG m * leeEll m))
       have hu : u < (leeG m * leeEll m) * (leeG m * leeEll m) := leeBinRuleSlots_sub_b4_lt idx hn4
       let row := u / (leeG m * leeEll m)
       let col := u % (leeG m * leeEll m)
       have hgl : 0 < leeG m * leeEll m := Nat.mul_pos hg hℓ
       have hrow : row < leeG m * leeEll m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
       have hcol : col < leeG m * leeEll m := Nat.mod_lt _ hgl
       let k₁ : Fin (leeG m) := ⟨row / leeEll m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
       let k₂ : Fin (leeEll m) := ⟨row % leeEll m, Nat.mod_lt _ hℓ⟩
       let k₂' : Fin (leeEll m + 1) := ⟨leeEll m - 1 - k₂.val, by have := k₂.isLt; omega⟩
       let j₁ : Fin (leeG m) := ⟨col / leeEll m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
       let j₂ : Fin (leeEll m) := ⟨col % leeEll m, Nat.mod_lt _ hℓ⟩
       let act := if hm_rc : row < m ∧ col < m then B ⟨row, hm_rc.1⟩ ⟨col, hm_rc.2⟩ else false
       (act, e (.Y k₁ j₁), e (.O k₂'), e (.T j₂))) := by
  unfold leeBinRules; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hn0), dite_eq_right_of_eq_false (eq_false hn1),
    dite_eq_right_of_eq_false (eq_false hn2), dite_eq_right_of_eq_false (eq_false hn3),
    dite_eq_right_of_eq_false (eq_false hn4)]

private theorem leeBinRules_indep_lt {m : Nat} (hm : 1 ≤ m) (A₁ B₁ A₂ B₂ : BoolMat m)
    (idx : Fin (leeBinRuleSlots m))
    (hlt : idx.val < leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m) :
    leeBinRules hm A₁ B₁ idx = leeBinRules hm A₂ B₂ idx := by
  unfold leeBinRules; dsimp only
  by_cases h0 : idx.val < leeEll m
  · rw [dite_eq_left_of_eq_true (eq_true h0), dite_eq_left_of_eq_true (eq_true h0)]
  · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h0)]
    by_cases h1 : idx.val < leeEll m + (leeEll m + 1)
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1)]
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : idx.val < leeEll m + (leeEll m + 1) + leeEll m
      · rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2)]
      · rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h2)]
        rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]

private theorem leeBinRules_snd_indep {m : Nat} (hm : 1 ≤ m) (A₁ B₁ A₂ B₂ : BoolMat m)
    (idx : Fin (leeBinRuleSlots m)) :
    (leeBinRules hm A₁ B₁ idx).2 = (leeBinRules hm A₂ B₂ idx).2 := by
  by_cases h0 : idx.val < leeEll m
  · exact congrArg Prod.snd (leeBinRules_indep_lt hm A₁ B₁ A₂ B₂ idx (by omega))
  · by_cases h1 : idx.val < leeEll m + (leeEll m + 1)
    · exact congrArg Prod.snd (leeBinRules_indep_lt hm A₁ B₁ A₂ B₂ idx (by omega))
    · by_cases h2 : idx.val < leeEll m + (leeEll m + 1) + leeEll m
      · exact congrArg Prod.snd (leeBinRules_indep_lt hm A₁ B₁ A₂ B₂ idx (by omega))
      · by_cases h3 : idx.val < leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m
        · exact congrArg Prod.snd (leeBinRules_indep_lt hm A₁ B₁ A₂ B₂ idx h3)
        · by_cases h4 : idx.val < leeEll m + (leeEll m + 1) + leeEll m +
              leeG m * leeG m * leeG m + (leeG m * leeEll m) * (leeG m * leeEll m)
          · rw [leeBinRules_X hm A₁ B₁ idx h0 h1 h2 h3 h4, leeBinRules_X hm A₂ B₂ idx h0 h1 h2 h3 h4]
          · rw [leeBinRules_Y hm A₁ B₁ idx h0 h1 h2 h3 h4, leeBinRules_Y hm A₂ B₂ idx h0 h1 h2 h3 h4]

/-- Canonical `3` terminal rule slots for Lee (`2002`). -/
def leeTermRules (m : Nat) :
    Fin 3 → Bool × Fin (leeVCard (leeG m) (leeEll m)) × Fin 3 :=
  fun idx =>
    let e := leeNTEquivFin (leeG m) (leeEll m)
    match idx.val with
    | 0 => (true, e (.Z ⟨0, leeEll_pos m⟩), 0)
    | 1 => (true, e (.O ⟨0, Nat.zero_lt_succ _⟩), 1)
    | _ => (true, e (.T ⟨0, leeEll_pos m⟩), 2)

/-- Fixed delimiter string `leeString (leeEll m)` indexed by `Fin (3 * leeEll m + 1)`. -/
def leeWordFn (m : Nat) : Fin (3 * leeEll m + 1) → Fin 3 :=
  fun pos =>
    let ℓ := leeEll m
    if pos.val < ℓ then 0
    else if pos.val < 2 * ℓ + 1 then 1
    else 2

private theorem list_ofFn_leeWordFn (m : Nat) :
    List.ofFn (leeWordFn m) = leeString (leeEll m) := by
  apply List.ext_getElem
  · simp [leeString_length]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, leeWordFn]
    unfold leeString at hi2 ⊢
    by_cases hi0 : i < leeEll m
    · simp only [hi0, ↓reduceIte]
      have hl1 : i < (List.replicate (leeEll m) (0 : Fin 3) ++
          List.replicate (leeEll m + 1) 1).length := by
        simp only [List.length_append, List.length_replicate]; omega
      have hl2 : i < (List.replicate (leeEll m) (0 : Fin 3)).length := by
        simp only [List.length_replicate]; exact hi0
      rw [List.getElem_append_left hl1, List.getElem_append_left hl2, List.getElem_replicate]
    · by_cases hi1' : i < 2 * leeEll m + 1
      · simp only [hi0, hi1', ↓reduceIte]
        have hl1 : i < (List.replicate (leeEll m) (0 : Fin 3) ++
            List.replicate (leeEll m + 1) 1).length := by
          simp only [List.length_append, List.length_replicate]; omega
        have hr2 : (List.replicate (leeEll m) (0 : Fin 3)).length ≤ i := by
          simp only [List.length_replicate]; omega
        rw [List.getElem_append_left hl1, List.getElem_append_right hr2, List.getElem_replicate]
      · simp only [hi0, hi1', ↓reduceIte]
        have hr1 : (List.replicate (leeEll m) (0 : Fin 3) ++
            List.replicate (leeEll m + 1) 1).length ≤ i := by
          simp only [List.length_append, List.length_replicate]; omega
        rw [List.getElem_append_right hr1, List.getElem_replicate]

private theorem padBoolMat_eq_true_iff {m N : Nat} (hle : m ≤ N) (M : BoolMat m)
    {row col : Nat} (hr : row < N) (hc : col < N) :
    padBoolMat hle M ⟨row, hr⟩ ⟨col, hc⟩ = true ↔
      ∃ h : row < m ∧ col < m, M ⟨row, h.1⟩ ⟨col, h.2⟩ = true := by
  unfold padBoolMat; dsimp only
  by_cases hrm : row < m
  · rw [dite_eq_left_of_eq_true (eq_true hrm)]
    by_cases hcm : col < m
    · rw [dite_eq_left_of_eq_true (eq_true hcm)]
      exact ⟨fun h => ⟨⟨hrm, hcm⟩, h⟩, fun ⟨_, h⟩ => h⟩
    · rw [dite_eq_right_of_eq_false (eq_false hcm)]
      exact ⟨fun h => absurd h Bool.false_ne_true, fun ⟨h, _⟩ => absurd h.2 hcm⟩
  · rw [dite_eq_right_of_eq_false (eq_false hrm)]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun ⟨h, _⟩ => absurd h.1 hrm⟩

private theorem leeBinRules_spec {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m) :
    let g := leeG m
    let ℓ := leeEll m
    let e := leeNTEquivFin g ℓ
    let A' := padBoolMat (le_leeG_mul_leeEll hm) A
    let B' := padBoolMat (le_leeG_mul_leeEll hm) B
    let G := transportGrammar (leeGrammar (leeG_pos hm) (leeEll_pos m) A' B') e
    ∀ X Y Z, G.binary X Y Z = true ↔
      ∃ idx, (leeBinRules hm A B idx).1 = true ∧ (leeBinRules hm A B idx).2 = (X, Y, Z) := by
  intro g ℓ e A' B' G X Y Z
  have hg := leeG_pos hm
  have hℓ := leeEll_pos m
  have hgl : 0 < g * ℓ := Nat.mul_pos hg hℓ
  let b0 := ℓ; let b1 := b0 + (ℓ + 1); let b2 := b1 + ℓ
  let b3 := b2 + g * g * g; let b4 := b3 + (g * ℓ) * (g * ℓ)
  let X' := e.symm X; let Y' := e.symm Y; let Z' := e.symm Z
  have heX : X = e X' := (e.apply_symm_apply X).symm
  have heY : Y = e Y' := (e.apply_symm_apply Y).symm
  have heZ : Z = e Z' := (e.apply_symm_apply Z).symm
  constructor
  · intro hbin
    change (leeGrammar hg hℓ A' B').binary X' Y' Z' = true at hbin
    cases hX' : X' with
    | Z p' =>
      rw [hX'] at hbin; dsimp only [leeGrammar] at hbin
      cases hY' : Y' with
      | Z p0 =>
        cases hZ' : Z' with
        | Z p =>
          rw [hY', hZ'] at hbin; simp only [decide_eq_true_eq] at hbin
          rcases hbin with ⟨hp0, hpeq⟩
          have hp'_ne : p'.val ≠ 0 := by omega
          let idx : Fin (leeBinRuleSlots m) := ⟨p'.val, by
            unfold leeBinRuleSlots; have := p'.isLt; omega⟩
          refine ⟨idx, by rw [leeBinRules_Z hm A B idx p'.isLt hp'_ne], ?_⟩
          rw [leeBinRules_Z hm A B idx p'.isLt hp'_ne]; dsimp only [e, g, ℓ] at heX heY heZ ⊢
          have h1 : ∀ hp, (⟨p'.val, hp⟩ : Fin (leeEll m)) = p' := fun _ => Fin.ext rfl
          have h2 : (⟨0, leeEll_pos m⟩ : Fin (leeEll m)) = p0 := Fin.ext hp0.symm
          have h3 : ∀ hp, (⟨p'.val - 1, hp⟩ : Fin (leeEll m)) = p := fun _ =>
            Fin.ext (by dsimp only; omega)
          rw [heX, heY, heZ, hX', hY', hZ', h1, h2, h3]
        | _ => rw [hY', hZ'] at hbin; exact absurd hbin Bool.false_ne_true
      | _ => rw [hY'] at hbin; exact absurd hbin Bool.false_ne_true
    | O q' =>
      rw [hX'] at hbin; dsimp only [leeGrammar] at hbin
      cases hY' : Y' with
      | O q0 =>
        cases hZ' : Z' with
        | O q =>
          rw [hY', hZ'] at hbin; simp only [decide_eq_true_eq] at hbin
          rcases hbin with ⟨hq0, hqeq⟩
          have hq'_ne : q'.val ≠ 0 := by omega
          let idx : Fin (leeBinRuleSlots m) := ⟨b0 + q'.val, by
            unfold leeBinRuleSlots; dsimp only [b0]; have := q'.isLt; omega⟩
          have hsub : idx.val - leeEll m = q'.val := by dsimp only [idx, b0]; omega
          refine ⟨idx, by rw [leeBinRules_O hm A B idx (by dsimp only [idx, b0]; omega)
            (by dsimp only [idx, b0]; have := q'.isLt; omega) (by rw [hsub]; exact hq'_ne)], ?_⟩
          rw [leeBinRules_O hm A B idx (by dsimp only [idx, b0]; omega)
            (by dsimp only [idx, b0]; have := q'.isLt; omega) (by rw [hsub]; exact hq'_ne)]
          have hf1 : ∀ hp, (⟨idx.val - leeEll m, hp⟩ : Fin (leeEll m + 1)) = q' :=
            fun _ => Fin.ext hsub
          have hf2 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (leeEll m + 1)) = q0 := Fin.ext hq0.symm
          have hf3_n : idx.val - leeEll m - 1 = q.val := by rw [hsub]; omega
          have hf3 : ∀ hp, (⟨idx.val - leeEll m - 1, hp⟩ : Fin (leeEll m + 1)) = q :=
            fun _ => Fin.ext hf3_n
          dsimp only [e, g, ℓ] at heX heY heZ ⊢
          rw [heX, heY, heZ, hX', hY', hZ', hf1, hf2, hf3]
        | _ => rw [hY', hZ'] at hbin; exact absurd hbin Bool.false_ne_true
      | _ => rw [hY'] at hbin; exact absurd hbin Bool.false_ne_true
    | T r' =>
      rw [hX'] at hbin; dsimp only [leeGrammar] at hbin
      cases hY' : Y' with
      | T r0 =>
        cases hZ' : Z' with
        | T r =>
          rw [hY', hZ'] at hbin; simp only [decide_eq_true_eq] at hbin
          rcases hbin with ⟨hr0, hreq⟩
          have hr'_ne : r'.val ≠ 0 := by omega
          let idx : Fin (leeBinRuleSlots m) := ⟨b1 + r'.val, by
            unfold leeBinRuleSlots; dsimp only [b1, b0]; have := r'.isLt; omega⟩
          have hsub : idx.val - (leeEll m + (leeEll m + 1)) = r'.val := by
            dsimp only [idx, b1, b0]; omega
          refine ⟨idx, by rw [leeBinRules_T hm A B idx (by dsimp only [idx, b1, b0]; omega)
            (by dsimp only [idx, b1, b0]; omega) (by dsimp only [idx, b1, b0]; have := r'.isLt; omega)
            (by rw [hsub]; exact hr'_ne)], ?_⟩
          rw [leeBinRules_T hm A B idx (by dsimp only [idx, b1, b0]; omega)
            (by dsimp only [idx, b1, b0]; omega) (by dsimp only [idx, b1, b0]; have := r'.isLt; omega)
            (by rw [hsub]; exact hr'_ne)]
          have hf1 : ∀ hp, (⟨idx.val - (leeEll m + (leeEll m + 1)), hp⟩ : Fin (leeEll m)) = r' :=
            fun _ => Fin.ext hsub
          have hf2 : (⟨0, leeEll_pos m⟩ : Fin (leeEll m)) = r0 := Fin.ext hr0.symm
          have hf3_n : idx.val - (leeEll m + (leeEll m + 1)) - 1 = r.val := by rw [hsub]; omega
          have hf3 : ∀ hp, (⟨idx.val - (leeEll m + (leeEll m + 1)) - 1, hp⟩ : Fin (leeEll m)) =
              r := fun _ => Fin.ext hf3_n
          dsimp only [e, g, ℓ] at heX heY heZ ⊢
          rw [heX, heY, heZ, hX', hY', hZ', hf1, hf2, hf3]
        | _ => rw [hY', hZ'] at hbin; exact absurd hbin Bool.false_ne_true
      | _ => rw [hY'] at hbin; exact absurd hbin Bool.false_ne_true
    | S i₁ j₁ =>
      rw [hX'] at hbin; dsimp only [leeGrammar] at hbin
      cases hY' : Y' with
      | X i₁' k₁ =>
        cases hZ' : Z' with
        | Y k₁' j₁' =>
          rw [hY', hZ'] at hbin; simp only [decide_eq_true_eq] at hbin
          rcases hbin with ⟨rfl, rfl, rfl⟩
          let u := (i₁.val * g + k₁.val) * g + j₁.val
          have hu : u < g * g * g := by dsimp only [u]; nlinarith [i₁.isLt, k₁.isLt, j₁.isLt]
          let idx : Fin (leeBinRuleSlots m) := ⟨b2 + u, by
            unfold leeBinRuleSlots; dsimp only [b2, b1, b0, g, ℓ] at hu ⊢; omega⟩
          have hsub : idx.val - (leeEll m + (leeEll m + 1) + leeEll m) = u := by
            dsimp only [idx, b2, b1, b0]; omega
          have h1 : k₁.val * g + j₁.val < g * g := by nlinarith [k₁.isLt, j₁.isLt]
          have ⟨hdiv_i, hrem_eq⟩ := div_mod_add_right (q := i₁.val) h1
          have hdiv_i' : u / (g * g) = i₁.val := by
            rw [show u = i₁.val * (g * g) + (k₁.val * g + j₁.val) from by dsimp only [u]; ring]
            exact hdiv_i
          have hrem_eq' : u % (g * g) = k₁.val * g + j₁.val := by
            rw [show u = i₁.val * (g * g) + (k₁.val * g + j₁.val) from by dsimp only [u]; ring]
            exact hrem_eq
          have ⟨hdiv_k, hmod_j⟩ := div_mod_add_right (q := k₁.val) j₁.isLt
          refine ⟨idx, by rw [leeBinRules_S hm A B idx (by dsimp only [idx, b2, b1, b0]; omega)
            (by dsimp only [idx, b2, b1, b0]; omega) (by dsimp only [idx, b2, b1, b0]; omega)
            (by dsimp only [idx, b2, b1, b0, g, ℓ] at hu ⊢; omega)], ?_⟩
          rw [leeBinRules_S hm A B idx (by dsimp only [idx, b2, b1, b0]; omega)
            (by dsimp only [idx, b2, b1, b0]; omega) (by dsimp only [idx, b2, b1, b0]; omega)
            (by dsimp only [idx, b2, b1, b0, g, ℓ] at hu ⊢; omega)]
          dsimp only
          have hi_nat : (idx.val - (leeEll m + (leeEll m + 1) + leeEll m)) / (g * g) = i₁.val := by
            rw [hsub, hdiv_i']
          have hk_nat : ((idx.val - (leeEll m + (leeEll m + 1) + leeEll m)) % (g * g)) / g =
              k₁.val := by rw [hsub, hrem_eq', hdiv_k]
          have hj_nat : ((idx.val - (leeEll m + (leeEll m + 1) + leeEll m)) % (g * g)) % g =
              j₁.val := by rw [hsub, hrem_eq', hmod_j]
          have hi : ∀ hp, (⟨(idx.val - (leeEll m + (leeEll m + 1) + leeEll m)) / (g * g), hp⟩ :
              Fin g) = i₁ := fun _ => Fin.ext hi_nat
          have hk : ∀ hp, (⟨((idx.val - (leeEll m + (leeEll m + 1) + leeEll m)) % (g * g)) / g,
              hp⟩ : Fin g) = k₁ := fun _ => Fin.ext hk_nat
          have hj : ∀ hp, (⟨((idx.val - (leeEll m + (leeEll m + 1) + leeEll m)) % (g * g)) % g,
              hp⟩ : Fin g) = j₁ := fun _ => Fin.ext hj_nat
          dsimp only [e, g, ℓ] at heX heY heZ ⊢; rw [heX, heY, heZ, hX', hY', hZ', hi, hk, hj]
        | _ => rw [hY', hZ'] at hbin; exact absurd hbin Bool.false_ne_true
      | _ => rw [hY'] at hbin; exact absurd hbin Bool.false_ne_true
    | X i₁ k₁ =>
      rw [hX'] at hbin; dsimp only [leeGrammar] at hbin
      cases hY' : Y' with
      | Z i₂ =>
        cases hZ' : Z' with
        | O k₂ =>
          rw [hY', hZ'] at hbin; dsimp only at hbin
          by_cases hk₂ : k₂.val < ℓ
          · rw [dite_eq_left_of_eq_true (eq_true hk₂)] at hbin
            let row := (packIdx i₁ i₂).val; let col := (packIdx k₁ ⟨k₂.val, hk₂⟩).val
            have hrow : row < g * ℓ := (packIdx i₁ i₂).isLt
            have hcol : col < g * ℓ := (packIdx k₁ ⟨k₂.val, hk₂⟩).isLt
            let u := row * (g * ℓ) + col
            have hu : u < (g * ℓ) * (g * ℓ) := by dsimp only [u]; nlinarith
            let idx : Fin (leeBinRuleSlots m) := ⟨b3 + u, by
              unfold leeBinRuleSlots; dsimp only [b3, b2, b1, b0, g, ℓ] at hu ⊢; omega⟩
            have hsub : idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                leeG m * leeG m * leeG m) = u := by dsimp only [idx, b3, b2, b1, b0, g, ℓ]; omega
            have ⟨hrow_eq, hcol_eq⟩ := div_mod_add_right (q := row) hcol
            have ⟨hrow_div, hrow_mod⟩ := div_mod_add_right (q := i₁.val) i₂.isLt
            have ⟨hcol_div, hcol_mod⟩ := div_mod_add_right (q := k₁.val) hk₂
            obtain ⟨hm_rc, hA_eq⟩ := (padBoolMat_eq_true_iff (le_leeG_mul_leeEll hm) A hrow hcol).mp hbin
            have hmu : u / (g * ℓ) < m ∧ u % (g * ℓ) < m := by rw [hrow_eq, hcol_eq]; exact hm_rc
            refine ⟨idx, ?_, ?_⟩ <;> rw [leeBinRules_X hm A B idx
              (by dsimp only [idx, b3, b2, b1, b0]; omega)
              (by dsimp only [idx, b3, b2, b1, b0]; omega)
              (by dsimp only [idx, b3, b2, b1, b0]; omega)
              (by dsimp only [idx, b3, b2, b1, b0, g, ℓ]; omega)
              (by dsimp only [idx, b3, b2, b1, b0, g, ℓ] at hu ⊢; omega)]
            · dsimp only; rw [hsub, dite_eq_left_of_eq_true (eq_true hmu)]
              exact Eq.trans (congrArg₂ A (Fin.ext hrow_eq) (Fin.ext hcol_eq)) hA_eq
            · dsimp only
              have hi1_n : ((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m)) / (g * ℓ)) / ℓ = i₁.val := by
                rw [hsub, hrow_eq]; dsimp only [row, packIdx]; rw [hrow_div]
              have hi2_n : ((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m)) / (g * ℓ)) % ℓ = i₂.val := by
                rw [hsub, hrow_eq]; dsimp only [row, packIdx]; rw [hrow_mod]
              have hk1_n : ((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m)) % (g * ℓ)) / ℓ = k₁.val := by
                rw [hsub, hcol_eq]; dsimp only [col, packIdx]; rw [hcol_div]
              have hk2_n : ((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m)) % (g * ℓ)) % ℓ = k₂.val := by
                rw [hsub, hcol_eq]; dsimp only [col, packIdx]; rw [hcol_mod]
              have hi1 : ∀ hp, (⟨((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m)) / (g * ℓ)) / ℓ, hp⟩ : Fin g) = i₁ := fun _ => Fin.ext hi1_n
              have hi2 : ∀ hp, (⟨((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m)) / (g * ℓ)) % ℓ, hp⟩ : Fin ℓ) = i₂ := fun _ => Fin.ext hi2_n
              have hk1 : ∀ hp, (⟨((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m)) % (g * ℓ)) / ℓ, hp⟩ : Fin g) = k₁ := fun _ => Fin.ext hk1_n
              have hk2f : ∀ hp, (⟨((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m)) % (g * ℓ)) % ℓ, hp⟩ : Fin (ℓ + 1)) = k₂ :=
                fun _ => Fin.ext hk2_n
              dsimp only [e, g, ℓ] at heX heY heZ ⊢
              rw [heX, heY, heZ, hX', hY', hZ', hi1, hi2, hk1, hk2f]
          · rw [dite_eq_right_of_eq_false (eq_false hk₂)] at hbin
            exact absurd hbin Bool.false_ne_true
        | _ => rw [hY', hZ'] at hbin; exact absurd hbin Bool.false_ne_true
      | _ => rw [hY'] at hbin; exact absurd hbin Bool.false_ne_true
    | Y k₁ j₁ =>
      rw [hX'] at hbin; dsimp only [leeGrammar] at hbin
      cases hY' : Y' with
      | O k₂' =>
        cases hZ' : Z' with
        | T j₂ =>
          rw [hY', hZ'] at hbin; dsimp only at hbin
          by_cases hk₂' : k₂'.val < ℓ
          · rw [dite_eq_left_of_eq_true (eq_true hk₂')] at hbin
            let k₂ : Fin ℓ := ⟨ℓ - 1 - k₂'.val, by omega⟩
            let row := (packIdx k₁ k₂).val; let col := (packIdx j₁ j₂).val
            have hrow : row < g * ℓ := (packIdx k₁ k₂).isLt
            have hcol : col < g * ℓ := (packIdx j₁ j₂).isLt
            let u := row * (g * ℓ) + col
            have hu : u < (g * ℓ) * (g * ℓ) := by dsimp only [u]; nlinarith
            let idx : Fin (leeBinRuleSlots m) := ⟨b4 + u, by
              unfold leeBinRuleSlots; dsimp only [b4, b3, b2, b1, b0, g, ℓ] at hu ⊢; omega⟩
            have hsub : idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                leeG m * leeG m * leeG m + (leeG m * leeEll m) * (leeG m * leeEll m)) = u := by
              dsimp only [idx, b4, b3, b2, b1, b0, g, ℓ]; omega
            have ⟨hrow_eq, hcol_eq⟩ := div_mod_add_right (q := row) hcol
            have ⟨hrow_div, hrow_mod⟩ := div_mod_add_right (q := k₁.val) k₂.isLt
            have ⟨hcol_div, hcol_mod⟩ := div_mod_add_right (q := j₁.val) j₂.isLt
            obtain ⟨hm_rc, hB_eq⟩ := (padBoolMat_eq_true_iff (le_leeG_mul_leeEll hm) B hrow hcol).mp hbin
            have hmu : u / (g * ℓ) < m ∧ u % (g * ℓ) < m := by rw [hrow_eq, hcol_eq]; exact hm_rc
            refine ⟨idx, ?_, ?_⟩ <;> rw [leeBinRules_Y hm A B idx
              (by dsimp only [idx, b4, b3, b2, b1, b0]; omega)
              (by dsimp only [idx, b4, b3, b2, b1, b0]; omega)
              (by dsimp only [idx, b4, b3, b2, b1, b0]; omega)
              (by dsimp only [idx, b4, b3, b2, b1, b0, g, ℓ]; omega)
              (by dsimp only [idx, b4, b3, b2, b1, b0, g, ℓ]; omega)]
            · dsimp only; rw [hsub, dite_eq_left_of_eq_true (eq_true hmu)]
              exact Eq.trans (congrArg₂ B (Fin.ext hrow_eq) (Fin.ext hcol_eq)) hB_eq
            · dsimp only
              have hk1_n : ((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m + (g * ℓ) * (g * ℓ))) / (g * ℓ)) / ℓ = k₁.val := by
                rw [hsub, hrow_eq]; dsimp only [row, packIdx]; rw [hrow_div]
              have hk2_n : ℓ - 1 - ((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m + (g * ℓ) * (g * ℓ))) / (g * ℓ)) % ℓ = k₂'.val := by
                rw [hsub, hrow_eq]; dsimp only [row, packIdx]; rw [hrow_mod]; dsimp only [k₂]; omega
              have hj1_n : ((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m + (g * ℓ) * (g * ℓ))) % (g * ℓ)) / ℓ = j₁.val := by
                rw [hsub, hcol_eq]; dsimp only [col, packIdx]; rw [hcol_div]
              have hj2_n : ((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m + (g * ℓ) * (g * ℓ))) % (g * ℓ)) % ℓ = j₂.val := by
                rw [hsub, hcol_eq]; dsimp only [col, packIdx]; rw [hcol_mod]
              have hk1 : ∀ hp, (⟨((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m + (g * ℓ) * (g * ℓ))) / (g * ℓ)) / ℓ, hp⟩ :
                  Fin g) = k₁ := fun _ => Fin.ext hk1_n
              have hk2f : ∀ hp, (⟨ℓ - 1 - (⟨((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m + (g * ℓ) * (g * ℓ))) / (g * ℓ)) % ℓ,
                  Nat.mod_lt _ hℓ⟩ : Fin ℓ).val, hp⟩ : Fin (ℓ + 1)) = k₂' :=
                fun _ => Fin.ext hk2_n
              have hj1 : ∀ hp, (⟨((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m + (g * ℓ) * (g * ℓ))) % (g * ℓ)) / ℓ, hp⟩ :
                  Fin g) = j₁ := fun _ => Fin.ext hj1_n
              have hj2 : ∀ hp, (⟨((idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                  leeG m * leeG m * leeG m + (g * ℓ) * (g * ℓ))) % (g * ℓ)) % ℓ, hp⟩ :
                  Fin ℓ) = j₂ := fun _ => Fin.ext hj2_n
              dsimp only [e, g, ℓ] at heX heY heZ ⊢
              rw [heX, heY, heZ, hX', hY', hZ', hk1, hk2f, hj1, hj2]
          · rw [dite_eq_right_of_eq_false (eq_false hk₂')] at hbin
            exact absurd hbin Bool.false_ne_true
        | _ => rw [hY', hZ'] at hbin; exact absurd hbin Bool.false_ne_true
      | _ => rw [hY'] at hbin; exact absurd hbin Bool.false_ne_true
  · rintro ⟨idx, hact, htr⟩
    have hX_eq : X' = e.symm (leeBinRules hm A B idx).2.1 := by rw [congrArg Prod.fst htr]
    have hY_eq : Y' = e.symm (leeBinRules hm A B idx).2.2.1 := by rw [congrArg (fun p => p.2.1) htr]
    have hZ_eq : Z' = e.symm (leeBinRules hm A B idx).2.2.2 := by rw [congrArg (fun p => p.2.2) htr]
    change (leeGrammar hg hℓ A' B').binary X' Y' Z' = true
    rw [hX_eq, hY_eq, hZ_eq]
    by_cases h0 : idx.val < leeEll m
    · by_cases hp : idx.val = 0
      · exact absurd (leeBinRules_Z0 hm A B idx hp ▸ hact) Bool.false_ne_true
      · rw [leeBinRules_Z hm A B idx h0 hp]
        dsimp only [e, g, ℓ]; simp only [Equiv.symm_apply_apply, leeGrammar, decide_eq_true_eq]
        exact ⟨trivial, by omega⟩
    · by_cases h1 : idx.val < leeEll m + (leeEll m + 1)
      · by_cases hq : idx.val - leeEll m = 0
        · exact absurd (leeBinRules_O0 hm A B idx h0 h1 hq ▸ hact) Bool.false_ne_true
        · rw [leeBinRules_O hm A B idx h0 h1 hq]
          dsimp only [e, g, ℓ]; simp only [Equiv.symm_apply_apply, leeGrammar, decide_eq_true_eq]
          exact ⟨trivial, by omega⟩
      · by_cases h2 : idx.val < leeEll m + (leeEll m + 1) + leeEll m
        · by_cases hr : idx.val - (leeEll m + (leeEll m + 1)) = 0
          · exact absurd (leeBinRules_T0 hm A B idx h0 h1 h2 hr ▸ hact) Bool.false_ne_true
          · rw [leeBinRules_T hm A B idx h0 h1 h2 hr]
            dsimp only [e, g, ℓ]; simp only [Equiv.symm_apply_apply, leeGrammar, decide_eq_true_eq]
            exact ⟨trivial, by omega⟩
        · by_cases h3 : idx.val < leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m
          · rw [leeBinRules_S hm A B idx h0 h1 h2 h3]
            dsimp only [e, g, ℓ]; simp [leeGrammar]
          · by_cases h4 : idx.val < leeEll m + (leeEll m + 1) + leeEll m +
                leeG m * leeG m * leeG m + (leeG m * leeEll m) * (leeG m * leeEll m)
            · rw [leeBinRules_X hm A B idx h0 h1 h2 h3 h4] at hact ⊢
              dsimp only [e, g, ℓ] at hact ⊢; simp only [Equiv.symm_apply_apply, leeGrammar]
              set u := idx.val - (leeEll m + (leeEll m + 1) + leeEll m + leeG m * leeG m * leeG m)
              have hu : u < (leeG m * leeEll m) * (leeG m * leeEll m) := by dsimp only [u]; omega
              have hdiv_lt : u / (leeG m * leeEll m) < leeG m * leeEll m := Nat.div_lt_of_lt_mul hu
              have hmod_lt' : u % (leeG m * leeEll m) < leeG m * leeEll m :=
                Nat.mod_lt _ (Nat.mul_pos hg hℓ)
              have hmod_lt : (u % (leeG m * leeEll m)) % leeEll m < leeEll m := Nat.mod_lt _ hℓ
              rw [dite_eq_left_of_eq_true (eq_true hmod_lt)]
              let r₁ : Fin (leeG m) := ⟨(u / (leeG m * leeEll m)) / leeEll m,
                Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hdiv_lt (Nat.mul_comm _ _))⟩
              let r₂ : Fin (leeEll m) := ⟨(u / (leeG m * leeEll m)) % leeEll m, Nat.mod_lt _ hℓ⟩
              let c₁ : Fin (leeG m) := ⟨(u % (leeG m * leeEll m)) / leeEll m,
                Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hmod_lt' (Nat.mul_comm _ _))⟩
              let c₂ : Fin (leeEll m) := ⟨(u % (leeG m * leeEll m)) % leeEll m, hmod_lt⟩
              have hp1 : (packIdx r₁ r₂).val = u / (leeG m * leeEll m) := by
                simp only [packIdx, r₁, r₂]; rw [Nat.mul_comm _ (leeEll m), Nat.div_add_mod]
              have hp2 : (packIdx c₁ c₂).val = u % (leeG m * leeEll m) := by
                simp only [packIdx, c₁, c₂]; rw [Nat.mul_comm _ (leeEll m), Nat.div_add_mod]
              dsimp only [A', padBoolMat]
              by_cases hm_rc : u / (leeG m * leeEll m) < m ∧ u % (leeG m * leeEll m) < m
              · rw [dite_eq_left_of_eq_true (eq_true hm_rc)] at hact
                have hmp1 : (packIdx r₁ r₂).val < m := by rw [hp1]; exact hm_rc.1
                have hmp2 : (packIdx c₁ c₂).val < m := by rw [hp2]; exact hm_rc.2
                rw [dite_eq_left_of_eq_true (eq_true hmp1), dite_eq_left_of_eq_true (eq_true hmp2)]
                exact Eq.trans (congrArg₂ A (Fin.ext hp1) (Fin.ext hp2)) hact
              · rw [dite_eq_right_of_eq_false (eq_false hm_rc)] at hact
                exact absurd hact Bool.false_ne_true
            · rw [leeBinRules_Y hm A B idx h0 h1 h2 h3 h4] at hact ⊢
              dsimp only [e, g, ℓ] at hact ⊢; simp only [Equiv.symm_apply_apply, leeGrammar]
              set u := idx.val - (leeEll m + (leeEll m + 1) + leeEll m +
                leeG m * leeG m * leeG m + (leeG m * leeEll m) * (leeG m * leeEll m))
              have hu : u < (leeG m * leeEll m) * (leeG m * leeEll m) := by
                have := idx.isLt; unfold leeBinRuleSlots at this; dsimp only [u]; omega
              have hdiv_lt : u / (leeG m * leeEll m) < leeG m * leeEll m := Nat.div_lt_of_lt_mul hu
              have hmod_lt' : u % (leeG m * leeEll m) < leeG m * leeEll m :=
                Nat.mod_lt _ (Nat.mul_pos hg hℓ)
              have hk2_lt : leeEll m - 1 - (u / (leeG m * leeEll m)) % leeEll m < leeEll m := by
                have := Nat.mod_lt (u / (leeG m * leeEll m)) hℓ; omega
              rw [dite_eq_left_of_eq_true (eq_true hk2_lt)]
              have hinv : leeEll m - 1 - (leeEll m - 1 - (u / (leeG m * leeEll m)) % leeEll m) =
                  (u / (leeG m * leeEll m)) % leeEll m := by
                have := Nat.mod_lt (u / (leeG m * leeEll m)) hℓ; omega
              have hk2'_lt : leeEll m - 1 -
                  (leeEll m - 1 - (u / (leeG m * leeEll m)) % leeEll m) < leeEll m := by
                rw [hinv]; exact Nat.mod_lt _ hℓ
              let r₁ : Fin (leeG m) := ⟨(u / (leeG m * leeEll m)) / leeEll m,
                Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hdiv_lt (Nat.mul_comm _ _))⟩
              let r₂ : Fin (leeEll m) :=
                ⟨leeEll m - 1 - (leeEll m - 1 - (u / (leeG m * leeEll m)) % leeEll m), hk2'_lt⟩
              let c₁ : Fin (leeG m) := ⟨(u % (leeG m * leeEll m)) / leeEll m,
                Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hmod_lt' (Nat.mul_comm _ _))⟩
              let c₂ : Fin (leeEll m) := ⟨(u % (leeG m * leeEll m)) % leeEll m, Nat.mod_lt _ hℓ⟩
              have hp1 : (packIdx r₁ r₂).val = u / (leeG m * leeEll m) := by
                simp only [packIdx, r₁, r₂, hinv]; rw [Nat.mul_comm _ (leeEll m), Nat.div_add_mod]
              have hp2 : (packIdx c₁ c₂).val = u % (leeG m * leeEll m) := by
                simp only [packIdx, c₁, c₂]; rw [Nat.mul_comm _ (leeEll m), Nat.div_add_mod]
              dsimp only [B', padBoolMat]
              by_cases hm_rc : u / (leeG m * leeEll m) < m ∧ u % (leeG m * leeEll m) < m
              · rw [dite_eq_left_of_eq_true (eq_true hm_rc)] at hact
                have hmp1 : (packIdx r₁ r₂).val < m := by rw [hp1]; exact hm_rc.1
                have hmp2 : (packIdx c₁ c₂).val < m := by rw [hp2]; exact hm_rc.2
                rw [dite_eq_left_of_eq_true (eq_true hmp1), dite_eq_left_of_eq_true (eq_true hmp2)]
                exact Eq.trans (congrArg₂ B (Fin.ext hp1) (Fin.ext hp2)) hact
              · rw [dite_eq_right_of_eq_false (eq_false hm_rc)] at hact; exact absurd hact Bool.false_ne_true

private theorem leeTermRules_spec {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m) :
    let g := leeG m
    let ℓ := leeEll m
    let e := leeNTEquivFin g ℓ
    let A' := padBoolMat (le_leeG_mul_leeEll hm) A
    let B' := padBoolMat (le_leeG_mul_leeEll hm) B
    let G := transportGrammar (leeGrammar (leeG_pos hm) (leeEll_pos m) A' B') e
    ∀ X a, G.terminal X a = true ↔
      ∃ idx, (leeTermRules m idx).1 = true ∧ (leeTermRules m idx).2 = (X, a) := by
  intro g ℓ e A' B' G X a
  have hg := leeG_pos hm
  have hℓ := leeEll_pos m
  let X' := e.symm X
  have heX : X = e X' := (e.apply_symm_apply X).symm
  constructor
  · intro ht
    change (leeGrammar hg hℓ A' B').terminal X' a = true at ht
    cases hX' : X' with
    | Z p =>
      rw [hX'] at ht; simp only [leeGrammar, decide_eq_true_eq] at ht
      rcases ht with ⟨hp, rfl⟩
      have hp_eq : p = ⟨0, hℓ⟩ := Fin.ext hp
      refine ⟨0, rfl, ?_⟩
      dsimp only [e, g, ℓ] at heX ⊢
      unfold leeTermRules
      simp [heX, hX', hp_eq]
    | O q =>
      rw [hX'] at ht; simp only [leeGrammar, decide_eq_true_eq] at ht
      rcases ht with ⟨hq, rfl⟩
      have hq_eq : q = ⟨0, Nat.zero_lt_succ ℓ⟩ := Fin.ext hq
      refine ⟨1, rfl, ?_⟩
      dsimp only [e, g, ℓ] at heX ⊢
      unfold leeTermRules
      simp [heX, hX', hq_eq]
    | T r =>
      rw [hX'] at ht; simp only [leeGrammar, decide_eq_true_eq] at ht
      rcases ht with ⟨hr, rfl⟩
      have hr_eq : r = ⟨0, hℓ⟩ := Fin.ext hr
      refine ⟨2, rfl, ?_⟩
      dsimp only [e, g, ℓ] at heX ⊢
      unfold leeTermRules
      simp [heX, hX', hr_eq]
    | S _ _ => rw [hX'] at ht; exact absurd ht Bool.false_ne_true
    | X _ _ => rw [hX'] at ht; exact absurd ht Bool.false_ne_true
    | Y _ _ => rw [hX'] at ht; exact absurd ht Bool.false_ne_true
  · rintro ⟨idx, _, htr⟩
    have hX_eq : X' = e.symm (leeTermRules m idx).2.1 := by rw [congrArg Prod.fst htr]
    have ha_eq : a = (leeTermRules m idx).2.2 := by rw [congrArg Prod.snd htr]
    change (leeGrammar hg hℓ A' B').terminal X' a = true
    rw [hX_eq, ha_eq]
    dsimp only [e, g, ℓ]
    rcases idx with ⟨iv, hiv⟩
    rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl <;>
      dsimp only [leeTermRules] <;> simp [leeGrammar]

/-- Rewiring map from the `ClockedCFGCParser` input wires for `leeGrammar` onto `BoolGate (2 * m²)`.
All constant rules, rule endpoints, and `leeString (leeEll m)` word bits become `.const` gates,
while only `A_{row, col}` and `B_{row, col}` active flags become `.input (leftMatIdx ...)` and
`.input (rightMatIdx ...)`. -/
def leeCFGWireMap {m : Nat} (hm : 1 ≤ m) :
    Fin (cfgInputWidth 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 (3 * leeEll m + 1)) →
      BoolGate (2 * (m * m)) :=
  fun wire =>
    let g := leeG m
    let ℓ := leeEll m
    let vCard := leeVCard g ℓ
    let vW := bitWidth vCard
    let s := 1 + 3 * vW
    let binBlock := leeBinRuleSlots m * s
    let b0 := ℓ
    let b1 := b0 + (ℓ + 1)
    let b2 := b1 + ℓ
    let b3 := b2 + g * g * g
    let b4 := b3 + (g * ℓ) * (g * ℓ)
    let constWire := encodeCFGInput 3 vCard (leeBinRuleSlots m) 3 (3 * ℓ + 1)
      (leeBinRules hm (fun _ _ => false) (fun _ _ => false)) (leeTermRules m) (leeWordFn m) wire
    if _h1 : wire.val < binBlock then
      let idx := wire.val / s
      let off := wire.val % s
      if off = 0 then
        if _hx : b3 ≤ idx ∧ idx < b4 then
          let u := idx - b3
          let row := u / (g * ℓ)
          let col := u % (g * ℓ)
          if hm_rc : row < m ∧ col < m then
            .input (leftMatIdx ⟨row, hm_rc.1⟩ ⟨col, hm_rc.2⟩)
          else .const false
        else if _hy : b4 ≤ idx then
          let u := idx - b4
          let row := u / (g * ℓ)
          let col := u % (g * ℓ)
          if hm_rc : row < m ∧ col < m then
            .input (rightMatIdx ⟨row, hm_rc.1⟩ ⟨col, hm_rc.2⟩)
          else .const false
        else .const constWire
      else .const constWire
    else .const constWire

private theorem leeCFGWireMap_spec {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m) :
    let g := leeG m
    let ℓ := leeEll m
    let vCard := leeVCard g ℓ
    let x := encodePairMat A B
    let y := encodeCFGInput 3 vCard (leeBinRuleSlots m) 3 (3 * ℓ + 1)
      (leeBinRules hm A B) (leeTermRules m) (leeWordFn m)
    ∀ wire,
      (∃ j, leeCFGWireMap hm wire = .input j ∧ x j = y wire) ∨
      (∃ b, leeCFGWireMap hm wire = .const b ∧ b = y wire) := by
  intro g ℓ vCard x y wire
  let vW := bitWidth vCard
  let s := 1 + 3 * vW
  let binBlock := leeBinRuleSlots m * s
  let b0 := ℓ
  let b1 := b0 + (ℓ + 1)
  let b2 := b1 + ℓ
  let b3 := b2 + g * g * g
  let b4 := b3 + (g * ℓ) * (g * ℓ)
  have hs0 : 0 < s := by omega
  unfold leeCFGWireMap; dsimp only
  by_cases h1 : wire.val < binBlock
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    have hwire_bin : wire.val < s * leeBinRuleSlots m := by
      dsimp only [binBlock] at h1; rw [Nat.mul_comm s]; exact h1
    by_cases hoff : wire.val % s = 0
    · dsimp only [s, vW, vCard, g, ℓ] at hoff; simp only [hoff, ↓reduceIte]
      have hidx_lt : wire.val / s < leeBinRuleSlots m := Nat.div_lt_of_lt_mul hwire_bin
      let idx : Fin (leeBinRuleSlots m) := ⟨wire.val / s, hidx_lt⟩
      have hwire_eq : wire = ⟨binSlotBase 3 vCard idx.val, by
          dsimp only [binSlotBase, idx]
          have hlo : (wire.val / s) * s ≤ wire.val := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
          exact lt_of_le_of_lt hlo wire.isLt⟩ := by
        apply Fin.ext; dsimp only [binSlotBase, idx]
        have hdm : (wire.val / s) * s + wire.val % s = wire.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod wire.val s
        dsimp only [s, vW, vCard, g, ℓ] at hdm ⊢; omega
      have hy_eq : y wire = (leeBinRules hm A B idx).1 := by
        dsimp only [y]
        rw [hwire_eq, encodeCFGInput_bin_active 3 vCard (leeBinRuleSlots m) 3 (3 * ℓ + 1)
          (leeBinRules hm A B) (leeTermRules m) (leeWordFn m) idx]
      by_cases h_x : b3 ≤ wire.val / s ∧ wire.val / s < b4
      · rw [dite_eq_left_of_eq_true (eq_true h_x)]
        have hX := leeBinRules_X hm A B idx (by dsimp only [idx, b3, b2, b1, b0] at h_x ⊢; omega)
          (by dsimp only [idx, b3, b2, b1, b0] at h_x ⊢; omega)
          (by dsimp only [idx, b3, b2, b1, b0] at h_x ⊢; omega)
          (by dsimp only [idx, b3, b2, b1, b0, g, ℓ] at h_x ⊢; omega) h_x.2
        by_cases hm_rc : ((wire.val / s - b3) / (g * ℓ)) < m ∧
            ((wire.val / s - b3) % (g * ℓ)) < m
        · rw [dite_eq_left_of_eq_true (eq_true hm_rc)]
          left; refine ⟨leftMatIdx ⟨_, hm_rc.1⟩ ⟨_, hm_rc.2⟩, rfl, ?_⟩
          dsimp only [x]; rw [encodePairMat_left, hy_eq, hX]; dsimp only [idx, b3, b2, b1, b0, g, ℓ]
          rw [dite_eq_left_of_eq_true (eq_true hm_rc)]
        · rw [dite_eq_right_of_eq_false (eq_false hm_rc)]
          right; refine ⟨false, rfl, ?_⟩
          rw [hy_eq, hX]; dsimp only [idx, b3, b2, b1, b0, g, ℓ]
          rw [dite_eq_right_of_eq_false (eq_false hm_rc)]
      · rw [dite_eq_right_of_eq_false (eq_false h_x)]
        by_cases h_y : b4 ≤ wire.val / s
        · rw [dite_eq_left_of_eq_true (eq_true h_y)]
          have hY := leeBinRules_Y hm A B idx (by dsimp only [idx, b4, b3, b2, b1, b0] at h_y ⊢; omega)
            (by dsimp only [idx, b4, b3, b2, b1, b0] at h_y ⊢; omega)
            (by dsimp only [idx, b4, b3, b2, b1, b0] at h_y ⊢; omega)
            (by dsimp only [idx, b4, b3, b2, b1, b0, g, ℓ] at h_y ⊢; omega)
            (by dsimp only [idx, b4, b3, b2, b1, b0, g, ℓ] at h_y ⊢; omega)
          by_cases hm_rc : ((wire.val / s - b4) / (g * ℓ)) < m ∧
              ((wire.val / s - b4) % (g * ℓ)) < m
          · rw [dite_eq_left_of_eq_true (eq_true hm_rc)]
            left; refine ⟨rightMatIdx ⟨_, hm_rc.1⟩ ⟨_, hm_rc.2⟩, rfl, ?_⟩
            dsimp only [x]; rw [encodePairMat_right, hy_eq, hY]
            dsimp only [idx, b4, b3, b2, b1, b0, g, ℓ]
            rw [dite_eq_left_of_eq_true (eq_true hm_rc)]
          · rw [dite_eq_right_of_eq_false (eq_false hm_rc)]
            right; refine ⟨false, rfl, ?_⟩
            rw [hy_eq, hY]; dsimp only [idx, b4, b3, b2, b1, b0, g, ℓ]
            rw [dite_eq_right_of_eq_false (eq_false hm_rc)]
        · rw [dite_eq_right_of_eq_false (eq_false h_y)]
          right; refine ⟨_, rfl, ?_⟩
          have hconst : encodeCFGInput 3 vCard (leeBinRuleSlots m) 3 (3 * ℓ + 1)
              (leeBinRules hm (fun _ _ => false) (fun _ _ => false)) (leeTermRules m)
              (leeWordFn m) wire = (leeBinRules hm (fun _ _ => false) (fun _ _ => false) idx).1 := by
            rw [hwire_eq, encodeCFGInput_bin_active]
          rw [hy_eq, hconst]
          exact congrArg Prod.fst (leeBinRules_indep_lt hm _ _ A B idx (by
            dsimp only [idx, b4, b3, b2, b1, b0, g, ℓ] at h_x h_y ⊢; omega))
    · dsimp only [s, vW, vCard, g, ℓ] at hoff; simp only [hoff, ↓reduceIte]
      right; refine ⟨_, rfl, ?_⟩; dsimp only [y, vCard]
      rw [encodeCFGInput_bin_branch _ _ _ _ _ _ _ _ _ h1,
        encodeCFGInput_bin_branch _ _ _ _ _ _ _ _ _ h1]
      dsimp only [g, ℓ] at hoff ⊢; simp only [hoff, ↓reduceIte]
      have hsnd := leeBinRules_snd_indep hm (fun _ _ => false) (fun _ _ => false) A B
        ⟨wire.val / s, Nat.div_lt_of_lt_mul hwire_bin⟩
      rw [congrArg Prod.fst hsnd, congrArg (fun p => p.2.1) hsnd,
        congrArg (fun p => p.2.2) hsnd]
  · rw [dite_eq_right_of_eq_false (eq_false h1)]
    right; refine ⟨_, rfl, ?_⟩
    dsimp only [y, vCard]
    by_cases h2 : wire.val < binBlock + 3 * (1 + bitWidth vCard + bitWidth 3)
    · rw [encodeCFGInput_term_branch _ _ _ _ _ _ _ _ _ h1 h2,
        encodeCFGInput_term_branch _ _ _ _ _ _ _ _ _ h1 h2]
    · rw [encodeCFGInput_word_branch _ _ _ _ _ _ _ _ _ h1 h2,
        encodeCFGInput_word_branch _ _ _ _ _ _ _ _ _ h1 h2]

/-- Constructive Lee (`2002`) circuit extraction: compiles a `ClockedCFGCParser` into a
`BmmCirc m` via `rewireBoolGates` with **zero additional gates**. -/
def clockedLeeExtractBmmCirc (P : ClockedCFGCParser) (m : Nat) : BmmCirc m :=
  if hm : 1 ≤ m then
    let g := leeG m; let ℓ := leeEll m; let vCard := leeVCard g ℓ
    let rBin := leeBinRuleSlots m; let n := 3 * ℓ + 1; let e := leeNTEquivFin g ℓ
    let baseCirc := P.circ 3 vCard rBin 3 n
    { gates := rewireBoolGates baseCirc (leeCFGWireMap hm)
      out := fun i j =>
        let i₁ : Fin g := ⟨i.val / ℓ, Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm))⟩
        let i₂ : Fin ℓ := ⟨i.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
        let j₁ : Fin g := ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm]; exact lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm))⟩
        let j₂ : Fin ℓ := ⟨j.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
        P.out 3 vCard rBin 3 n ⟨ℓ - 1 - i₂.val, by have := i₂.isLt; omega⟩
          ⟨2 * ℓ + 2 + j₂.val, by have := j₂.isLt; omega⟩ (e (.S i₁ j₁))
      out_lt := fun i j => by
        simp only [rewireBoolGates, List.length_map]; exact P.out_lt _ _ _ _ _ _ _ _ }
  else naiveSchoolbookBmmCirc m

/-- Zero-gate overhead of `clockedLeeExtractBmmCirc`: its gate count equals `P.gateCount` on
`leeGrammar` parameters for every `1 ≤ m`. -/
theorem clockedLeeExtractBmmCirc_size (P : ClockedCFGCParser) {m : Nat} (hm : 1 ≤ m) :
    (clockedLeeExtractBmmCirc P m).gates.length =
      P.gateCount 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 (3 * leeEll m + 1) := by
  simp [clockedLeeExtractBmmCirc, hm, rewireBoolGates, ClockedCFGCParser.gateCount]

/-- Exact correctness of `clockedLeeExtractBmmCirc`: computes `bmmMul A B` for all `A, B`. -/
theorem clockedLeeExtractBmmCirc_computes (P : ClockedCFGCParser) (m : Nat) :
    (clockedLeeExtractBmmCirc P m).Computes := by
  intro A B i j
  by_cases hm : 1 ≤ m
  · simp only [clockedLeeExtractBmmCirc, hm, ↓reduceDIte]
    set g := leeG m; set ℓ := leeEll m; set vCard := leeVCard g ℓ
    set rBin := leeBinRuleSlots m; set n := 3 * ℓ + 1; set e := leeNTEquivFin g ℓ
    rw [evalBoolGate_rewire _ (leeCFGWireMap hm) (encodePairMat A B)
      (encodeCFGInput 3 vCard rBin 3 n (leeBinRules hm A B) (leeTermRules m) (leeWordFn m))
      (leeCFGWireMap_spec hm A B)]
    let A' := padBoolMat (le_leeG_mul_leeEll hm) A; let B' := padBoolMat (le_leeG_mul_leeEll hm) B
    let G := transportGrammar (leeGrammar (leeG_pos hm) (leeEll_pos m) A' B') e
    have hcorr := P.correct 3 vCard rBin 3 n (by decide) (leeVCard_pos g ℓ)
      (leeBinRules hm A B) (leeTermRules m) G
      (leeBinRules_spec hm A B) (leeTermRules_spec hm A B) (leeWordFn m)
    let i₁ : Fin g := ⟨i.val / ℓ, Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm))⟩
    let i₂ : Fin ℓ := ⟨i.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
    let j₁ : Fin g := ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm))⟩
    let j₂ : Fin ℓ := ⟨j.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
    let L : Fin (n + 1) := ⟨ℓ - 1 - i₂.val, by have := i₂.isLt; omega⟩
    let R : Fin (n + 1) := ⟨2 * ℓ + 2 + j₂.val, by have := j₂.isLt; omega⟩
    rw [hcorr L R (e (.S i₁ j₁))]
    have hword : List.ofFn (leeWordFn m) = leeString ℓ := list_ofFn_leeWordFn m
    have hL_lt_R : L.val < R.val := by dsimp only [L, R]; have := leeEll_pos m; omega
    have hi_pack : packIdx i₁ i₂ = ⟨i.val, lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm)⟩ := by
      apply Fin.ext; simp only [packIdx, i₁, i₂]; rw [Nat.mul_comm (i.val / ℓ) ℓ, Nat.div_add_mod]
    have hj_pack : packIdx j₁ j₂ = ⟨j.val, lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm)⟩ := by
      apply Fin.ext; simp only [packIdx, j₁, j₂]; rw [Nat.mul_comm (j.val / ℓ) ℓ, Nat.div_add_mod]
    have hiff := lee02_derives_iff_bmmMul (leeG_pos hm) (leeEll_pos m) A' B' i₁ j₁ i₂ j₂
    rw [hi_pack, hj_pack, bmmMul_padBoolMat] at hiff
    rw [fm71_bmmMul_eq]; apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, mem_nonAssocClosure_initWordMat_iff]
    change (_ ∧ Derives G (e (.S i₁ j₁)) _) ↔ _
    rw [derives_transportGrammar]; simp only [hword]
    constructor
    · rintro ⟨_, hder⟩; exact hiff.mpr hder
    · intro hbmm; exact ⟨hL_lt_R, hiff.mp hbmm⟩
  · simp only [clockedLeeExtractBmmCirc, hm, ↓reduceDIte]; exact naiveSchoolbookBmmCirc_computes m A B i j

/-- `ClockedBMMSolver` compiled directly from a `ClockedCFGCParser` via Lee (`2002`). -/
def clockedLeeExtractBMMSolver (P : ClockedCFGCParser) : ClockedBMMSolver where
  circ := clockedLeeExtractBmmCirc P
  computes := clockedLeeExtractBmmCirc_computes P

private theorem leeEll_cube_le_eight_mul {m : Nat} (hm : 1 ≤ m) : (leeEll m) ^ 3 ≤ 8 * m := by
  have hr := leeEll_cast_le_rpow hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hx0 : (0 : ℝ) ≤ (leeEll m : ℝ) := Nat.cast_nonneg _
  have hsq : (leeEll m : ℝ) * (leeEll m : ℝ) ≤
      (2 * (m : ℝ) ^ ((1 : ℝ) / 3)) * (2 * (m : ℝ) ^ ((1 : ℝ) / 3)) := by nlinarith
  have hcb : ((leeEll m : ℝ) ^ 3) ≤ (2 * (m : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    have hp1 : (leeEll m : ℝ) ^ 3 = (leeEll m : ℝ) * (leeEll m : ℝ) * (leeEll m : ℝ) := by ring
    have hp2 : (2 * (m : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 =
        (2 * (m : ℝ) ^ ((1 : ℝ) / 3)) * (2 * (m : ℝ) ^ ((1 : ℝ) / 3)) *
          (2 * (m : ℝ) ^ ((1 : ℝ) / 3)) := by ring
    nlinarith [mul_nonneg hx0 hx0]
  have hrhs : (2 * (m : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 8 * (m : ℝ) := by
    rw [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, ← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul hm0, show ((1 : ℝ) / 3) * ((3 : Nat) : ℝ) = 1 by norm_num, Real.rpow_one]
  exact_mod_cast le_trans hcb (le_of_eq hrhs)

private theorem leeString_len_succ_cube_le {m : Nat} (hm : 1 ≤ m) :
    (3 * leeEll m + 1 + 1) ^ 3 ≤ 1000 * m := by
  have h1 : 1 ≤ leeEll m := leeEll_pos m
  have hle : 3 * leeEll m + 1 + 1 ≤ 5 * leeEll m := by omega
  calc (3 * leeEll m + 1 + 1) ^ 3
      ≤ (5 * leeEll m) ^ 3 := Nat.pow_le_pow_left hle 3
    _ = 125 * (leeEll m) ^ 3 := by ring
    _ ≤ 125 * (8 * m) := Nat.mul_le_mul_left 125 (leeEll_cube_le_eight_mul hm)
    _ = 1000 * m := by ring

private theorem succ_le_two_pow_nat : ∀ r : Nat, r + 1 ≤ 2 ^ r
  | 0 => by decide
  | r + 1 => by
    have ih := succ_le_two_pow_nat r
    rw [pow_succ']
    omega

private theorem poly_le_const_mul_two_pow (E : Nat) :
    ∃ K : Nat, 1 ≤ K ∧ ∀ k : Nat, (k + 2) ^ E ≤ K * 2 ^ k := by
  cases E with
  | zero => exact ⟨1, le_rfl, fun _ => by simpa using Nat.one_le_two_pow⟩
  | succ E' =>
    let E := E' + 1
    refine ⟨(E + 1) ^ E, Nat.pow_pos (Nat.succ_pos _), fun k => ?_⟩
    let r := k / E
    have hlt_mul : k < E * (r + 1) := by
      have hdm := (Nat.div_add_mod k E).symm
      have hEpos : 0 < E := by dsimp only [E]; omega
      have hrm := Nat.mod_lt k hEpos
      dsimp only [E, r] at hdm hrm ⊢
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hk2 : k + 2 ≤ (E + 1) * (r + 1) := by
      have h1r : 1 ≤ r + 1 := Nat.succ_pos r
      have hk1 : k + 1 ≤ E * (r + 1) := by omega
      have hexp : E * (r + 1) + (r + 1) = (E + 1) * (r + 1) := by ring
      omega
    have hr2 : r + 1 ≤ 2 ^ r := succ_le_two_pow_nat r
    have hmul_le : E * r ≤ k := Nat.mul_div_le k E
    calc (k + 2) ^ E
        ≤ ((E + 1) * (r + 1)) ^ E := Nat.pow_le_pow_left hk2 E
      _ = (E + 1) ^ E * (r + 1) ^ E := mul_pow _ _ _
      _ ≤ (E + 1) ^ E * (2 ^ r) ^ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2 E)
      _ = (E + 1) ^ E * 2 ^ (E * r) := by rw [← pow_mul, Nat.mul_comm r E]
      _ ≤ (E + 1) ^ E * 2 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hmul_le)

private theorem poly_log_le_const_mul (E : Nat) :
    ∃ K : Nat, 1 ≤ K ∧ ∀ m : Nat, 1 ≤ m → (Nat.log2 m + 2) ^ E ≤ K * m := by
  obtain ⟨K, hK, hpow⟩ := poly_le_const_mul_two_pow E
  refine ⟨K, hK, fun m hm => ?_⟩
  have hlog : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le (by omega)
  exact le_trans (hpow (Nat.log2 m)) (Nat.mul_le_mul_left K hlog)

private theorem bitWidth_leeVCard_le {m : Nat} (hm : 1 ≤ m) :
    bitWidth (leeVCard (leeG m) (leeEll m)) ≤ 2 * (Nat.log2 m + 2) + 3 := by
  have h1m2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
  have hg2 : (leeG m) * (leeG m) ≤ 8 * m ^ 2 := by
    by_cases hg1 : leeG m ≤ 1
    · have : leeG m * leeG m ≤ 1 := by nlinarith
      omega
    · have hg2' : 2 ≤ leeG m := by omega
      have hcube : (leeG m) ^ 3 ≤ 8 * m ^ 2 := leeG_cube_le hm
      have : leeG m * leeG m ≤ (leeG m) ^ 3 := by nlinarith
      omega
  have hℓ : leeEll m ≤ m := leeEll_le_self hm
  have hm2 : m ≤ m ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) m
  have hv : leeVCard (leeG m) (leeEll m) ≤ 30 * m ^ 2 := by
    unfold leeVCard
    omega
  have hlog : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
  have hpow : max 2 (leeVCard (leeG m) (leeEll m)) ≤ 2 ^ (2 * (Nat.log2 m + 2) + 3) := by
    have hm_le : m ^ 2 ≤ (2 ^ (Nat.log2 m + 1)) ^ 2 := Nat.pow_le_pow_left (le_of_lt hlog) 2
    have h32 : 32 * (2 ^ (Nat.log2 m + 1)) ^ 2 = 2 ^ (2 * (Nat.log2 m + 2) + 3) := by
      rw [← pow_mul, show (Nat.log2 m + 1) * 2 = 2 * Nat.log2 m + 2 by ring,
        show (32 : Nat) = 2 ^ 5 by decide, ← pow_add]
      congr 1; omega
    have h2pow : 2 ≤ 2 ^ (2 * (Nat.log2 m + 2) + 3) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    exact max_le h2pow (le_trans hv (le_trans (by omega : 30 * m ^ 2 ≤ 32 * m ^ 2)
      (le_trans (Nat.mul_le_mul_left 32 hm_le) (le_of_eq h32))))
  unfold bitWidth
  have hclog : Nat.clog 2 (max 2 (leeVCard (leeG m) (leeEll m))) ≤ 2 * (Nat.log2 m + 2) + 3 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpow
  omega

/-- **Constructive Lee (`2002`) Rational-Exponent Reduction (`clocked_lee02_cfg_to_bmm_exp`):**
Any gate-charged subcubic `ClockedCFGCParser` running in `O(|G|_{bits} · (n + 1)^{3 - num/den})`
gates (`0 < num`, `0 < den`, `num ≤ 3 * den`) compiles constructively with zero added gates into
a `ClockedBMMSolver` running in `O(m^{3 - (2 * num - 1)/(6 * den)})` gates! -/
theorem clocked_lee02_cfg_to_bmm_exp {num den : Nat}
    (h : HasClockedSubcubicCFGCParserExp num den) :
    HasClockedBMMExp (2 * num - 1) (6 * den) := by
  rcases h with ⟨hnum, hden, hnum_le, P, C, hbound⟩
  obtain ⟨Klog, hKlog_pos, hKlog⟩ := poly_log_le_const_mul (6 * den)
  let C_bmm := (C + 1) * 450 * 1000 ^ 6 * Klog
  refine ⟨by omega, by omega, clockedLeeExtractBMMSolver P, C_bmm, fun m hm => ?_⟩
  have hcirc := hbound 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 (3 * leeEll m + 1)
    (by decide) (leeVCard_pos _ _)
  rw [show (clockedLeeExtractBMMSolver P).gateCount m =
      P.gateCount 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 (3 * leeEll m + 1) from
      clockedLeeExtractBmmCirc_size P hm]
  have hpow6 : (P.gateCount 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3
      (3 * leeEll m + 1)) ^ (6 * den) ≤
      (C ^ den * (cfgGrammarBits 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 + 1) ^ den *
        (3 * leeEll m + 1 + 1) ^ (3 * den - num)) ^ 6 := by
    rw [Nat.mul_comm 6 den, pow_mul]
    exact Nat.pow_le_pow_left hcirc 6
  have hrBin := leeBinRuleSlots_le hm
  have hm2_pos : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
  have hbw3 : bitWidth 3 = 2 := by decide
  have hbwV := bitWidth_leeVCard_le hm
  have hGbits : cfgGrammarBits 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 + 1 ≤
      450 * m ^ 2 * (Nat.log2 m + 2) := by
    unfold cfgGrammarBits
    rw [hbw3]
    have h1 : leeBinRuleSlots m + 3 + 1 ≤ 29 * m ^ 2 := by omega
    have h2 : 3 * bitWidth (leeVCard (leeG m) (leeEll m)) + 2 + 2 ≤ 15 * (Nat.log2 m + 2) := by
      omega
    have hprod := Nat.mul_le_mul h1 h2
    have h1_le : 1 ≤ m ^ 2 * (Nat.log2 m + 2) := Nat.mul_pos hm2_pos (by omega)
    calc (leeBinRuleSlots m + 3 + 1) * (3 * bitWidth (leeVCard (leeG m) (leeEll m)) + 2 + 2) + 1
        ≤ 29 * m ^ 2 * (15 * (Nat.log2 m + 2)) + 1 := by omega
      _ = 435 * (m ^ 2 * (Nat.log2 m + 2)) + 1 := by ring
      _ ≤ 450 * (m ^ 2 * (Nat.log2 m + 2)) := by omega
      _ = 450 * m ^ 2 * (Nat.log2 m + 2) := by ring
  have hG6 : (cfgGrammarBits 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 + 1) ^ (6 * den) ≤
      450 ^ (6 * den) * Klog * m ^ (12 * den + 1) := by
    calc (cfgGrammarBits 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 + 1) ^ (6 * den)
        ≤ (450 * m ^ 2 * (Nat.log2 m + 2)) ^ (6 * den) := Nat.pow_le_pow_left hGbits _
      _ = 450 ^ (6 * den) * m ^ (12 * den) * (Nat.log2 m + 2) ^ (6 * den) := by
          rw [mul_pow, mul_pow, ← pow_mul, show 2 * (6 * den) = 12 * den by ring]
      _ ≤ 450 ^ (6 * den) * m ^ (12 * den) * (Klog * m) := Nat.mul_le_mul_left _ (hKlog m hm)
      _ = 450 ^ (6 * den) * Klog * m ^ (12 * den + 1) := by rw [pow_succ]; ring
  have hStr6 : ((3 * leeEll m + 1 + 1) ^ (3 * den - num)) ^ 6 ≤
      (1000 ^ 6) ^ (3 * den) * m ^ (6 * den - 2 * num) := by
    have hpow_str := leeString_len_succ_cube_le hm
    have h_eq : (3 * den - num) * 6 = 3 * (6 * den - 2 * num) := by omega
    calc ((3 * leeEll m + 1 + 1) ^ (3 * den - num)) ^ 6
        = (3 * leeEll m + 1 + 1) ^ ((3 * den - num) * 6) := (pow_mul _ _ _).symm
      _ = ((3 * leeEll m + 1 + 1) ^ 3) ^ (6 * den - 2 * num) := by rw [h_eq, pow_mul]
      _ ≤ (1000 * m) ^ (6 * den - 2 * num) := Nat.pow_le_pow_left hpow_str _
      _ = 1000 ^ (6 * den - 2 * num) * m ^ (6 * den - 2 * num) := mul_pow _ _ _
      _ ≤ 1000 ^ (18 * den) * m ^ (6 * den - 2 * num) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (1000 ^ 6) ^ (3 * den) * m ^ (6 * den - 2 * num) := by rw [← pow_mul]; ring_nf
  have hC6 : C ^ (6 * den) ≤ (C + 1) ^ (6 * den) := Nat.pow_le_pow_left (Nat.le_succ C) _
  have hKlog_pow : Klog ≤ Klog ^ (6 * den) := Nat.le_self_pow (by omega) Klog
  have h1000_pow : (1000 ^ 6) ^ (3 * den) ≤ (1000 ^ 6) ^ (6 * den) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hrhs_expand :
      (C ^ den * (cfgGrammarBits 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 + 1) ^ den *
        (3 * leeEll m + 1 + 1) ^ (3 * den - num)) ^ 6 =
      C ^ (6 * den) *
        (cfgGrammarBits 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 + 1) ^ (6 * den) *
        ((3 * leeEll m + 1 + 1) ^ (3 * den - num)) ^ 6 := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm den 6]
  have hexp_m : 12 * den + 1 + (6 * den - 2 * num) = 3 * (6 * den) - (2 * num - 1) := by omega
  have hCbmm_pow :
      (C + 1) ^ (6 * den) * (450 ^ (6 * den) * (1000 ^ 6) ^ (6 * den) * Klog ^ (6 * den)) =
      C_bmm ^ (6 * den) := by dsimp only [C_bmm]; rw [mul_pow, mul_pow, mul_pow]; ring
  calc (P.gateCount 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 (3 * leeEll m + 1)) ^ (6 * den)
      ≤ C ^ (6 * den) *
          (cfgGrammarBits 3 (leeVCard (leeG m) (leeEll m)) (leeBinRuleSlots m) 3 + 1) ^ (6 * den) *
          ((3 * leeEll m + 1 + 1) ^ (3 * den - num)) ^ 6 := hrhs_expand ▸ hpow6
    _ ≤ (C + 1) ^ (6 * den) * (450 ^ (6 * den) * Klog * m ^ (12 * den + 1)) *
          ((1000 ^ 6) ^ (3 * den) * m ^ (6 * den - 2 * num)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hC6 hG6) hStr6
    _ ≤ (C + 1) ^ (6 * den) * (450 ^ (6 * den) * Klog ^ (6 * den) * m ^ (12 * den + 1)) *
          ((1000 ^ 6) ^ (6 * den) * m ^ (6 * den - 2 * num)) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKlog_pow)))
          (Nat.mul_le_mul_right _ h1000_pow)
    _ = ((C + 1) ^ (6 * den) * (450 ^ (6 * den) * (1000 ^ 6) ^ (6 * den) * Klog ^ (6 * den))) *
          (m ^ (12 * den + 1) * m ^ (6 * den - 2 * num)) := by ring
    _ = C_bmm ^ (6 * den) * m ^ (3 * (6 * den) - (2 * num - 1)) := by
        rw [hCbmm_pow, ← pow_add, hexp_m]

/-- **Flagship Clocked Lee (`2002`) Reduction (`clocked_lee02_cfg_to_bmm_subcubic`):**
Existence of a subcubic gate-charged `ClockedCFGCParser` implies existence of a subcubic
gate-charged `ClockedBMMSolver`. -/
theorem clocked_lee02_cfg_to_bmm_subcubic :
    HasClockedSubcubicCFGCParser → HasClockedSubcubicBMM := by
  rintro ⟨num, den, h⟩
  exact ⟨2 * num - 1, 6 * den, by obtain ⟨hnum, _⟩ := h; omega, clocked_lee02_cfg_to_bmm_exp h⟩

/-- Direct bridge into `FM71.HasSubcubicBmmCirc`: any subcubic `ClockedCFGCParser` yields a
subcubic `FM71` Boolean matrix multiplication circuit family (and hence subcubic `TC` circuits via
`fm71_subcubic_bmm_iff_subcubic_tc`). -/
theorem clocked_lee02_cfg_to_fm71_subcubic_bmm_and_tc :
    HasClockedSubcubicCFGCParser → FM71.HasSubcubicBmmCirc ∧ FM71.HasSubcubicTcCirc := by
  intro h
  have hbmm := hasClockedSubcubicBMM_iff_fm71_hasSubcubicBmmCirc.mp
    (clocked_lee02_cfg_to_bmm_subcubic h)
  exact ⟨hbmm, fm71_subcubic_bmm_iff_subcubic_tc.mp hbmm⟩

end Lee02ClockedReduction

/-! ## Section 5: Upstream Caller Bridges (Zero Edits to Existing Modules) -/

section CallerBridges

/-- **Caller Bridge 1 (`clocked_abw15_kclique_to_cfg_and_lee02_bridge`):**
Re-anchors `PNP.EditDistanceSETHAndKCliqueCFGCore.abw15_kclique_to_cfg_and_lee02_contrast` onto
the clocked gate-charged `HasClockedSubcubicCFGCParser → HasClockedSubcubicBMM` reduction while
preserving all combinatorial `abwGrammar` and `leeGrammar` theorems intact. -/
theorem clocked_abw15_kclique_to_cfg_and_lee02_bridge :
    PNP.EditDistanceSETHAndKCliqueCFGCore.abwGrammar.ruleCount = 147 ∧
    (∀ {n r : Nat} (_hn : 1 ≤ n) (_hr : 1 ≤ r) (G : Fin n → Fin n → Bool)
      (_hG : ∀ u v : Fin n, G u v = G v u) (A B C : List (Fin r → Fin n)),
      Accepts PNP.EditDistanceSETHAndKCliqueCFGCore.abwGrammar
        (PNP.EditDistanceSETHAndKCliqueCFGCore.abwWord n r G A B C) ↔
        PNP.EditDistanceSETHAndKCliqueCFGCore.HasTripartiteRClique n r G A B C) ∧
    (∀ {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m),
      (leeGrammar (leeG_pos hm) (leeEll_pos m)
        (padBoolMat (le_leeG_mul_leeEll hm) A)
        (padBoolMat (le_leeG_mul_leeEll hm) B)).ruleCount ≤ 25 * m ^ 2) ∧
    (HasClockedSubcubicCFGCParser → HasClockedSubcubicBMM) ∧
    (HasClockedSubcubicCFGCParser → FM71.HasSubcubicBmmCirc) := by
  have h := PNP.EditDistanceSETHAndKCliqueCFGCore.abw15_kclique_to_cfg_and_lee02_contrast
  exact ⟨h.1, h.2.1, h.2.2.2.1, clocked_lee02_cfg_to_bmm_subcubic,
    fun hp => (clocked_lee02_cfg_to_fm71_subcubic_bmm_and_tc hp).1⟩

/-- **Caller Bridge 2 (`clocked_hyperclique_cfg_bmm_bridge`):**
Re-anchors `PNP.HypercliqueAndFineGrainedCryptoAtlas` (`abwGrammar`, `dyckGrammar`, and exact
combinatorial `lee02_bmm_reduces_to_cfg_parsing.1`) alongside the repaired clocked Lee (`2002`)
subcubic reduction and `naiveSchoolbookBMMSolver` cubic negative control. -/
theorem clocked_hyperclique_cfg_bmm_bridge :
    (PNP.EditDistanceSETHAndKCliqueCFGCore.abwGrammar.ruleCount = 147 ∧
      Accepts dyckGrammar [false, false, true, false, true, true] ∧
      ¬ Accepts dyckGrammar [false, true, true, false] ∧
      (∀ {m : Nat} (hm : 1 ≤ m) (A B : BoolMat m) (i j : Fin m),
        let ℓ := leeEll m
        let g := leeG m
        let A' := padBoolMat (le_leeG_mul_leeEll hm) A
        let B' := padBoolMat (le_leeG_mul_leeEll hm) B
        let i₁ : Fin g := ⟨i.val / ℓ, Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm))⟩
        let i₂ : Fin ℓ := ⟨i.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
        let j₁ : Fin g := ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm]; exact lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm))⟩
        let j₂ : Fin ℓ := ⟨j.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
        bmmMul A B i j = true ↔
          Derives (leeGrammar (leeG_pos hm) (leeEll_pos m) A' B') (.S i₁ j₁)
            (wordSlice (leeString ℓ) (ℓ - 1 - i₂.val) (2 * ℓ + 2 + j₂.val)))) ∧
    (HasClockedSubcubicCFGCParser → HasClockedSubcubicBMM ∧ FM71.HasSubcubicBmmCirc) ∧
    (∀ C : Nat, ¬ (∀ m : Nat, 1 ≤ m →
      (naiveSchoolbookBMMSolver.gateCount m) ^ 100 ≤ C ^ 100 * m ^ 299)) :=
  ⟨⟨PNP.EditDistanceSETHAndKCliqueCFGCore.abwGrammar_ruleCount,
    dyck_valiant_witness.1, dyck_valiant_witness.2,
    fun hm A B i j => lee02_bmm_reduces_to_cfg_parsing.1 hm A B i j⟩,
   fun h => ⟨clocked_lee02_cfg_to_bmm_subcubic h,
     (clocked_lee02_cfg_to_fm71_subcubic_bmm_and_tc h).1⟩,
   naiveSchoolbookBMMSolver_violates_299_over_100⟩

/-- **Caller Bridge 3 (`clocked_valiant75_lee02_atlas_bridge`):**
Re-anchors `PNP.CFGParsingBMMValiant75Lee02Atlas.cfg_parsing_bmm_unconditional_atlas` by
replacing the unclocked `HasSubcubicCFGCParser → HasSubcubicBMM` implication with the
gate-charged `HasClockedSubcubicCFGCParser → HasClockedSubcubicBMM ∧ FM71.HasSubcubicBmmCirc ∧
FM71.HasSubcubicTcCirc` transfer, non-vacuity `Nonempty ClockedCFGCParser`, `2 * m²` BMM gate
lower bound, and `O(m³)` schoolbook negative control. -/
theorem clocked_valiant75_lee02_atlas_bridge :
    ((∀ {Alpha V : Type} [Fintype V] [DecidableEq V] (G : CNFGrammar Alpha V) (w : List Alpha),
        Accepts G w ↔
          0 < w.length ∧
            G.start ∈ nonAssocClosure G (initWordMat G w)
              ⟨0, Nat.zero_lt_succ _⟩ ⟨w.length, Nat.lt_succ_self _⟩) ∧
      (∀ {Alpha V : Type} [Fintype V] [DecidableEq V] (G : CNFGrammar Alpha V) (k : Nat)
        (M : NTMat (2 ^ k) V), M.IsStrictlyUpper →
        valiantComplete G k M = nonAssocClosure G M) ∧
      ((2 : ℝ) < Real.logb 2 7 ∧ Real.logb 2 7 < (2.81 : ℝ) ∧ Real.logb 2 7 < (3 : ℝ)) ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : CNFGrammar Bool V),
        bmmQueriesPerMatMul G ≤ G.ruleCount)) ∧
    (fastFloydWarshall rightAssocWitnessGrammar
      (fastInitWordMat rightAssocWitnessGrammar [0, 1, 2, 3]) 0 4 6 = false ∧
      Accepts rightAssocWitnessGrammar [0, 1, 2, 3]) ∧
    (HasClockedSubcubicCFGCParser →
      HasClockedSubcubicBMM ∧ FM71.HasSubcubicBmmCirc ∧ FM71.HasSubcubicTcCirc) ∧
    (Nonempty ClockedCFGCParser ∧
      (∀ (S : ClockedBMMSolver) (m : Nat), 1 ≤ m → 2 * (m * m) ≤ S.gateCount m) ∧
      (∀ C : Nat, ¬ (∀ m : Nat, 1 ≤ m →
        (naiveSchoolbookBMMSolver.gateCount m) ^ 100 ≤ C ^ 100 * m ^ 299))) := by
  have hatl := PNP.CFGParsingBMMValiant75Lee02Atlas.cfg_parsing_bmm_unconditional_atlas
  exact ⟨hatl.1, hatl.2.2.1,
    fun h => let f := clocked_lee02_cfg_to_fm71_subcubic_bmm_and_tc h
      ⟨clocked_lee02_cfg_to_bmm_subcubic h, f.1, f.2⟩,
    ⟨cykClockedCFGCParser_nonempty,
      fun S m hm => clockedBMMSolver_gateCount_ge_input_size S hm,
      naiveSchoolbookBMMSolver_violates_299_over_100⟩⟩

end CallerBridges

end PNP.ClockedLee02CFGParsingAndBMMRepairCore
