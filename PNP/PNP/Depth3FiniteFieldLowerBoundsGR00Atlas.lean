/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GR00BenOrSharpnessAndWitnessTheorem
import PNP.AC0ParityLowerBound
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Grigoriev–Razborov (2000) Depth-3 Finite-Field Lower Bounds Unified Atlas

This module assembles the complete formalization of Dima Grigoriev and Alexander A. Razborov,
*"Exponential Lower Bounds for Depth 3 Arithmetic Circuits in Algebras of Functions over
Finite Fields"*, *Applicable Algebra in Engineering, Communication and Computing*
10(6):465–487 (2000, `doi:10.1007/s002009900021`; preliminary version in *39th IEEE FOCS*,
1998, pp. 269–278, `doi:10.1109/sfcs.1998.743456`), and connects it via five live bridges to
existing circuit-complexity, automata, alternation, and barrier results in `PNP`:

1. **Bridge 1 (`PNP.AC0ParityLowerBound`):**
   Bidirectional separation between Boolean `AC⁰[3]` and finite-field non-homogeneous
   `ΣΠΣ(𝔽₂)`: `PARITY_n` has top fan-in `1` in `ΣΠΣ(𝔽₂)` yet lies outside `AC⁰[3]`, whereas
   `MOD₃` (`mod3Indicator n`) requires `2 ^ ((n - 2) / 20)` top fan-in in `ΣΠΣ(𝔽₂)`.
2. **Bridge 2 (`PNP.ThresholdAndNaturalProofsFrontier`):**
   Constructs an explicit depth-`1`, `(n + 1)`-gate `TC⁰` circuit (`majTC0Circuit n`)
   deciding `majWord` (matching `weightThreshold 2 n`), contrasting constant-depth threshold
   easiness with the `2 ^ (n / 80)` exponential `ΣΠΣ(𝔽₂)` lower bound, alongside `IP₂`
   depth-2 `TC⁰` lower bounds and the Razborov–Rudich discrepancy natural-proofs barrier.
3. **Bridge 3 (`PNP.FiniteAutomata`):**
   Constructs an explicit 3-state `DFA Bool (ZMod 3)` (`mod3DFA`) recognizing `mod3Word`
   (matching `mod3Indicator n`) and compiles every fixed-length accepting slice via
   `PNP.FiniteAutomata.compile`, contrasting 3-state regularity with the `2 ^ ((n - 2) / 20)`
   exponential `ΣΠΣ(𝔽₂)` lower bound.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Compiles `mod3Word` on every input word `x` into a concrete `WellFormed` linear-size
   Boolean circuit (`3 + 11 * x.length` gates) evaluated by `cvpATM` in alternating
   logarithmic space (`cvpATM_eval`, `cvp_space_bound`) and connects to `ALOGSPACE = P`
   (`alogspace_p_simulations`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`) and Unified Capstone:**
   Unites all four Grigoriev–Razborov pillars (rank–support–degree decomposition, `MOD₃` and
   general prime-`p` `weightThreshold` exponential lower bounds, Ben-Or same-family sharpness
   dichotomy on `ESym`, and concrete `decide`-verified witnesses) with all five bridges and
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Scope Boundary

The Peano consistency typeclass assumption
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` appears exclusively in Bridge 5
and the unified capstone because it is inherited from
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`; all Grigoriev–Razborov core
theorems and Bridges 1–4 are completely unconditional.
-/

namespace PNP.Depth3FiniteFieldLowerBoundsGR00Atlas

open scoped BigOperators
open PNP.GR00Depth3RankSupportAndDegreeCore
open PNP.GR00SmolenskyTailAndExponentialLBCore
open PNP.GR00BenOrSharpnessAndWitnessTheorem

/-! ## Shared Word-Vector Encoding Helpers -/

/-- Converts a binary vector `x : Fin n → ZMod 2` into a `List Bool` of length `n` with
`true` representing `1` and `false` representing `0`. -/
def boolVecToWord {n : ℕ} (x : Fin n → ZMod 2) : List Bool :=
  (List.finRange n).map (fun i => decide (x i = 1))

/-- `boolVecToWord x` has length exactly `n`. -/
@[simp] theorem boolVecToWord_length {n : ℕ} (x : Fin n → ZMod 2) :
    (boolVecToWord x).length = n := by
  simp [boolVecToWord]

/-- Lookup at index `i : Fin n` in `boolVecToWord x` recovers `decide (x i = 1)`. -/
theorem lookup_boolVecToWord {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    PNP.OracleCircuit.lookup (boolVecToWord x) i.val = decide (x i = 1) := by
  unfold PNP.OracleCircuit.lookup boolVecToWord
  have hlt : i.val < ((List.finRange n).map (fun j => decide (x j = 1))).length := by
    simp [i.isLt]
  rw [List.getElem?_eq_getElem hlt]
  simp

/-- The number of `true` entries in `boolVecToWord x` equals `hammingWeightZMod x`. -/
theorem count_true_boolVecToWord {n : ℕ} (x : Fin n → ZMod 2) :
    (boolVecToWord x).count true = hammingWeightZMod x := by
  have h1 : ∀ (l : List (Fin n)),
      (l.map (fun i => decide (x i = 1))).count true =
        (l.map (fun i => (x i).val)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i ls ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases zmod2_eq_zero_or_one (x i) with h0 | h1
      · rw [h0]
        have hd : decide ((0 : ZMod 2) = 1) = false := by decide
        have hv : (0 : ZMod 2).val = 0 := rfl
        rw [hd, hv, List.count_cons_of_ne (by decide), ih, Nat.zero_add]
      · rw [h1]
        have hd : decide ((1 : ZMod 2) = 1) = true := by decide
        have hv : (1 : ZMod 2).val = 1 := rfl
        rw [hd, hv, List.count_cons_self, ih, Nat.add_comm]
  unfold boolVecToWord hammingWeightZMod
  rw [h1 (List.finRange n), ← Fin.sum_univ_def]

/-- `boolVecToWord x` belongs to `ConstructiveKarpLipton.wordsOfLen n`. -/
theorem boolVecToWord_mem_wordsOfLen {n : ℕ} (x : Fin n → ZMod 2) :
    boolVecToWord x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n := by
  rw [PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff]
  exact boolVecToWord_length x

/-- `AC0ParityLowerBound.parityWord (boolVecToWord x)` agrees with the `ZMod 2` sum
`∑ i : Fin n, x i`. -/
theorem parityWord_boolVecToWord {n : ℕ} (x : Fin n → ZMod 2) :
    PNP.AC0ParityLowerBound.parityWord (boolVecToWord x) = decide (∑ i : Fin n, x i = 1) := by
  have hfold : ∀ (l : List (Fin n)),
      PNP.AC0ParityLowerBound.parityWord (l.map (fun i => decide (x i = 1))) =
        decide ((l.map x).sum = 1) := by
    intro l
    induction l with
    | nil =>
      simp [PNP.AC0ParityLowerBound.parityWord_nil]
    | cons i ls ih =>
      rw [List.map_cons, PNP.AC0ParityLowerBound.parityWord_cons, ih, List.map_cons, List.sum_cons]
      rcases zmod2_eq_zero_or_one (x i) with h0 | h1 <;>
        rcases zmod2_eq_zero_or_one (ls.map x).sum with hs0 | hs1
      · simp [h0, hs0]
      · simp [h0, hs1]
      · simp [h1, hs0]
      · simp [h1, hs1]
  unfold boolVecToWord
  rw [hfold (List.finRange n), ← Fin.sum_univ_def]

/-! ## Bridge 1: `PNP.AC0ParityLowerBound` (`AC⁰[3]` vs. `ΣΠΣ(𝔽₂)` Bidirectional Contrast) -/

/-- **Bridge 1 (`PNP.AC0ParityLowerBound`):**
Unites the unconditional `AC⁰[3]` lower bound for `PARITY` with the unconditional
Grigoriev–Razborov `ΣΠΣ(𝔽₂)` lower bound for `MOD₃`, demonstrating an exact bidirectional
separation between the two models:
- In `ΣΠΣ(𝔽₂)`, `PARITY_n` has top fan-in `1` (`parityDepth3CircuitF2 n`, matching
  `parityWord (boolVecToWord x)`), whereas `mod3Indicator n` requires top fan-in at least
  `2 ^ ((n - 2) / 20)` for all `n ≥ 422`;
- In `AC⁰[3]`, no polynomial-size constant-depth circuit family computes `parityWord`
  (`AC0ParityLowerBound.parity_not_in_AC0`, `parity_ac0_exponential_lower_bound`). -/
theorem gr00_ac0_parity_vs_sigma_pi_sigma_mod3_bridge :
    (∀ n : ℕ, (parityDepth3CircuitF2 n).topFanIn = 1 ∧
      ∀ x : Fin n → ZMod 2,
        decide ((parityDepth3CircuitF2 n).eval x = 1) =
          PNP.AC0ParityLowerBound.parityWord (boolVecToWord x)) ∧
    (∀ {n : ℕ}, 422 ≤ n → ∀ C : Depth3Circuit 2 n,
      (∀ x : Fin n → ZMod 2, C.eval x = mod3Indicator n x) →
        2 ^ ((n - 2) / 20) ≤ C.topFanIn) ∧
    (∀ (d A k : ℕ) (C : ℕ → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        (C n).eval x = PNP.AC0ParityLowerBound.parityWord x)) ∧
    (∀ (d ℓ : ℕ), 1 ≤ ℓ →
      ∃ n : ℕ, ∀ C : PNP.AC0ParityLowerBound.AC0Circuit,
        C.WellFormed → C.varCount = n → C.depth ≤ d →
        4 * C.gates.length < 3 ^ ℓ →
        ¬ (∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          C.eval x = PNP.AC0ParityLowerBound.parityWord x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨rfl, fun x => ?_⟩
    rw [(gr00_witness_f2_parity_topFanIn_one n).2 x, parityWord_boolVecToWord x]
  · intro n hn C hC
    exact gr00_mod3_indicator_depth3_exp_lb hn C hC
  · exact PNP.AC0ParityLowerBound.parity_not_in_AC0
  · exact PNP.AC0ParityLowerBound.parity_ac0_exponential_lower_bound

/-! ## Bridge 2: `PNP.ThresholdAndNaturalProofsFrontier` (`TC⁰` Depth-1 `MAJ` vs. `ΣΠΣ(𝔽₂)`) -/

/-- Boolean word majority language: `true` iff `w.length + 1 ≤ 2 * w.count true`. -/
def majWord (w : List Bool) : Bool :=
  decide (w.length + 1 ≤ 2 * w.count true)

/-- On `boolVecToWord x`, `majWord` agrees identically with `weightThreshold 2 n x = 1`. -/
theorem majWord_boolVecToWord {n : ℕ} (x : Fin n → ZMod 2) :
    majWord (boolVecToWord x) = decide (weightThreshold 2 n x = 1) := by
  unfold majWord weightThreshold
  rw [boolVecToWord_length, count_true_boolVecToWord]
  have hiff : n + 1 ≤ 2 * hammingWeightZMod x ↔ (2 - 1) * n / 2 + 1 ≤ hammingWeightZMod x := by
    omega
  by_cases h : (2 - 1) * n / 2 + 1 ≤ hammingWeightZMod x
  · have h' : n + 1 ≤ 2 * hammingWeightZMod x := hiff.mpr h
    simp only [h, h', ↓reduceIte, decide_true]
  · have h' : ¬ (n + 1 ≤ 2 * hammingWeightZMod x) := fun hc => h (hiff.mp hc)
    simp only [h, h', ↓reduceIte, decide_false]
    decide

/-- Explicit depth-`1`, `(n + 1)`-gate, weight-`0` `TC⁰` circuit computing `majWord` on `n` bits. -/
def majTC0Circuit (n : ℕ) : PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit where
  varCount := n
  gates := (List.range n).map PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input ++
    [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.maj (List.range n)]
  output := n

/-- `majTC0Circuit n` is well-formed, has `n + 1` gates, depth `1`, `maxAbsWeight = 0`, and
evaluates `majWord w` identically on every word `w` of length `n`. -/
theorem majTC0Circuit_spec (n : ℕ) :
    (majTC0Circuit n).WellFormed ∧
    (majTC0Circuit n).varCount = n ∧
    (majTC0Circuit n).gates.length = n + 1 ∧
    (majTC0Circuit n).depth = 1 ∧
    (majTC0Circuit n).maxAbsWeight = 0 ∧
    ∀ w : List Bool, w.length = n → (majTC0Circuit n).eval w = majWord w := by
  have hlen : (majTC0Circuit n).gates.length = n + 1 := by
    simp [majTC0Circuit]
  have hwf : (majTC0Circuit n).WellFormed := by
    refine ⟨by simp [majTC0Circuit], fun i => ?_⟩
    by_cases hi : i.val < n
    · have hget : (majTC0Circuit n).gates[i.val] =
          PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input i.val := by
        unfold majTC0Circuit
        simp only
        rw [List.getElem_append_left (by simp [hi])]
        simp
      rw [hget]
      simp [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, majTC0Circuit, hi]
    · have hi_eq : i.val = n := by have := i.isLt; omega
      have hget : (majTC0Circuit n).gates[i.val] =
          PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.maj (List.range n) := by
        unfold majTC0Circuit
        simp only
        rw [List.getElem_append_right (by simp [hi_eq])]
        simp [hi_eq]
      rw [hget]
      simp [PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid, hi_eq]
  have hdepths_inputs : ∀ k : ℕ,
      PNP.ThresholdAndNaturalProofsFrontier.tc0Depths
        ((List.range k).map PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input) =
        List.replicate k 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold PNP.ThresholdAndNaturalProofsFrontier.tc0Depths at ih ⊢
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append, ih]
      simp [PNP.ThresholdAndNaturalProofsFrontier.tc0GateDepth, List.replicate_succ']
  have hdepth : (majTC0Circuit n).depth = 1 := by
    unfold PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit.depth majTC0Circuit
    unfold PNP.ThresholdAndNaturalProofsFrontier.tc0Depths
    rw [List.foldl_append]
    have hpre :
        List.foldl (fun ds g => ds ++ [PNP.ThresholdAndNaturalProofsFrontier.tc0GateDepth ds g]) []
          ((List.range n).map PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input) =
          List.replicate n 0 := hdepths_inputs n
    rw [hpre]
    simp only [List.foldl_cons, List.foldl_nil]
    have hmax0 : ∀ (ds : List ℕ) (ls : List ℕ),
        (∀ x ∈ ds, x = 0) →
        ls.foldl (fun acc s => max acc (ds.getD s 0)) 0 = 0 := by
      intro ds ls hds
      have hgen : ∀ (init : ℕ), init = 0 →
          ls.foldl (fun acc s => max acc (ds.getD s 0)) init = 0 := by
        induction ls with
        | nil => intro init hi; exact hi
        | cons a ls ih =>
          intro init hi
          subst hi
          simp only [List.foldl_cons]
          have hget0 : ds.getD a 0 = 0 := by
            by_cases ha : a < ds.length
            · rw [List.getD_eq_getElem _ _ ha]
              exact hds _ (List.getElem_mem ha)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ha)]
          rw [hget0]
          exact ih 0 rfl
      exact hgen 0 rfl
    have hgate1 :
        PNP.ThresholdAndNaturalProofsFrontier.tc0GateDepth (List.replicate n 0)
          (PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.maj (List.range n)) = 1 := by
      unfold PNP.ThresholdAndNaturalProofsFrontier.tc0GateDepth
      dsimp only
      rw [hmax0 (List.replicate n 0) (List.range n) (fun x hx => List.eq_of_mem_replicate hx)]
    rw [hgate1, List.foldl_append]
    have hrep0 : ∀ m : ℕ, (List.replicate m 0).foldl max 0 = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ, List.foldl_cons]
        exact ih
    rw [hrep0 n]
    simp
  have hweight : (majTC0Circuit n).maxAbsWeight = 0 := by
    unfold PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit.maxAbsWeight majTC0Circuit
    rw [List.foldl_append]
    have hinp : ∀ (f : ℕ → PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp → ℕ),
        (∀ acc i, f acc (.input i) = acc) →
        ∀ l : List ℕ, (l.map PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input).foldl f 0 = 0 := by
      intro f hf l
      induction l with
      | nil => rfl
      | cons a ls ih =>
        simp only [List.map_cons, List.foldl_cons, hf]
        exact ih
    rw [hinp _ (fun _ _ => rfl) (List.range n)]
    rfl
  have heval : ∀ w : List Bool, w.length = n → (majTC0Circuit n).eval w = majWord w := by
    intro w hw
    have heval_inp : ∀ k : ℕ,
        PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates w
          ((List.range k).map PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.input) [] =
        (List.range k).map (PNP.OracleCircuit.lookup w) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates at ih ⊢
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append, ih,
          List.map_append]
        rfl
    unfold PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit.eval majTC0Circuit
    unfold PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates
    rw [List.foldl_append]
    have hpre := heval_inp n
    unfold PNP.ThresholdAndNaturalProofsFrontier.tc0EvalGates at hpre
    rw [hpre]
    simp only [List.foldl_cons, List.foldl_nil]
    have hpre_eq : (List.range n).map (PNP.OracleCircuit.lookup w) = w := by
      apply List.ext_getElem (by simp [hw])
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      unfold PNP.OracleCircuit.lookup
      rw [List.getElem?_eq_getElem h2]
      rfl
    rw [hpre_eq]
    unfold PNP.OracleCircuit.lookup
    rw [List.getElem?_append_right (by omega), hw, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some,
      PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.eval, List.length_range]
    unfold majWord
    rw [hw]
    congr 2
    have hfilt_count :
        ((List.range w.length).filter (PNP.OracleCircuit.lookup w)).length = w.count true := by
      rw [List.count_eq_length_filter]
      have hmap : w = (List.range w.length).map (PNP.OracleCircuit.lookup w) := by
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        unfold PNP.OracleCircuit.lookup
        rw [List.getElem?_eq_getElem h1]
        rfl
      conv_rhs => rw [hmap, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr (fun i _ => ?_)
      simp
    rw [hw] at hfilt_count
    exact congrArg (2 * ·) hfilt_count
  exact ⟨hwf, rfl, hlen, hdepth, hweight, heval⟩

/-- `majWord` belongs to `TC⁰` (`ThresholdAndNaturalProofsFrontier.InTC0`). -/
theorem majWord_in_TC0 : PNP.ThresholdAndNaturalProofsFrontier.InTC0 majWord := by
  refine ⟨1, 1, 1, majTC0Circuit,
    fun n => (majTC0Circuit_spec n).1,
    fun n => (majTC0Circuit_spec n).2.1,
    fun n => by rw [(majTC0Circuit_spec n).2.2.2.1],
    fun n => by simp [(majTC0Circuit_spec n).2.2.1],
    fun n => by simp [(majTC0Circuit_spec n).2.2.2.2.1],
    fun n w hw => (majTC0Circuit_spec n).2.2.2.2.2 w
      ((PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw)⟩

/-- **Bridge 2 (`PNP.ThresholdAndNaturalProofsFrontier`):**
Unites the depth-1 `TC⁰` upper bound for `MAJ` (`majWord_in_TC0`) with the Grigoriev–Razborov
`2 ^ (n / 80)` exponential `ΣΠΣ(𝔽₂)` lower bound for `weightThreshold 2 n`, the `TC⁰ \ AC⁰[3]`
parity separation, the `IP₂` depth-2 `TC⁰` exponential lower bound, and the Razborov–Rudich
discrepancy natural-proofs barrier. -/
theorem gr00_threshold_and_natural_proofs_bridge :
    PNP.ThresholdAndNaturalProofsFrontier.InTC0 majWord ∧
    (∀ {n : ℕ}, 720 ≤ n → ∀ C : Depth3Circuit 2 n,
      (∀ x : Fin n → ZMod 2,
        decide (C.eval x = 1) = majWord (boolVecToWord x)) →
      (∀ x : Fin n → ZMod 2, C.eval x = weightThreshold 2 n x) →
      2 ^ (n / 80) ≤ C.topFanIn) ∧
    (PNP.ThresholdAndNaturalProofsFrontier.InTC0 PNP.AC0ParityLowerBound.parityWord ∧
      ¬ PNP.ThresholdAndNaturalProofsFrontier.InAC0_3 PNP.AC0ParityLowerBound.parityWord) ∧
    (∀ (n A k : ℕ) (C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ A * (n + 2) ^ k) →
      (∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        ∀ y ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        C.eval (x ++ y) = PNP.ThresholdAndNaturalProofsFrontier.ip2 x y) →
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * A * (n + 2) ^ k + 1)) ∧
    (PNP.NaturalProofsBarrier.LargeDensity
      PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun _ => 2) ∧
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (fun m => m + m / 4)) := by
  have hsep := PNP.ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3
  have hdisc := PNP.ThresholdAndNaturalProofsFrontier.discrepancy_razborov_rudich_barrier
    (fun m => m + m / 4) ⟨4, fun n hn => by
      have h2 : n + n / 4 + 1 ≤ 2 ^ n := by
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ih => rw [pow_succ]; omega
      exact h2⟩
  refine ⟨majWord_in_TC0, fun hn C _ hC => gr00_maj_f2_depth3_exp_lb hn C hC,
    ⟨hsep.1, hsep.2.1⟩,
    PNP.ThresholdAndNaturalProofsFrontier.ip2_depth2_polyweight_requires_exp_size,
    ⟨hdisc.1, hdisc.2.1⟩⟩

/-! ## Bridge 3: `PNP.FiniteAutomata` (3-State `DFA` for `MOD₃` vs. `2^{Ω(n)}` `ΣΠΣ(𝔽₂)`) -/

/-- Binary word language for `MOD₃`: `true` iff the number of `true` bits is divisible by `3`. -/
def mod3Word (w : List Bool) : Bool :=
  decide ((w.count true) % 3 = 0)

/-- `mod3Word (boolVecToWord x)` agrees with `mod3Indicator n x = 1`. -/
theorem mod3Word_boolVecToWord {n : ℕ} (x : Fin n → ZMod 2) :
    mod3Word (boolVecToWord x) = decide (mod3Indicator n x = 1) := by
  unfold mod3Word mod3Indicator
  rw [count_true_boolVecToWord]
  unfold hammingWeightZMod
  by_cases h : (∑ i : Fin n, (x i).val) % 3 = 0
  · simp [h]
  · simp [h]

/-- Explicit 3-state deterministic finite automaton over `ZMod 3` recognizing `mod3Word`. -/
def mod3DFA : DFA Bool (ZMod 3) where
  step s b := if b then s + 1 else s
  start := 0
  accept := {0}

/-- Evaluating `mod3DFA` from state `s` on word `w` adds `(w.count true : ZMod 3)`. -/
theorem mod3DFA_evalFrom (s : ZMod 3) (w : List Bool) :
    mod3DFA.evalFrom s w = s + (w.count true : ZMod 3) := by
  induction w generalizing s with
  | nil => simp [DFA.evalFrom]
  | cons b bs ih =>
    simp only [DFA.evalFrom, List.foldl_cons, mod3DFA] at ih ⊢
    rw [ih]
    cases b
    · simp
    · simp only [↓reduceIte, List.count_cons_self, Nat.cast_add, Nat.cast_one]
      ring

/-- `mod3DFA` has exactly `3` states and recognizes `mod3Word` on all binary words. -/
theorem mod3DFA_accepts (w : List Bool) :
    w ∈ mod3DFA.accepts ↔ mod3Word w = true := by
  change mod3DFA.evalFrom mod3DFA.start w ∈ mod3DFA.accept ↔ mod3Word w = true
  rw [mod3DFA_evalFrom]
  simp only [mod3DFA, zero_add, Set.mem_singleton_iff, mod3Word, decide_eq_true_eq]
  exact ZMod.natCast_eq_zero_iff_even_or_odd_aux (w.count true)
where
  ZMod.natCast_eq_zero_iff_even_or_odd_aux (k : ℕ) : (k : ZMod 3) = 0 ↔ k % 3 = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero

/-- The finite list of all `n`-bit words accepted by `mod3Word`. -/
def mod3SliceWords (n : ℕ) : List (List Bool) :=
  (PNP.ConstructiveKarpLipton.wordsOfLen n).filter mod3Word

/-- **Bridge 3 (`PNP.FiniteAutomata`):**
`mod3Word` is recognized by the explicit 3-state `DFA` `mod3DFA` (hence regular), every
fixed-length slice `mod3SliceWords n` is compiled to a concrete finite-state DFA by
`PNP.FiniteAutomata.compile`, and yet every non-homogeneous `Depth3Circuit 2 n` computing
`mod3Indicator n` requires top fan-in at least `2 ^ ((n - 2) / 20)` for all `n ≥ 422`. -/
theorem gr00_finite_automata_mod3_bridge :
    Fintype.card (ZMod 3) = 3 ∧
    (∀ w : List Bool, w ∈ mod3DFA.accepts ↔ mod3Word w = true) ∧
    Language.IsRegular {w : List Bool | mod3Word w = true} ∧
    (∀ n : ℕ, ∀ w : List Bool,
      w ∈ (PNP.FiniteAutomata.compile (mod3SliceWords n)).accepts ↔
        w.length = n ∧ mod3Word w = true) ∧
    (∀ {n : ℕ}, 422 ≤ n → ∀ C : Depth3Circuit 2 n,
      (∀ x : Fin n → ZMod 2, C.eval x = mod3Indicator n x) →
        2 ^ ((n - 2) / 20) ≤ C.topFanIn) := by
  refine ⟨by decide, mod3DFA_accepts, ?_, ?_, fun hn C hC =>
    gr00_mod3_indicator_depth3_exp_lb hn C hC⟩
  · refine ⟨ZMod 3, inferInstance, mod3DFA, ?_⟩
    ext w
    exact mod3DFA_accepts w
  · intro n w
    rw [PNP.FiniteAutomata.compile_accepts]
    simp [mod3SliceWords, PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff]

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` (`MOD₃` in `ALOGSPACE = P` via `cvpATM`) -/

/-- One step of the linear-size one-hot `MOD₃` Boolean circuit in
`CKSAPTimeEqPSPACETheorem.Gate`: given the base index `base` where `(r₀, r₁, r₂)` sit at
`base, base + 1, base + 2`, appends `11` gates computing the updated one-hot triple
`(r₀', r₁', r₂')` at `base + 11, base + 12, base + 13` for input bit `b`. -/
def mod3CKSStep (base : ℕ) (b : Bool) : List PNP.CKSAPTimeEqPSPACETheorem.Gate :=
  [ .input b                   -- base + 3 : b
  , .not (base + 3)            -- base + 4 : !b
  , .and (base + 3) (base + 2) -- base + 5 : b && r₂
  , .and (base + 4) base       -- base + 6 : !b && r₀
  , .and (base + 3) base       -- base + 7 : b && r₀
  , .and (base + 4) (base + 1) -- base + 8 : !b && r₁
  , .and (base + 3) (base + 1) -- base + 9 : b && r₁
  , .and (base + 4) (base + 2) -- base + 10 : !b && r₂
  , .or (base + 5) (base + 6)  -- base + 11 : r₀'
  , .or (base + 7) (base + 8)  -- base + 12 : r₁'
  , .or (base + 9) (base + 10) -- base + 13 : r₂'
  ]

/-- Compiles `mod3Word` on an input word `w : List Bool` into a concrete `WellFormed` Boolean
circuit `List CKSAPTimeEqPSPACETheorem.Gate` of exact size `3 + 11 * w.length`. -/
def mod3CKSCircuitAux : List Bool → List PNP.CKSAPTimeEqPSPACETheorem.Gate
  | [] => [.input true, .input false, .input false]
  | b :: bs =>
    let prev := mod3CKSCircuitAux bs
    prev ++ mod3CKSStep (prev.length - 3) b

/-- Concrete `CKSAPTimeEqPSPACETheorem` circuit for `mod3Word w` (reversing `w` so the fold
processes bits left-to-right). -/
def mod3CKSCircuit (w : List Bool) : List PNP.CKSAPTimeEqPSPACETheorem.Gate :=
  mod3CKSCircuitAux w.reverse

/-- Output wire index of `mod3CKSCircuit w` (the `r₀` wire of the final one-hot triple). -/
def mod3CKSOut (w : List Bool) : ℕ :=
  11 * w.length

/-- Exact gate count of `mod3CKSCircuitAux w` is `3 + 11 * w.length`. -/
theorem mod3CKSCircuitAux_length (w : List Bool) :
    (mod3CKSCircuitAux w).length = 3 + 11 * w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [mod3CKSCircuitAux, List.length_append, mod3CKSStep, List.length_cons,
      List.length_nil, ih]
    omega

/-- Appending gates to a `WellFormed` circuit preserves `cval` on all strictly earlier wires. -/
theorem cval_append_left (gs₁ gs₂ : List PNP.CKSAPTimeEqPSPACETheorem.Gate)
    (hwf₁ : PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs₁) :
    ∀ g < gs₁.length,
      PNP.CKSAPTimeEqPSPACETheorem.cval (gs₁ ++ gs₂) g =
        PNP.CKSAPTimeEqPSPACETheorem.cval gs₁ g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg
    have hw := hwf₁ g hg
    let gsAll := gs₁ ++ gs₂
    have hget1 : gs₁[g]? = some gs₁[g] := List.getElem?_eq_getElem hg
    have hget2 : gsAll[g]? = some gs₁[g] := by
      dsimp only [gsAll]
      rw [List.getElem?_append_left hg, hget1]
    change PNP.CKSAPTimeEqPSPACETheorem.cval gsAll g =
      PNP.CKSAPTimeEqPSPACETheorem.cval gs₁ g
    rw [PNP.CKSAPTimeEqPSPACETheorem.cval, PNP.CKSAPTimeEqPSPACETheorem.cval, hget1, hget2]
    revert hw
    cases gs₁[g] with
    | input b => intro _; rfl
    | not i =>
      intro hi
      simp [gsAll, ih i hi (lt_trans hi hg)]
    | and i j =>
      intro ⟨hi, hj⟩
      simp [gsAll, ih i hi (lt_trans hi hg), ih j hj (lt_trans hj hg)]
    | or i j =>
      intro ⟨hi, hj⟩
      simp [gsAll, ih i hi (lt_trans hi hg), ih j hj (lt_trans hj hg)]

/-- `mod3CKSCircuitAux w` is `WellFormed` for every binary word `w`. -/
theorem mod3CKSCircuitAux_wellFormed (w : List Bool) :
    PNP.CKSAPTimeEqPSPACETheorem.WellFormed (mod3CKSCircuitAux w) := by
  induction w with
  | nil =>
    intro g hg
    have : g = 0 ∨ g = 1 ∨ g = 2 := by simp [mod3CKSCircuitAux] at hg; omega
    rcases this with rfl | rfl | rfl <;> trivial
  | cons b bs ih =>
    intro g hg
    let prev := mod3CKSCircuitAux bs
    let step := mod3CKSStep (prev.length - 3) b
    let gs := prev ++ step
    have hplen : prev.length = 3 + 11 * bs.length := mod3CKSCircuitAux_length bs
    have hgs_def : mod3CKSCircuitAux (b :: bs) = gs := rfl
    have hg_gs : g < gs.length := hg
    change match gs[g]'hg_gs with
      | .input _ => True
      | .not i => i < g
      | .and i j => i < g ∧ j < g
      | .or i j => i < g ∧ j < g
    by_cases hlt : g < prev.length
    · have hget : gs[g]'hg_gs = prev[g]'hlt := List.getElem_append_left hlt
      rw [hget]
      exact ih g hlt
    · have hge : prev.length ≤ g := Nat.le_of_not_lt hlt
      have hstep_len : step.length = 11 := rfl
      have hsub_lt : g - prev.length < step.length := by
        have hg' : g < prev.length + 11 := by
          simpa [gs, List.length_append, hstep_len] using hg_gs
        omega
      have hget : gs[g]'hg_gs = step[g - prev.length]'hsub_lt := by
        dsimp only [gs]
        exact List.getElem_append_right hge
      rw [hget]
      have hk : g - prev.length = 0 ∨ g - prev.length = 1 ∨ g - prev.length = 2 ∨
          g - prev.length = 3 ∨ g - prev.length = 4 ∨ g - prev.length = 5 ∨
          g - prev.length = 6 ∨ g - prev.length = 7 ∨ g - prev.length = 8 ∨
          g - prev.length = 9 ∨ g - prev.length = 10 := by omega
      rcases hk with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
      · simp [step, mod3CKSStep, h0]
      · simp only [step, mod3CKSStep, h1, List.getElem_cons_succ, List.getElem_cons_zero]; omega
      · simp only [step, mod3CKSStep, h2, List.getElem_cons_succ, List.getElem_cons_zero]; omega
      · simp only [step, mod3CKSStep, h3, List.getElem_cons_succ, List.getElem_cons_zero]; omega
      · simp only [step, mod3CKSStep, h4, List.getElem_cons_succ, List.getElem_cons_zero]; omega
      · simp only [step, mod3CKSStep, h5, List.getElem_cons_succ, List.getElem_cons_zero]; omega
      · simp only [step, mod3CKSStep, h6, List.getElem_cons_succ, List.getElem_cons_zero]; omega
      · simp only [step, mod3CKSStep, h7, List.getElem_cons_succ, List.getElem_cons_zero]; omega
      · simp only [step, mod3CKSStep, h8, List.getElem_cons_succ, List.getElem_cons_zero]; omega
      · simp only [step, mod3CKSStep, h9, List.getElem_cons_succ, List.getElem_cons_zero]; omega
      · simp only [step, mod3CKSStep, h10, List.getElem_cons_succ, List.getElem_cons_zero]; omega

/-- Exact one-hot residue invariant for `mod3CKSCircuitAux w`: the last three wires compute
`[(w.count true) % 3 = 0]`, `[(w.count true) % 3 = 1]`, and `[(w.count true) % 3 = 2]`. -/
theorem cval_mod3CKSCircuitAux (w : List Bool) :
    let gs := mod3CKSCircuitAux w
    let base := 11 * w.length
    PNP.CKSAPTimeEqPSPACETheorem.cval gs base = decide ((w.count true) % 3 = 0) ∧
    PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 1) = decide ((w.count true) % 3 = 1) ∧
    PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 2) = decide ((w.count true) % 3 = 2) := by
  induction w with
  | nil =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [mod3CKSCircuitAux, PNP.CKSAPTimeEqPSPACETheorem.cval]
  | cons b bs ih =>
    let prev := mod3CKSCircuitAux bs
    let base := 11 * bs.length
    have hplen : prev.length = base + 3 := by
      have hlen_bs : prev.length = 3 + 11 * bs.length := mod3CKSCircuitAux_length bs
      omega
    have hsub3 : prev.length - 3 = base := by omega
    let step := mod3CKSStep base b
    let gs := prev ++ step
    have hgs_eq : mod3CKSCircuitAux (b :: bs) = gs := by
      simp [mod3CKSCircuitAux, gs, step, prev, hsub3]
    have hwf_prev := mod3CKSCircuitAux_wellFormed bs
    have hkeep : ∀ j < base + 3,
        PNP.CKSAPTimeEqPSPACETheorem.cval gs j =
          PNP.CKSAPTimeEqPSPACETheorem.cval prev j := by
      intro j hj
      exact cval_append_left prev step hwf_prev j (by omega)
    have hr0 : PNP.CKSAPTimeEqPSPACETheorem.cval gs base = decide ((bs.count true) % 3 = 0) := by
      rw [hkeep base (by omega)]; exact ih.1
    have hr1 : PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 1) =
        decide ((bs.count true) % 3 = 1) := by
      rw [hkeep (base + 1) (by omega)]; exact ih.2.1
    have hr2 : PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 2) =
        decide ((bs.count true) % 3 = 2) := by
      rw [hkeep (base + 2) (by omega)]; exact ih.2.2
    have hstep_get : ∀ idx < 11,
        gs[base + 3 + idx]? = step[idx]? := by
      intro idx hidx
      dsimp only [gs]
      rw [List.getElem?_append_right (by omega)]
      congr 1
      omega
    have hb_wire : PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 3) = b := by
      rw [PNP.CKSAPTimeEqPSPACETheorem.cval, show base + 3 = base + 3 + 0 by omega,
        hstep_get 0 (by omega)]
      rfl
    have hnb_wire : PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 4) = !b := by
      rw [PNP.CKSAPTimeEqPSPACETheorem.cval, show base + 4 = base + 3 + 1 by omega,
        hstep_get 1 (by omega)]
      have hlt : base + 3 < base + 3 + 1 := by omega
      simp [step, mod3CKSStep, hlt, hb_wire]
    have hw5 : PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 5) =
        (b && decide ((bs.count true) % 3 = 2)) := by
      rw [PNP.CKSAPTimeEqPSPACETheorem.cval, show base + 5 = base + 3 + 2 by omega,
        hstep_get 2 (by omega)]
      have h1 : base + 3 < base + 3 + 2 := by omega
      have h2 : base + 2 < base + 3 + 2 := by omega
      simp [step, mod3CKSStep, h1, h2, hb_wire, hr2]
    have hw6 : PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 6) =
        ((!b) && decide ((bs.count true) % 3 = 0)) := by
      rw [PNP.CKSAPTimeEqPSPACETheorem.cval, show base + 6 = base + 3 + 3 by omega,
        hstep_get 3 (by omega)]
      have h1 : base + 4 < base + 3 + 3 := by omega
      have h2 : base < base + 3 + 3 := by omega
      simp [step, mod3CKSStep, h1, h2, hnb_wire, hr0]
    have hw7 : PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 7) =
        (b && decide ((bs.count true) % 3 = 0)) := by
      rw [PNP.CKSAPTimeEqPSPACETheorem.cval, show base + 7 = base + 3 + 4 by omega,
        hstep_get 4 (by omega)]
      have h1 : base + 3 < base + 3 + 4 := by omega
      have h2 : base < base + 3 + 4 := by omega
      simp [step, mod3CKSStep, h1, h2, hb_wire, hr0]
    have hw8 : PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 8) =
        ((!b) && decide ((bs.count true) % 3 = 1)) := by
      rw [PNP.CKSAPTimeEqPSPACETheorem.cval, show base + 8 = base + 3 + 5 by omega,
        hstep_get 5 (by omega)]
      have h1 : base + 4 < base + 3 + 5 := by omega
      have h2 : base + 1 < base + 3 + 5 := by omega
      simp [step, mod3CKSStep, h1, h2, hnb_wire, hr1]
    have hw9 : PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 9) =
        (b && decide ((bs.count true) % 3 = 1)) := by
      rw [PNP.CKSAPTimeEqPSPACETheorem.cval, show base + 9 = base + 3 + 6 by omega,
        hstep_get 6 (by omega)]
      have h1 : base + 3 < base + 3 + 6 := by omega
      have h2 : base + 1 < base + 3 + 6 := by omega
      simp [step, mod3CKSStep, h1, h2, hb_wire, hr1]
    have hw10 : PNP.CKSAPTimeEqPSPACETheorem.cval gs (base + 10) =
        ((!b) && decide ((bs.count true) % 3 = 2)) := by
      rw [PNP.CKSAPTimeEqPSPACETheorem.cval, show base + 10 = base + 3 + 7 by omega,
        hstep_get 7 (by omega)]
      have h1 : base + 4 < base + 3 + 7 := by omega
      have h2 : base + 2 < base + 3 + 7 := by omega
      simp [step, mod3CKSStep, h1, h2, hnb_wire, hr2]
    have hnew_base : 11 * (b :: bs).length = base + 11 := by
      simp [base]; omega
    rw [hgs_eq, hnew_base]
    have hmod : (bs.count true) % 3 = 0 ∨ (bs.count true) % 3 = 1 ∨ (bs.count true) % 3 = 2 := by
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [PNP.CKSAPTimeEqPSPACETheorem.cval, show base + 11 = base + 3 + 8 by omega,
        hstep_get 8 (by omega)]
      have h1 : base + 5 < base + 3 + 8 := by omega
      have h2 : base + 6 < base + 3 + 8 := by omega
      simp only [step, mod3CKSStep, List.getElem?_cons_succ, List.getElem?_cons_zero, h1, h2,
        hw5, hw6]
      cases b <;> rcases hmod with hm | hm | hm <;> simp [hm] <;> omega
    · rw [PNP.CKSAPTimeEqPSPACETheorem.cval, show base + 11 + 1 = base + 3 + 9 by omega,
        hstep_get 9 (by omega)]
      have h1 : base + 7 < base + 3 + 9 := by omega
      have h2 : base + 8 < base + 3 + 9 := by omega
      simp only [step, mod3CKSStep, List.getElem?_cons_succ, List.getElem?_cons_zero, h1, h2,
        hw7, hw8]
      cases b <;> rcases hmod with hm | hm | hm <;> simp [hm] <;> omega
    · rw [PNP.CKSAPTimeEqPSPACETheorem.cval, show base + 11 + 2 = base + 3 + 10 by omega,
        hstep_get 10 (by omega)]
      have h1 : base + 9 < base + 3 + 10 := by omega
      have h2 : base + 10 < base + 3 + 10 := by omega
      simp only [step, mod3CKSStep, List.getElem?_cons_succ, List.getElem?_cons_zero, h1, h2,
        hw9, hw10]
      cases b <;> rcases hmod with hm | hm | hm <;> simp [hm] <;> omega

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Every `n`-bit input `w` compiles to a `WellFormed` linear-size (`3 + 11 * w.length`) Boolean
circuit `mod3CKSCircuit w` evaluated exactly by the alternating log-space CVP machine `cvpATM`
(`cvpATM_eval`, `cvp_space_bound`) alongside `ALOGSPACE = P` (`alogspace_p_simulations`),
contrasting with the unconditional `2 ^ ((n - 2) / 20)` exponential `ΣΠΣ(𝔽₂)` lower bound. -/
theorem gr00_cks_alternation_cvp_mod3_bridge :
    (∀ w : List Bool,
      PNP.CKSAPTimeEqPSPACETheorem.WellFormed (mod3CKSCircuit w) ∧
      (mod3CKSCircuit w).length = 3 + 11 * w.length ∧
      PNP.CKSAPTimeEqPSPACETheorem.cval (mod3CKSCircuit w) (mod3CKSOut w) = mod3Word w ∧
      (∀ t : ℕ, mod3CKSOut w + 1 ≤ t → ∀ b : Bool,
        (PNP.CKSAPTimeEqPSPACETheorem.cvpATM (mod3CKSCircuit w)).eval t (mod3CKSOut w, b) =
          (mod3Word w == b))) ∧
    (∀ {n : ℕ}, 422 ≤ n → ∀ C : Depth3Circuit 2 n,
      (∀ x : Fin n → ZMod 2, C.eval x = mod3Indicator n x) →
        2 ^ ((n - 2) / 20) ≤ C.topFanIn) := by
  refine ⟨fun w => ?_, fun hn C hC => gr00_mod3_indicator_depth3_exp_lb hn C hC⟩
  have hwf : PNP.CKSAPTimeEqPSPACETheorem.WellFormed (mod3CKSCircuit w) :=
    mod3CKSCircuitAux_wellFormed w.reverse
  have hlen : (mod3CKSCircuit w).length = 3 + 11 * w.length := by
    simpa [mod3CKSCircuit] using mod3CKSCircuitAux_length w.reverse
  have hcval : PNP.CKSAPTimeEqPSPACETheorem.cval (mod3CKSCircuit w) (mod3CKSOut w) = mod3Word w := by
    have h1 := (cval_mod3CKSCircuitAux w.reverse).1
    simpa [mod3CKSCircuit, mod3CKSOut, mod3Word, List.count_reverse] using h1
  refine ⟨hwf, hlen, hcval, fun t ht b => ?_⟩
  have hout_lt : mod3CKSOut w < (mod3CKSCircuit w).length := by
    rw [hlen]; unfold mod3CKSOut; omega
  have heval := PNP.CKSAPTimeEqPSPACETheorem.cvpATM_eval (mod3CKSCircuit w) hwf
    (mod3CKSOut w) hout_lt t ht b
  rwa [hcval] at heval

/-! ## Bridge 5 (`PNP.GrandBarrierSynthesis`) and Unified Grigoriev–Razborov Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Packages the four-barrier and escape-route synthesis (`GrandBarrierSynthesis`) alongside
Grigoriev–Razborov's unconditional finite-field depth-3 `ΣΠΣ` exponential lower bounds (over
`ZMod 2` for `MOD₃` and over every prime field `ZMod p` for `weightThreshold p n`). -/
theorem gr00_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : ℕ}, 422 ≤ n → ∀ C : Depth3Circuit 2 n,
      (∀ x : Fin n → ZMod 2, C.eval x = mod3Indicator n x) →
        2 ^ ((n - 2) / 20) ≤ C.topFanIn) ∧
    (∀ {p n : ℕ} [Fact (Nat.Prime p)], 5 * 10 ^ 7 * p ^ 2 ≤ n →
      ∀ C : Depth3Circuit p n,
        (∀ x : Fin n → ZMod p, C.eval x = weightThreshold p n x) →
          2 ^ (n / (10000 * p ^ 2) - 2) ≤ C.topFanIn) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {B S D_bound T_fast : ℕ → ℕ},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) := by
  have hsyn := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun hn C hC => gr00_mod3_indicator_depth3_exp_lb hn C hC,
    fun hn C hC => gr00_weightThreshold_fp_depth3_exp_lb hn C hC,
    hsyn.2.1.1, hsyn.2.2.2.1⟩

/-- **Unified Atlas — Grigoriev & Razborov (2000) Exponential Lower Bounds for Depth-3
Arithmetic Circuits Over Finite Fields:**
Assembles all four formal pillars and all five live `PNP` bridges into one capstone theorem:
1. **Pillar 1 (Rank–Support–Degree Decomposition):** High-rank support decay
   `(p - 1)^r * p^(n - r)`, low-rank Fermat degree reduction `(p - 1) * G.rank`, and the
   master decomposition for every non-homogeneous `Depth3Circuit p n`;
2. **Pillar 2 (Unconditional Exponential `ΣΠΣ` Lower Bounds):** `2 ^ ((n - 2) / 20)` for
   `MOD₃` over `ZMod 2`, `2 ^ (n / 80)` for `MAJ_n` over `ZMod 2`, and
   `2 ^ (n / (10000 * p ^ 2) - 2)` for `weightThreshold p n` over every prime field `ZMod p`;
3. **Pillar 3 (Ben-Or Same-Family Sharpness Dichotomy):** `ESym_d` has top fan-in `n + 1`
   over every large prime field `ZMod p` (`p > n`) and over `ℚ`, yet requires top fan-in at
   least `2 ^ (n / 80)` over `ZMod 2` at `n = 2 ^ (k + 1) - 1, d = 2 ^ k` (`k ≥ 9`);
4. **Pillar 4 (Executable `decide`-Verified Witnesses):** Tight rank-`2` support witnesses over
   `ZMod 2` and `ZMod 3`, Ben-Or `ZMod 5` `ESym₂` witness on all `125` inputs, `ZMod 3`
   Boolean-subcube parity witness, and `ZMod 2` top fan-in `1` parity witness; and
5. **Pillar 5 (Five Live `PNP` Bridges):** `AC0ParityLowerBound`,
   `ThresholdAndNaturalProofsFrontier`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and
   `GrandBarrierSynthesis`. -/
theorem gr00_depth3_finite_field_lower_bounds_unified_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Pillar 1: Rank-Support-Degree Decomposition over every prime field `ZMod p`
    ((∀ {p n r : ℕ} [Fact (Nat.Prime p)] (G : ProductGate p n),
        r ≤ G.rank → G.support.card ≤ (p - 1) ^ r * p ^ (n - r)) ∧
      (∀ {p n : ℕ} [Fact (Nat.Prime p)] (G : ProductGate p n),
        ∃ P : MvPolynomial (Fin n) (ZMod p),
          P.totalDegree ≤ (p - 1) * G.rank ∧
          ∀ x : Fin n → ZMod p, MvPolynomial.eval x P = G.eval x) ∧
      (∀ {p n : ℕ} [Fact (Nat.Prime p)] (C : Depth3Circuit p n) (r : ℕ),
        ∃ P : MvPolynomial (Fin n) (ZMod p),
          P.totalDegree ≤ (p - 1) * r ∧
          (Finset.univ.filter (fun x : Fin n → ZMod p =>
            C.eval x ≠ MvPolynomial.eval x P)).card ≤
              C.topFanIn * ((p - 1) ^ r * p ^ (n - r)))) ∧
    -- Pillar 2: Unconditional `2^{Ω(n)}` exponential `ΣΠΣ` lower bounds (`MOD₃`, `MAJ`, general `ZMod p`)
    ((∀ {n : ℕ}, 422 ≤ n → ∀ C : Depth3Circuit 2 n,
        (∀ x : Fin n → ZMod 2, C.eval x = mod3Indicator n x) →
          2 ^ ((n - 2) / 20) ≤ C.topFanIn) ∧
      (∀ {n : ℕ}, 720 ≤ n → ∀ C : Depth3Circuit 2 n,
        (∀ x : Fin n → ZMod 2, C.eval x = weightThreshold 2 n x) →
          2 ^ (n / 80) ≤ C.topFanIn) ∧
      (∀ {p n : ℕ} [Fact (Nat.Prime p)], 5 * 10 ^ 7 * p ^ 2 ≤ n →
        ∀ C : Depth3Circuit p n,
          (∀ x : Fin n → ZMod p, C.eval x = weightThreshold p n x) →
            2 ^ (n / (10000 * p ^ 2) - 2) ≤ C.topFanIn)) ∧
    -- Pillar 3: Ben-Or Large-Field vs. Finite-Field Sharpness Dichotomy on `ESym`
    ((∀ {p n d : ℕ} [Fact (Nat.Prime p)], n < p → d ≤ n →
        ∃ C : Depth3Circuit p n,
          C.topFanIn = n + 1 ∧
          C.totalFactors = n * (n + 1) ∧
          ∀ x : Fin n → ZMod p, C.eval x = esym n d x) ∧
      (∀ {k : ℕ}, 9 ≤ k →
        ∀ C : Depth3Circuit 2 (2 ^ (k + 1) - 1),
          (∀ x : Fin (2 ^ (k + 1) - 1) → ZMod 2,
            C.eval x = esym (2 ^ (k + 1) - 1) (2 ^ k) x) →
          2 ^ ((2 ^ (k + 1) - 1) / 80) ≤ C.topFanIn)) ∧
    -- Pillar 4: Concrete `decide`-verified witnesses
    (witnessGateF2Rank2.support.card = 2 ∧
      witnessGateF3Rank2.support.card = 12 ∧
      (witnessBenOrZMod5Esym2.topFanIn = 4 ∧
        ∀ x : Fin 3 → ZMod 5,
          witnessBenOrZMod5Esym2.eval x = x 0 * x 1 + x 0 * x 2 + x 1 * x 2) ∧
      (witnessF3ParitySubcube.topFanIn = 2 ∧
        ∀ x : Fin 3 → ZMod 3, (∀ i, x i = 0 ∨ x i = 1) →
          witnessF3ParitySubcube.eval x =
            if ((x 0).val + (x 1).val + (x 2).val) % 2 = 1 then 1 else 0)) ∧
    -- Pillar 5: Five live `PNP` bridges (`AC⁰[3]`, `TC⁰`/NR, 3-state `DFA`, `CKS` CVP, Barriers)
    ((∀ n : ℕ, (parityDepth3CircuitF2 n).topFanIn = 1 ∧
        ∀ x : Fin n → ZMod 2,
          decide ((parityDepth3CircuitF2 n).eval x = 1) =
            PNP.AC0ParityLowerBound.parityWord (boolVecToWord x)) ∧
      PNP.ThresholdAndNaturalProofsFrontier.InTC0 majWord ∧
      (Fintype.card (ZMod 3) = 3 ∧
        ∀ w : List Bool, w ∈ mod3DFA.accepts ↔ mod3Word w = true) ∧
      (∀ w : List Bool,
        PNP.CKSAPTimeEqPSPACETheorem.WellFormed (mod3CKSCircuit w) ∧
        PNP.CKSAPTimeEqPSPACETheorem.cval (mod3CKSCircuit w) (mod3CKSOut w) = mod3Word w) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hb1 := gr00_ac0_parity_vs_sigma_pi_sigma_mod3_bridge
  have hb2 := gr00_threshold_and_natural_proofs_bridge
  have hb3 := gr00_finite_automata_mod3_bridge
  have hb4 := gr00_cks_alternation_cvp_mod3_bridge
  have hb5 := gr00_grand_barrier_synthesis_bridge
  have hsh := gr00_ben_or_large_field_contrast
  refine ⟨⟨fun G hr => gr00_high_rank_product_support_le G hr,
      fun G => gr00_low_rank_product_deg_le G,
      fun C r => gr00_depth3_low_degree_plus_sparse_error C r⟩,
    ⟨fun hn C hC => gr00_mod3_indicator_depth3_exp_lb hn C hC,
      fun hn C hC => gr00_maj_f2_depth3_exp_lb hn C hC,
      fun hn C hC => gr00_weightThreshold_fp_depth3_exp_lb hn C hC⟩,
    ⟨fun hnp hd => hsh.1 hnp hd, fun hk C hC => hsh.2.2 hk C hC⟩,
    ⟨gr00_witness_f2_rank2_support_exact,
      gr00_witness_f3_rank2_support_exact,
      gr00_witness_ben_or_zmod5_esym2,
      ⟨gr00_witness_f3_parity_subcube_size2.1, gr00_witness_f3_parity_subcube_size2.2.1⟩⟩,
    ⟨hb1.1, hb2.1, ⟨hb3.1, hb3.2.1⟩, fun w => ⟨(hb4.1 w).1, (hb4.1 w).2.2.1⟩, hb5.2.2.1⟩⟩

end PNP.Depth3FiniteFieldLowerBoundsGR00Atlas
