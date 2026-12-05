/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKS83LogDepthSortingTheorem
import PNP.BatcherMonotoneThresholdProofs
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.BasisFormulaBalancing
import PNP.SuperconcentratorGraphCore
import PNP.GrandBarrierSynthesis

/-!
# AKS (1983) Sorting Networks, Monotone `NC¹` Thresholds, and Complexity-Atlas Synthesis

This synthesis module bridges the self-contained Ajtai–Komlós–Szemerédi (1983) logarithmic-depth
sorting network formalization (`PNP.AKS83ComparatorAndHalverCore`, `PNP.AKS83SeparatorTreeCore`,
`PNP.AKS83LogDepthSortingTheorem`) into five live complexity-theoretic components of the repository:

1. **Batcher vs. AKS Asymptotic Separation (`Section 1`):**
   - Contrasts Batcher's constructive `O(log² n)`-depth, `O(n log² n)`-comparator bitonic sorting
     network (`PNP.BatcherMonotoneThreshold.batcherSortDepth`, `batcherSortComparators`) against
     `aksNet (2 ^ r)` (`O(log n)` depth, `O(n log n)` comparators), proving strict asymptotic
     depth separation (`∀ C, ∃ r, C * (aksNet (2 ^ r)).depth < batcherSortDepth r`) alongside
     matching exact threshold semantics (`batcherSort_out_iff_card_ge` vs. `aksThresholdCircuit_spec`).
2. **Monotone `NC¹` & `TC⁰` Threshold/Majority Bridge (`Section 2`):**
   - Constructs an explicit depth-`1`, `(n + 1)`-gate, zero-weight `TC⁰` majority circuit
     `majTC0Circuit n`, proves `majWord_in_TC0 : InTC0 majWord`, proves exact equivalence with
     `majorityFn n` on `n`-bit words, and pairs the monotone `NC¹` upper bound
     (`aks83_monotone_nc1_threshold_and_majority`) with `parity_separates_TC0_from_AC0_3`.
3. **Monotone `NC¹` to Polynomial-Size Monotone `BForm` Compilation (`Section 3`):**
   - Unrolls any `MonoCircuit n` into a negation-free binary propositional formula
     `monoCircuitToBForm : BForm` preserving Boolean semantics, depth `≤ C.depth`, and AST size
     `≤ 2 ^ (C.depth + 1)`.
   - Specializes to `aksThresholdCircuit` and `aksMajorityCircuit` to obtain explicit negation-free
     `BForm` formulas of depth `O(log n)` and strictly polynomial size
     `≤ 2 ^ (aksDepthConst + 1) * n ^ aksDepthConst`, bridged to arbitrary-basis dyadic balancing
     (`PNP.BasisFormulaBalancing.bEval_dyadicToBForm`, `dyadicToBForm_bounds`).
4. **Bipartite Expander Duality (`Section 4`):**
   - Pairs Valiant's linear-size (`≤ 512 * n`) superconcentrators via bipartite concentrators
     (`PNP.SuperconcentratorGraphCore.exists_bipConcentrator`, `valiantSC_size_le`,
     `valiantSC_isSuperconcentrator`) with AKS constant-depth `ε`-halvers via bipartite expanders
     (`exists_bipartite_expander`, `expander_to_eps_halver`, `exists_eps_halver`).
5. **Grand Barrier Atlas Synthesis (`Section 5`):**
   - Integrates the AKS sorting network, monotone `NC¹` threshold/majority circuits, matching
     information-theoretic depth/size lower bounds, and kernel-verified `n = 4, 8` witnesses with
     `PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama` and
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior-Art Credit & Scope Notes

- **Prior Lean 4 Mechanization:** This development is preceded by prior mechanizations such as
  Geoffrey Irving's Lean 4 formalization `girving/aks` (`@c7fb62ed`, 117 files). Our contribution
  here packages a self-contained four-module AKS formalization together with `O(log n)`-depth
  monotone `NC¹` circuits for `Th_k^n` and `MAJ_n`, matching information-theoretic depth and size
  lower bounds, kernel-verified `n = 4, 8` sorting and halver witnesses, and the five live
  complexity-Atlas bridges below.
- **Constant Factor:** As in Ajtai–Komlós–Szemerédi (1983), Paterson (1990), and Seiferas (2009),
  the explicit depth constant `aksDepthConst = 7 * 21 * halverDepth 8192` is astronomically large,
  so Batcher's `(1/2)(log₂ n)²` network remains far smaller at practical input lengths while AKS
  strictly dominates asymptotically.
- **Halver Construction:** The unconditional halver existence theorem `exists_eps_halver`
  (and `canonicalEpsHalver`) uses a pure-`ℕ` finite-combinatorial existence proof for `O(r²)`-degree
  bipartite expanders via König's 1-factorization rather than explicit algebraic expander graphs
  (such as Margulis–Gabber–Galil); `expander_to_eps_halver` separately accepts any explicit
  `d`-regular bipartite expander multigraph directly.
-/

namespace PNP.SortingNetworkAKS83Atlas

open Finset
open PNP.AKS83ComparatorAndHalverCore
open PNP.AKS83SeparatorTreeCore
open PNP.AKS83LogDepthSortingTheorem
open PNP.BatcherMonotoneThreshold
open PNP.AC0ParityLowerBound
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.FregeTreeAndDepth
open PNP.BasisFormulaBalancing
open PNP.SuperconcentratorGraphCore
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Batcher vs. AKS Asymptotic Separation Bridge -/

/-- For every multiplicative factor `C : ℕ`, there exists `r ≥ 1` where `aksNet (2 ^ r)` beats
Batcher's bitonic sorting depth `batcherSortDepth r = r * (r + 1) / 2` by strictly more than `C`. -/
theorem aksNet_depth_strictly_beats_batcher (C : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ C * (aksNet (2 ^ r)).depth < batcherSortDepth r := by
  let k : ℕ := C * aksDepthConst + 1
  let r : ℕ := 2 * k
  have hr1 : 1 ≤ r := by dsimp only [r, k]; omega
  have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hlog : Nat.log 2 (2 ^ r) = r := Nat.log_pow (by omega) r
  have haks : (aksNet (2 ^ r)).depth ≤ aksDepthConst * (r + 1) := by
    have h := aksNet_depth_le (n := 2 ^ r) hpow1
    rwa [hlog] at h
  have hbatch : batcherSortDepth r = k * (r + 1) := by
    unfold batcherSortDepth
    change (2 * k) * (r + 1) / 2 = k * (r + 1)
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  refine ⟨r, hr1, ?_⟩
  rw [hbatch]
  calc C * (aksNet (2 ^ r)).depth
      ≤ C * (aksDepthConst * (r + 1)) := Nat.mul_le_mul_left C haks
    _ = (C * aksDepthConst) * (r + 1) := (mul_assoc _ _ _).symm
    _ < k * (r + 1) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos r)

/-- **Bridge 1 (Batcher vs. AKS Sorting Networks & Threshold Semantics):**
Packages the `O(log n)`-depth `O(n log n)`-size AKS sorting network against Batcher's
`O(log² n)`-depth `O(n log² n)`-size bitonic sorting network, proving strict asymptotic depth
separation alongside exact threshold semantics for both constructions. -/
theorem aks83_vs_batcher_asymptotic_bridge :
    (∀ r : ℕ,
      IsSortingNet (aksNet (2 ^ r)) ∧
      (aksNet (2 ^ r)).depth ≤ aksDepthConst * (r + 1) ∧
      (aksNet (2 ^ r)).size ≤ aksSizeConst * 2 ^ r * (r + 1) ∧
      batcherSortDepth r = r * (r + 1) / 2 ∧
      batcherSortComparators r ≤ r * (r + 1) * 2 ^ r) ∧
    (∀ C : ℕ, ∃ r : ℕ, 1 ≤ r ∧ C * (aksNet (2 ^ r)).depth < batcherSortDepth r) ∧
    (∀ (r : ℕ) (xs : List Bool), xs.length = 2 ^ r → ∀ k < 2 ^ r,
      (batcherBitonicSort r xs).getD k false = true ↔ k + 1 ≤ countTrue xs) ∧
    (∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (v : Fin n → Bool),
      (aksThresholdCircuit n k hk1 hkn).eval v = thresholdFn n k v) := by
  refine ⟨fun r => ?_, aksNet_depth_strictly_beats_batcher,
    fun r xs hlen k hk => batcherSort_out_iff_card_ge hlen hk,
    fun n k hk1 hkn v => (aksThresholdCircuit_spec hk1 hkn).1 v⟩
  have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hlog : Nat.log 2 (2 ^ r) = r := Nat.log_pow (by omega) r
  have hd : (aksNet (2 ^ r)).depth ≤ aksDepthConst * (r + 1) := by
    have h := aksNet_depth_le (n := 2 ^ r) hpow1
    rwa [hlog] at h
  have hs : (aksNet (2 ^ r)).size ≤ aksSizeConst * 2 ^ r * (r + 1) := by
    have h := aksNet_size_le (n := 2 ^ r) hpow1
    rwa [hlog] at h
  exact ⟨aksNet_isSortingNet (2 ^ r), hd, hs, rfl, batcherSortComparators_le r⟩

/-! ## Section 2: Monotone `NC¹` & `TC⁰` Threshold/Majority Bridge -/

/-- Strict majority language on binary words: `majWord x = true ↔ x.length + 1 ≤ 2 * x.count true`
(equivalently, `x.length / 2 + 1 ≤ x.count true`). -/
def majWord (x : PNP.ThresholdAndNaturalProofsFrontier.Word) : Bool :=
  decide (x.length + 1 ≤ 2 * (x.filter id).length)

/-- Explicit depth-`1`, `(n + 1)`-gate, zero-weight `TC⁰` circuit for `majWord` on `n`-bit words:
`n` input gates followed by a single unbounded-fan-in `.maj (List.range n)` gate. -/
def majTC0Circuit (n : ℕ) : TC0Circuit where
  varCount := n
  gates := (List.range n).map TC0GateOp.input ++ [TC0GateOp.maj (List.range n)]
  output := n

private theorem tc0EvalGates_map_input (x : PNP.ThresholdAndNaturalProofsFrontier.Word) (n : ℕ) :
    tc0EvalGates x ((List.range n).map TC0GateOp.input) [] =
      (List.range n).map (PNP.OracleCircuit.lookup x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      unfold tc0EvalGates
      rw [List.foldl_append]
      change List.foldl (fun acc g => acc ++ [g.eval x acc])
          (tc0EvalGates x ((List.range n).map TC0GateOp.input) []) [TC0GateOp.input n] = _
      rw [ih, List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil]
      rfl

private theorem tc0Depths_map_input (n : ℕ) :
    tc0Depths ((List.range n).map TC0GateOp.input) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      unfold tc0Depths
      rw [List.foldl_append]
      change List.foldl (fun ds g => ds ++ [tc0GateDepth ds g])
          (tc0Depths ((List.range n).map TC0GateOp.input)) [TC0GateOp.input n] = _
      rw [ih, List.foldl_cons, List.foldl_nil, tc0GateDepth, List.replicate_succ']

private theorem foldl_max_zero_replicate (l : List ℕ) (n : ℕ) :
    l.foldl (fun acc s => max acc ((List.replicate n 0).getD s 0)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.foldl_cons]
      have hget : (List.replicate n 0).getD a 0 = 0 := by
        simp only [List.getD_eq_getElem?_getD]
        by_cases ha : a < n
        · simp [ha]
        · simp [ha]
      rw [hget, Nat.max_self]
      exact ih

private theorem foldl_max_replicate_zero (n : ℕ) :
    (List.replicate n 0).foldl max 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.foldl_cons, Nat.max_self]
      exact ih

/-- `majTC0Circuit n` is well-formed for every `n : ℕ`. -/
theorem majTC0Circuit_wellFormed (n : ℕ) : (majTC0Circuit n).WellFormed := by
  refine ⟨by simp [majTC0Circuit], fun i => ?_⟩
  let gs := (majTC0Circuit n).gates
  have hi : i.val < gs.length := i.isLt
  have hlen : gs.length = n + 1 := by simp [gs, majTC0Circuit]
  have hgs_eq : gs = (List.range n).map TC0GateOp.input ++ [TC0GateOp.maj (List.range n)] := rfl
  change (gs[i.val]'hi).valid n i.val = true
  by_cases hlt : i.val < n
  · have hget : gs[i.val]'hi = TC0GateOp.input i.val := by
      simp only [hgs_eq]
      rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_range]
    rw [hget]
    simp [TC0GateOp.valid, hlt]
  · have heq : i.val = n := by omega
    have hget : gs[i.val]'hi = TC0GateOp.maj (List.range n) := by
      simp only [hgs_eq]
      rw [List.getElem_append_right (by simp; omega)]
      simp [heq]
    rw [hget]
    simp only [TC0GateOp.valid, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro s hs
    omega

/-- `majTC0Circuit n` has exact threshold depth `1`. -/
theorem majTC0Circuit_depth (n : ℕ) : (majTC0Circuit n).depth = 1 := by
  unfold TC0Circuit.depth tc0Depths
  simp only [majTC0Circuit]
  rw [List.foldl_append]
  change (List.foldl (fun ds g => ds ++ [tc0GateDepth ds g])
    (tc0Depths ((List.range n).map TC0GateOp.input)) [TC0GateOp.maj (List.range n)]).foldl max 0 = 1
  rw [tc0Depths_map_input, List.foldl_cons, List.foldl_nil, tc0GateDepth,
    foldl_max_zero_replicate, List.foldl_append, foldl_max_replicate_zero]
  rfl

/-- `majTC0Circuit n` has `n + 1` gates and zero linear-threshold weights (`maxAbsWeight = 0`). -/
theorem majTC0Circuit_size_weight (n : ℕ) :
    (majTC0Circuit n).gates.length = n + 1 ∧ (majTC0Circuit n).maxAbsWeight = 0 := by
  constructor
  · simp [majTC0Circuit]
  · have hzero : ∀ l : List ℕ,
        (TC0Circuit.mk n (l.map TC0GateOp.input) n).maxAbsWeight = 0 := by
      intro l
      unfold TC0Circuit.maxAbsWeight
      dsimp only
      induction l with
      | nil => rfl
      | cons _ _ ih => exact ih
    unfold TC0Circuit.maxAbsWeight
    dsimp only [majTC0Circuit]
    rw [List.foldl_append]
    change List.foldl _ (TC0Circuit.mk n ((List.range n).map TC0GateOp.input) n).maxAbsWeight
      [TC0GateOp.maj (List.range n)] = 0
    rw [hzero (List.range n)]
    rfl

/-- Exact evaluation of `majTC0Circuit n`: equals `majWord x` for every `x` of length `n`. -/
theorem majTC0Circuit_eval (n : ℕ) (x : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (hx : x.length = n) :
    (majTC0Circuit n).eval x = majWord x := by
  unfold TC0Circuit.eval tc0EvalGates
  simp only [majTC0Circuit]
  rw [List.foldl_append]
  change PNP.OracleCircuit.lookup
      (List.foldl (fun acc g => acc ++ [g.eval x acc])
        (tc0EvalGates x ((List.range n).map TC0GateOp.input) [])
        [TC0GateOp.maj (List.range n)]) n = majWord x
  have hinp : tc0EvalGates x ((List.range n).map TC0GateOp.input) [] = x := by
    rw [tc0EvalGates_map_input, ← hx]
    exact PNP.OracleCircuit.lookup_range x
  rw [hinp, List.foldl_cons, List.foldl_nil]
  have hlook : PNP.OracleCircuit.lookup (x ++ [(TC0GateOp.maj (List.range n)).eval x x]) n =
      (TC0GateOp.maj (List.range n)).eval x x := by
    unfold PNP.OracleCircuit.lookup
    rw [List.getElem?_append_right (by omega), hx, Nat.sub_self]
    rfl
  rw [hlook]
  simp only [TC0GateOp.eval, List.length_range, majWord, ← hx]
  have hfilt : ((List.range x.length).filter (PNP.OracleCircuit.lookup x)).length =
      (x.filter id).length := by
    have hmap := PNP.OracleCircuit.lookup_range x
    have h1 : (x.filter id).length =
        (((List.range x.length).map (PNP.OracleCircuit.lookup x)).filter id).length := by
      rw [hmap]
    rw [h1, List.filter_map]
    simp only [List.length_map]
    rfl
  rw [hfilt]

/-- Exact agreement between `majWord` on length-`n` words and `majorityFn n` on `Fin n → Bool`. -/
theorem majWord_eq_majorityFn (n : ℕ) (x : PNP.ThresholdAndNaturalProofsFrontier.Word)
    (hx : x.length = n) :
    majWord x = majorityFn n (fun i : Fin n => PNP.OracleCircuit.lookup x i.val) := by
  unfold majWord majorityFn thresholdFn
  have hcnt : (x.filter id).length =
      hammingWeight (fun i : Fin n => PNP.OracleCircuit.lookup x i.val) := by
    unfold hammingWeight
    have h1 : (x.filter id).length =
        ((List.finRange n).filter
          (fun i : Fin n => PNP.OracleCircuit.lookup x i.val = true)).length := by
      have hmap : (List.finRange n).map (fun i : Fin n => PNP.OracleCircuit.lookup x i.val) = x := by
        apply List.ext_getElem
        · simp [hx]
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_finRange]
          unfold PNP.OracleCircuit.lookup
          simp [hi2]
      have hf : (x.filter id).length =
          (((List.finRange n).map
            (fun i : Fin n => PNP.OracleCircuit.lookup x i.val)).filter id).length := by
        rw [hmap]
      rw [hf, List.filter_map]
      simp only [List.length_map]
      congr 1
      apply List.filter_congr
      intro i _
      simp
    rw [h1]
    have hnd : ((List.finRange n).filter
        (fun i : Fin n => PNP.OracleCircuit.lookup x i.val = true)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp
  rw [hx, hcnt]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- **`MAJ ∈ TC⁰` (`majWord_in_TC0`):** `majWord` is computed by the explicit depth-`1`,
`(n + 1)`-gate, zero-weight `TC⁰` circuit family `majTC0Circuit`. -/
theorem majWord_in_TC0 : InTC0 majWord := by
  refine ⟨1, 1, 1, majTC0Circuit, majTC0Circuit_wellFormed, fun _ => rfl,
    fun n => le_of_eq (majTC0Circuit_depth n),
    fun n => by have h := (majTC0Circuit_size_weight n).1; simp only [one_mul, pow_one]; omega,
    fun n => by have h := (majTC0Circuit_size_weight n).2; omega,
    fun n x hx =>
      majTC0Circuit_eval n x ((PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx)⟩

/-- **Bridge 2 (Monotone `NC¹` Thresholds/Majority & `TC⁰` Separation Bridge):**
Unifies the AKS `O(log n)`-depth monotone `NC¹` circuits for `Th_k^n` and `MAJ_n` with explicit
depth-`1` `TC⁰` membership `MAJ ∈ TC⁰`, exact word-level agreement between `majTC0Circuit` and
`aksMajorityCircuit`, and the strict separation `PARITY ∈ TC⁰ \ AC⁰[3]`. -/
theorem aks83_threshold_majority_monotone_nc1_and_tc0_bridge :
    InTC0 majWord ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (x : PNP.ThresholdAndNaturalProofsFrontier.Word), x.length = n →
      (majTC0Circuit n).eval x =
        (aksMajorityCircuit n hn).eval (fun i : Fin n => PNP.OracleCircuit.lookup x i.val)) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n),
      (aksMajorityCircuit n hn).depth ≤ aksDepthConst * (Nat.log 2 n + 1) ∧
      (aksMajorityCircuit n hn).gateCount ≤ aksDepthConst * n * (Nat.log 2 n + 1) ∧
      Monotone (aksMajorityCircuit n hn).eval) ∧
    (InTC0 parityWord ∧ ¬ InAC0_3 parityWord) := by
  refine ⟨majWord_in_TC0, fun n hn x hx => ?_, fun n hn => ?_,
    parity_separates_TC0_from_AC0_3.1, parity_separates_TC0_from_AC0_3.2.1⟩
  · rw [majTC0Circuit_eval n x hx, majWord_eq_majorityFn n x hx, (aksMajorityCircuit_spec hn).1]
  · have hm := aksMajorityCircuit_spec hn
    exact ⟨hm.2.1, hm.2.2, fun _ _ huv => (aksMajorityCircuit n hn).eval_monotone huv⟩

/-! ## Section 3: Monotone `NC¹` to Polynomial-Size Monotone `BForm` Bridge -/

/-- Predicate asserting that a binary propositional formula `φ : BForm` is negation- and
implication-free (built strictly from `.var`, `.bot`, `.top`, `.and`, `.or`). -/
def isMonotoneBForm : BForm → Prop
  | .var _ => True
  | .bot => True
  | .top => True
  | .neg _ => False
  | .and φ ψ => isMonotoneBForm φ ∧ isMonotoneBForm ψ
  | .or φ ψ => isMonotoneBForm φ ∧ isMonotoneBForm ψ
  | .imp _ _ => False

/-- Unroll a single fan-in-2 monotone gate `MonoGate n` over wire formulas `prev : Fin n → BForm`. -/
def unrollMonoGate {n : ℕ} (prev : Fin n → BForm) : MonoGate n → BForm
  | .id i => prev i
  | .and2 i j => .and (prev i) (prev j)
  | .or2 i j => .or (prev i) (prev j)

/-- Unroll a list of monotone circuit layers into per-wire `BForm` formulas. -/
def unrollMonoLayers {n : ℕ} (layers : List (MonoLayer n)) (init : Fin n → BForm) :
    Fin n → BForm :=
  layers.foldl (fun prev layer i => unrollMonoGate prev (layer i)) init

/-- Compile any `MonoCircuit n` into a negation-free binary propositional formula `BForm`. -/
def monoCircuitToBForm {n : ℕ} (C : MonoCircuit n) : BForm :=
  unrollMonoLayers C.layers (fun i : Fin n => .var i.val) C.outWire

private theorem unrollMonoGate_isMonotone {n : ℕ} {prev : Fin n → BForm}
    (hp : ∀ i, isMonotoneBForm (prev i)) (g : MonoGate n) :
    isMonotoneBForm (unrollMonoGate prev g) := by
  cases g with
  | id i => exact hp i
  | and2 i j => exact ⟨hp i, hp j⟩
  | or2 i j => exact ⟨hp i, hp j⟩

private theorem unrollMonoGate_bEval {n : ℕ} (prev : Fin n → BForm) (ρ : ℕ → Bool)
    (g : MonoGate n) :
    (unrollMonoGate prev g).bEval ρ = g.eval (fun i => (prev i).bEval ρ) := by
  cases g with
  | id i => rfl
  | and2 i j => rfl
  | or2 i j => rfl

private theorem unrollMonoGate_bDepth_le {n : ℕ} {prev : Fin n → BForm} {d : ℕ}
    (hd : ∀ i, (prev i).bDepth ≤ d) (g : MonoGate n) :
    (unrollMonoGate prev g).bDepth ≤ d + 1 := by
  cases g with
  | id i => exact Nat.le_succ_of_le (hd i)
  | and2 i j =>
      simp only [unrollMonoGate, BForm.bDepth]
      exact Nat.succ_le_succ (max_le (hd i) (hd j))
  | or2 i j =>
      simp only [unrollMonoGate, BForm.bDepth]
      exact Nat.succ_le_succ (max_le (hd i) (hd j))

private theorem unrollMonoGate_bSize_le {n : ℕ} {prev : Fin n → BForm} {s : ℕ}
    (hs : ∀ i, (prev i).bSize ≤ s) (g : MonoGate n) :
    (unrollMonoGate prev g).bSize ≤ 2 * s + 1 := by
  cases g with
  | id i =>
      change (prev i).bSize ≤ 2 * s + 1
      have := hs i
      omega
  | and2 i j =>
      simp only [unrollMonoGate, BForm.bSize]
      have h1 := hs i; have h2 := hs j
      omega
  | or2 i j =>
      simp only [unrollMonoGate, BForm.bSize]
      have h1 := hs i; have h2 := hs j
      omega

private theorem unrollMonoLayers_props {n : ℕ} (layers : List (MonoLayer n))
    (init : Fin n → BForm) (d : ℕ)
    (hmono : ∀ i, isMonotoneBForm (init i))
    (hdepth : ∀ i, (init i).bDepth ≤ d)
    (hsize : ∀ i, (init i).bSize ≤ 2 ^ (d + 1) - 1) :
    (∀ i, isMonotoneBForm (unrollMonoLayers layers init i)) ∧
    (∀ ρ i, (unrollMonoLayers layers init i).bEval ρ =
      evalMonoLayers layers (fun j => (init j).bEval ρ) i) ∧
    (∀ i, (unrollMonoLayers layers init i).bDepth ≤ d + layers.length) ∧
    (∀ i, (unrollMonoLayers layers init i).bSize ≤ 2 ^ (d + layers.length + 1) - 1) := by
  induction layers generalizing init d with
  | nil =>
      refine ⟨hmono, fun _ _ => rfl, hdepth, hsize⟩
  | cons L rest ih =>
      let init' : Fin n → BForm := fun i => unrollMonoGate init (L i)
      have hmono' : ∀ i, isMonotoneBForm (init' i) := fun i => unrollMonoGate_isMonotone hmono (L i)
      have hdepth' : ∀ i, (init' i).bDepth ≤ d + 1 := fun i =>
        unrollMonoGate_bDepth_le hdepth (L i)
      have hsize' : ∀ i, (init' i).bSize ≤ 2 ^ ((d + 1) + 1) - 1 := by
        intro i
        have h1 : (init' i).bSize ≤ 2 * (2 ^ (d + 1) - 1) + 1 :=
          unrollMonoGate_bSize_le hsize (L i)
        have hpow_pos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow (d + 1) 2 (by omega)
        have hpow_succ : 2 ^ ((d + 1) + 1) = 2 * 2 ^ (d + 1) := by
          rw [Nat.pow_succ, mul_comm]
        omega
      have hrec := ih init' (d + 1) hmono' hdepth' hsize'
      refine ⟨hrec.1, fun ρ i => ?_, fun i => ?_, fun i => ?_⟩
      · simp only [unrollMonoLayers, evalMonoLayers, List.foldl_cons]
        have hstep : (fun j => (init' j).bEval ρ) = L.eval (fun j => (init j).bEval ρ) := by
          funext j
          exact unrollMonoGate_bEval init ρ (L j)
        rw [← hstep]
        exact hrec.2.1 ρ i
      · have h := hrec.2.2.1 i
        simp only [unrollMonoLayers, List.foldl_cons, List.length_cons] at h ⊢
        exact le_trans h (by omega)
      · have h := hrec.2.2.2 i
        simp only [unrollMonoLayers, List.foldl_cons, List.length_cons] at h ⊢
        rw [show d + (rest.length + 1) + 1 = d + 1 + rest.length + 1 by omega]
        exact h

/-- `monoCircuitToBForm C` is negation-free (`isMonotoneBForm`), semantically equivalent to
`C.eval`, has connective depth `≤ C.depth`, and AST size `≤ 2 ^ (C.depth + 1)`. -/
theorem monoCircuitToBForm_spec {n : ℕ} (C : MonoCircuit n) :
    isMonotoneBForm (monoCircuitToBForm C) ∧
    (∀ ρ : ℕ → Bool, (monoCircuitToBForm C).bEval ρ = C.eval (fun i : Fin n => ρ i.val)) ∧
    (monoCircuitToBForm C).bDepth ≤ C.depth ∧
    (monoCircuitToBForm C).bSize ≤ 2 ^ (C.depth + 1) := by
  have h := unrollMonoLayers_props C.layers (fun i : Fin n => .var i.val) 0
    (fun _ => trivial) (fun _ => le_refl 0) (fun _ => by simp [BForm.bSize])
  refine ⟨h.1 C.outWire, fun ρ => h.2.1 ρ C.outWire, ?_, ?_⟩
  · simpa [monoCircuitToBForm, MonoCircuit.depth] using h.2.2.1 C.outWire
  · have hs := h.2.2.2 C.outWire
    simp only [zero_add] at hs
    exact le_trans hs (Nat.sub_le _ _)

/-- Explicit negation-free `O(log n)`-depth, polynomial-size `BForm` for `Th_k^n` (`1 ≤ k ≤ n`). -/
noncomputable def aksThresholdBForm (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : BForm :=
  monoCircuitToBForm (aksThresholdCircuit n k hk1 hkn)

/-- Explicit negation-free `O(log n)`-depth, polynomial-size `BForm` for `MAJ_n` (`n ≥ 1`). -/
noncomputable def aksMajorityBForm (n : ℕ) (hn : 1 ≤ n) : BForm :=
  monoCircuitToBForm (aksMajorityCircuit n hn)

private theorem two_pow_mul_log_add_one_le (C n : ℕ) (hn : 1 ≤ n) :
    2 ^ (C * (Nat.log 2 n + 1) + 1) ≤ 2 ^ (C + 1) * n ^ C := by
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow : (2 ^ Nat.log 2 n) ^ C ≤ n ^ C := Nat.pow_le_pow_left hlog C
  have hexp : C * (Nat.log 2 n + 1) + 1 = (C + 1) + Nat.log 2 n * C := by ring
  rw [hexp, Nat.pow_add, Nat.pow_mul]
  exact Nat.mul_le_mul_left _ hpow

/-- **Bridge 3 (Monotone `NC¹` to Polynomial-Size Monotone `BForm` & Dyadic Formula Balancing):**
Every threshold function `Th_k^n` (`1 ≤ k ≤ n`) and `MAJ_n` (`n ≥ 1`) admits a negation-free
`BForm` of logarithmic depth `≤ aksDepthConst * (Nat.log 2 n + 1)` and strictly polynomial size
`≤ 2 ^ (aksDepthConst + 1) * n ^ aksDepthConst`, packaged alongside general arbitrary-basis
dyadic formula balancing (`PNP.BasisFormulaBalancing.bEval_dyadicToBForm`, `dyadicToBForm_bounds`). -/
theorem aks83_monotone_nc1_to_poly_bform_bridge :
    (∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n),
      let φ := aksThresholdBForm n k hk1 hkn
      isMonotoneBForm φ ∧
      φ.bDepth ≤ aksDepthConst * (Nat.log 2 n + 1) ∧
      φ.bSize ≤ 2 ^ (aksDepthConst + 1) * n ^ aksDepthConst ∧
      (∀ ρ : ℕ → Bool, φ.bEval ρ = thresholdFn n k (fun i : Fin n => ρ i.val))) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n),
      let φ := aksMajorityBForm n hn
      isMonotoneBForm φ ∧
      φ.bDepth ≤ aksDepthConst * (Nat.log 2 n + 1) ∧
      φ.bSize ≤ 2 ^ (aksDepthConst + 1) * n ^ aksDepthConst ∧
      (∀ ρ : ℕ → Bool, φ.bEval ρ = majorityFn n (fun i : Fin n => ρ i.val))) ∧
    (∀ {B : PNP.GeneralFregeRobustness.ConnectiveSig} (φ : PNP.GeneralFregeRobustness.BasisForm B),
      (∀ ρ, (dyadicToBForm φ).bEval ρ = φ.eval ρ) ∧
      (dyadicToBForm φ).bDepth ≤ (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
      (dyadicToBForm φ).bSize ≤ 40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity)) := by
  refine ⟨fun n k hk1 hkn => ?_, fun n hn => ?_, fun φ => ?_⟩
  · have hsp := monoCircuitToBForm_spec (aksThresholdCircuit n k hk1 hkn)
    have hth := aksThresholdCircuit_spec hk1 hkn
    have hn1 : 1 ≤ n := le_trans hk1 hkn
    refine ⟨hsp.1, le_trans hsp.2.2.1 hth.2.1, ?_, fun ρ => ?_⟩
    · exact le_trans hsp.2.2.2 (le_trans
        (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hth.2.1))
        (two_pow_mul_log_add_one_le aksDepthConst n hn1))
    · rw [aksThresholdBForm, hsp.2.1 ρ, hth.1]
  · have hsp := monoCircuitToBForm_spec (aksMajorityCircuit n hn)
    have hmj := aksMajorityCircuit_spec hn
    refine ⟨hsp.1, le_trans hsp.2.2.1 hmj.2.1, ?_, fun ρ => ?_⟩
    · exact le_trans hsp.2.2.2 (le_trans
        (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hmj.2.1))
        (two_pow_mul_log_add_one_le aksDepthConst n hn))
    · rw [aksMajorityBForm, hsp.2.1 ρ, hmj.1]
  · have hb := dyadicToBForm_bounds φ
    exact ⟨fun ρ => bEval_dyadicToBForm ρ φ, hb.1, hb.2⟩

/-! ## Section 4: Bipartite Expander Duality Bridge (AKS Halvers vs. Valiant Superconcentrators) -/

/-- **Bridge 4 (Bipartite Expander Duality — AKS `ε`-Halvers vs. Valiant Superconcentrators):**
Connects the two classic complexity-theoretic uses of constant-degree bipartite expanders in this
repository:
1. Valiant's recursive `O(n)`-size (`≤ 512 * n`) superconcentrator (`valiantSC`) built from
   degree-`12` bipartite concentrators (`exists_bipConcentrator`);
2. AKS constant-depth `ε`-halvers (`exists_eps_halver`) built from constant-degree bipartite
   expanders (`exists_bipartite_expander`, `expander_to_eps_halver`) driving the `O(log n)`-depth
   sorting network `aksNet`. -/
theorem aks83_halver_vs_valiant_superconcentrator_bridge :
    (∀ n : ℕ, 4 ≤ n → Nonempty (BipConcentrator n ((3 * n + 3) / 4))) ∧
    (∀ n : ℕ, (valiantSC n).size ≤ 512 * n ∧ IsSuperconcentratorCut (valiantSC n)) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ s : ℕ,
      ∃ π : Fin (halverDepth r) → Equiv.Perm (Fin s), IsBipartiteExpander r π) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ s : ℕ,
      ∃ N : CompNet (2 * s), N.depth = halverDepth r ∧ N.size = halverDepth r * s ∧
        IsEpsHalver r N) ∧
    (∀ n : ℕ, 1 ≤ n →
      IsSortingNet (aksNet n) ∧ (aksNet n).depth ≤ aksDepthConst * (Nat.log 2 n + 1)) :=
  ⟨fun n hn => exists_bipConcentrator n hn,
   fun n => ⟨valiantSC_size_le n, valiantSC_isSuperconcentrator n⟩,
   fun r hr s => exists_bipartite_expander r s hr,
   fun r hr s => exists_eps_halver r s hr,
   fun n hn => ⟨aksNet_isSortingNet n, aksNet_depth_le hn⟩⟩

/-! ## Section 5: Grand Barrier Atlas Synthesis -/

/-- **Bridge 5 (Grand Barrier Atlas Synthesis):**
Integrates the complete AKS (1983) sorting-network suite—`O(log n)`-depth `O(n log n)`-size
sorting networks, `O(log n)`-depth monotone `NC¹` circuits for `Th_k^n` and `MAJ_n`, matching
unconditional depth (`⌈log₂ n⌉`) and size (`Ω(n log n)`) lower bounds, and kernel-verified
`n = 4, 8` sorting and halver witnesses—with the repository's unconditional separations panorama
and four-barrier synthesis (`PNP.GrandBarrierSynthesis`). -/
theorem aks83_grand_barrier_atlas_synthesis [Entailment.Consistent Peano] :
    (∃ C_d C_s : ℕ, 0 < C_d ∧ 0 < C_s ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ N : CompNet n,
          IsSortingNet N ∧
          N.depth ≤ C_d * (Nat.log 2 n + 1) ∧
          N.size ≤ C_s * n * (Nat.log 2 n + 1)) ∧
    (∃ C : ℕ, 0 < C ∧
      (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∃ M : MonoCircuit n,
          (∀ v : Fin n → Bool, M.eval v = thresholdFn n k v) ∧
          M.depth ≤ C * (Nat.log 2 n + 1) ∧
          M.gateCount ≤ C * n * (Nat.log 2 n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ M : MonoCircuit n,
          (∀ v : Fin n → Bool, M.eval v = majorityFn n v) ∧
          M.depth ≤ C * (Nat.log 2 n + 1) ∧
          M.gateCount ≤ C * n * (Nat.log 2 n + 1))) ∧
    ((∀ {n : ℕ} {N : CompNet n}, 1 ≤ n → IsSortingNet N →
        n ≤ 2 ^ N.depth ∧ Nat.clog 2 n ≤ N.depth ∧ Nat.log 2 n ≤ N.depth) ∧
      (∀ {n : ℕ} {N : CompNet n}, IsSortingNet N →
        Nat.factorial n ≤ 2 ^ N.size ∧ (2 ≤ n → (n / 2) * Nat.log 2 (n / 2) ≤ N.size))) ∧
    ((IsSortingNet sortNet4 ∧ sortNet4.depth = 3 ∧ sortNet4.size = 5) ∧
      (IsSortingNet sortNet8 ∧ sortNet8.depth = 6 ∧ sortNet8.size = 19) ∧
      (halverNet4.depth = 2 ∧ halverNet4.size = 4 ∧ ∀ r ≥ 1, IsEpsHalver r halverNet4) ∧
      (halverNet8.depth = 4 ∧ halverNet8.size = 16 ∧ ∀ r ≥ 1, IsEpsHalver r halverNet8)) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      InTC0 majWord ∧ InTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
    (¬PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬PNP.OracleCounterexample.RelativizedQ4) :=
  ⟨aks83_log_depth_sorting_network,
   aks83_monotone_nc1_threshold_and_majority,
   ⟨fun {n} {N} hn hN => aks83_comparison_lower_bound_tightness.1 n N hn hN,
    fun {n} {N} hN => aks83_comparison_lower_bound_tightness.2.1 n N hN⟩,
   concrete_sorting_and_halver_witnesses,
   ⟨unconditional_proved_separations_and_conservativity_panorama.1.1.1,
    majWord_in_TC0, parity_separates_TC0_from_AC0_3.1, parity_separates_TC0_from_AC0_3.2.1⟩,
   ⟨four_barrier_and_escape_route_synthesis.1.1.2.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.1,
    four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.1⟩⟩

end PNP.SortingNetworkAKS83Atlas
