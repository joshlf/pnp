/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Valiant84RandomFormulaTreeCore
import PNP.MonotoneNCHierarchyCore
import PNP.STConnMonotoneDepthLowerBound

/-!
# Valiant's `O(n^{5.3})` Monotone Formulas for Majority & General Thresholds (`mNC¹`)

This module derives the main theorems of Leslie G. Valiant, *"Short monotone formulae for the
majority function"*, *Journal of Algorithms* **5**(3):363–366, 1984,
`doi:10.1016/0196-6774(84)90016-6`, together with direct monotone `NC¹` (`mNC¹`) compilation,
exact `MAJ_3` optimality comparisons, and live separations against `s-t` connectivity.

## Main Results

1. **General Threshold Theorem (`valiant84_threshold_monotone_formula`):**
   For every `n ≥ 1` and every threshold `1 ≤ t ≤ n`, there exists a fan-in-2 monotone formula
   `φ : MonoFormula n` computing `Th_t^n` identically on all `2 ^ n` inputs with:
   - logarithmic depth `φ.depth ≤ 6 * Nat.log 2 n + 32`,
   - exact integer 10th-power bound `φ.leafSize ^ 10 ≤ valiantSizeConst ^ 10 * n ^ 53`,
   - real power bound `(φ.leafSize : ℝ) ≤ valiantSizeConst * n ^ (53 / 10)` (`O(n^{5.3})`),
   where `valiantSizeConst = 256 * 4 ^ 11 = 1073741824`.

2. **Short Monotone Majority Formula (`valiant84_short_monotone_majority_formula`):**
   Specializing to `t = (n + 1) / 2` (`⌈n / 2⌉`) and `t = n / 2 + 1` (`> n / 2`) proves that
   both `MAJ_n` and strict majority have `O(n^{5.3})`-leaf, `O(log n)`-depth monotone formulas.

3. **Formula-to-Circuit Compilation & `mNC¹` Containment (`valiant84_majority_monotone_nc1`):**
   Compiles any `MonoFormula n` into a well-formed `MonotoneCircuit n` preserving exact Boolean
   semantics, `size = φ.gateSize < φ.leafSize`, and `circuitDepth = φ.depth`. Consequently,
   `majorityFamily`, `strictMajorityFamily`, and every threshold schedule `thresholdFamily t`
   belong unconditionally to `InMonotoneNCLevel 1` (`mNC¹`).

4. **Complexity Separations & `MAJ_3` Optimality:**
   - **Live `mNC¹` separation (`majority_in_mNC1_stConn_not_in_mNC1`):** `majorityFamily ∈ mNC¹`
     while `stConnFamily ∉ mNC¹` and `undirSTConnFamily ∉ mNC¹`
     (bridging directly to `PNP.STConnMonotoneDepthLowerBound`).
   - **Gadget optimality (`valiant_vs_maj3_amplification_optimality`):** Every fan-in-2 monotone
     formula computing `MAJ_3` has at least `5` leaves (versus `4` for Valiant's gadget) and
     fixed-point amplification slope `3/2` (strictly below Valiant's `4 α = 6 - 2√5`), giving an
     exact integer exponent gap: Valiant achieves `< 5.3` whereas iterated 5-leaf `MAJ_3` exceeds
     `3.9 + 2.3 = 6.2`.

## Honest Scope Notes

- **Non-constructiveness:** Valiant's 1984 existence proof selects a zero-error amplification tree
  from the finite probability space `AmpTree (16 * n) k` by the probabilistic method. Extracting a
  family `C : (n : Nat) → MonotoneCircuit n` for `InMonotoneNCLevel 1` therefore uses
  `Classical.choice` (non-uniform `mNC¹`), in contrast to explicit constructive `O(log² n)`-depth
  Batcher bitonic sorting networks (`PNP.BatcherMonotoneThresholdProofs`).
- **Explicit constant factor:** The explicit constant `valiantSizeConst = 256 * 4 ^ 11` arises
  from `11` middle-bridge iterations and the integer rounding factor `2 ^ 73 ≤ 256 ^ 10` in the
  purely elementary `61 / 40` repulsion bound; it is unoptimized in favor of a short, fully
  kernel-checked proof without floating-point or transcendental approximations.
-/

namespace PNP.Valiant84

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneNCHierarchyCore
open PNP.STConnMonotoneKWGameCore
open PNP.STConnMonotoneDepthLowerBound

/-! ## Section 1: Explicit `O(n^{5.3})` Size Bounds & Main Formula Existence Theorems -/

/-- Explicit natural-number constant factor `256 * 4 ^ 11` in the `O(n^{5.3})` leaf-size bound. -/
def valiantSizeConst : Nat := 256 * 4 ^ 11

/-- Conversion from the exact integer 10th-power inequality `s ^ 10 ≤ C ^ 10 * n ^ 53` to the
real-exponent inequality `(s : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10)`. -/
theorem real_rpow_53_10_of_pow10_le {s C n : Nat} (h : s ^ 10 ≤ C ^ 10 * n ^ 53) :
    (s : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10) := by
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hreal : ((s : ℝ) ^ 10) ≤ ((C : ℝ) ^ 10) * ((n : ℝ) ^ 53) := by exact_mod_cast h
  have hrhs0 : (0 : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10) := by positivity
  have hrhs10 : ((C : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10)) ^ (10 : Nat) =
      (C : ℝ) ^ 10 * (n : ℝ) ^ 53 := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((53 : ℝ) / 10)) 10, ← Real.rpow_mul hn0]
    norm_num
  have hle10 : (s : ℝ) ^ (10 : Nat) ≤ ((C : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10)) ^ (10 : Nat) := by
    rw [hrhs10]; exact hreal
  exact le_of_pow_le_pow_left₀ (by decide : (10 : Nat) ≠ 0) hrhs0 hle10

/-- Conversion from `s ^ 10 ≤ C ^ 10 * n ^ 53` to the degree-6 integer bound `s ≤ C * n ^ 6`
(used when instantiating `InMonotoneNCLevel 1`, whose size bound uses natural-number degrees). -/
theorem nat_poly6_of_pow10_le {s C n : Nat} (hn : 1 ≤ n) (h : s ^ 10 ≤ C ^ 10 * n ^ 53) :
    s ≤ C * n ^ 6 := by
  have hn53 : n ^ 53 ≤ n ^ 60 := Nat.pow_le_pow_right hn (by omega)
  have h10 : s ^ 10 ≤ (C * n ^ 6) ^ 10 := by
    calc s ^ 10 ≤ C ^ 10 * n ^ 53 := h
      _ ≤ C ^ 10 * n ^ 60 := Nat.mul_le_mul_left _ hn53
      _ = C ^ 10 * (n ^ 6) ^ 10 := by rw [← pow_mul]
      _ = (C * n ^ 6) ^ 10 := (mul_pow C (n ^ 6) 10).symm
  exact (Nat.pow_le_pow_iff_left (by decide : (10 : Nat) ≠ 0)).mp h10

/-- **Valiant (1984) General Threshold Formula Theorem (`valiant84_threshold_monotone_formula`):**
For every `n ≥ 1` and every threshold `1 ≤ t ≤ n`, there exists a fan-in-2 monotone formula
computing `Th_t^n` on all `2 ^ n` inputs, with depth `≤ 6 * Nat.log 2 n + 32` and leaf size
`O(n^{5.3})` (proved both as an exact integer 10th-power inequality and as a real `rpow` bound). -/
theorem valiant84_threshold_monotone_formula {n t : Nat}
    (hn : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    ∃ φ : MonoFormula n,
      (∀ x : Fin n → Bool, φ.eval x = thresholdFn n t x) ∧
      φ.depth ≤ 6 * Nat.log 2 n + 32 ∧
      φ.leafSize ^ 10 ≤ valiantSizeConst ^ 10 * n ^ 53 ∧
      (φ.leafSize : ℝ) ≤ (valiantSizeConst : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10) := by
  obtain ⟨k₁, k₂, hboost, hm, hdep, hsz10⟩ := valiant_total_params n hn
  have hM : 0 < 16 * n := by omega
  have herr := fun x => thresholdLeafDict_errProb_lt hn ht1 htn hboost hm x
  obtain ⟨φ, heval, hleaf, hdepth⟩ :=
    valiant84_probabilistic_existence hM (thresholdLeafDict n t hn)
      (thresholdLeafDict_atomic n t hn) (thresholdFn n t) herr
  refine ⟨φ, heval, ?_, ?_, ?_⟩
  · rw [hdepth]; exact hdep
  · rw [hleaf]; exact hsz10
  · rw [hleaf]; exact real_rpow_53_10_of_pow10_le hsz10

/-- **Valiant (1984) Short Monotone Majority Formula (`valiant84_short_monotone_majority_formula`):**
For every `n ≥ 1`, there exists a fan-in-2 monotone formula computing `MAJ_n` (`≥ ⌈n / 2⌉` ones)
on all `2 ^ n` inputs of depth `≤ 6 * Nat.log 2 n + 32` and leaf size `O(n^{5.3})`. -/
theorem valiant84_short_monotone_majority_formula {n : Nat} (hn : 1 ≤ n) :
    ∃ φ : MonoFormula n,
      (∀ x : Fin n → Bool, φ.eval x = majorityFn n x) ∧
      φ.depth ≤ 6 * Nat.log 2 n + 32 ∧
      φ.leafSize ^ 10 ≤ valiantSizeConst ^ 10 * n ^ 53 ∧
      (φ.leafSize : ℝ) ≤ (valiantSizeConst : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10) :=
  valiant84_threshold_monotone_formula hn (by omega) (by omega)

/-- **Short Monotone Formula for Strict Majority (`> n / 2`):**
For every `n ≥ 1`, `strictMajorityFn n` (`≥ n / 2 + 1` ones) admits a fan-in-2 monotone formula
of depth `≤ 6 * Nat.log 2 n + 32` and leaf size `O(n^{5.3})`. -/
theorem valiant84_strict_majority_formula {n : Nat} (hn : 1 ≤ n) :
    ∃ φ : MonoFormula n,
      (∀ x : Fin n → Bool, φ.eval x = strictMajorityFn n x) ∧
      φ.depth ≤ 6 * Nat.log 2 n + 32 ∧
      φ.leafSize ^ 10 ≤ valiantSizeConst ^ 10 * n ^ 53 ∧
      (φ.leafSize : ℝ) ≤ (valiantSizeConst : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10) :=
  valiant84_threshold_monotone_formula hn (by omega) (by omega)

/-- **Uniform Extension to All `(n, t)` (Including Boundary Cases `t = 0` and `t > n`):**
For every `n : Nat` and `t : Nat`, `thresholdFn n t` is computed by a monotone formula of
depth `≤ 6 * Nat.log 2 (n + 2) + 32` and leaf size `≤ valiantSizeConst * (n + 2) ^ 6`. -/
theorem valiant84_all_thresholds_monotone_formula (n t : Nat) :
    ∃ φ : MonoFormula n,
      (∀ x : Fin n → Bool, φ.eval x = thresholdFn n t x) ∧
      φ.depth ≤ 6 * Nat.log 2 (n + 2) + 32 ∧
      φ.leafSize ≤ valiantSizeConst * (n + 2) ^ 6 := by
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨.const true, fun x => by simp [MonoFormula.eval, thresholdFn], by simp [MonoFormula.depth], ?_⟩
    simp only [MonoFormula.leafSize, valiantSizeConst]
    have hpow : 1 ≤ (n + 2) ^ 6 := Nat.one_le_pow 6 (n + 2) (by omega)
    nlinarith
  · by_cases htn : t ≤ n
    · have hn : 1 ≤ n := by omega
      have ht1 : 1 ≤ t := by omega
      obtain ⟨φ, hev, hdep, hsz10, _⟩ := valiant84_threshold_monotone_formula hn ht1 htn
      refine ⟨φ, hev, ?_, ?_⟩
      · have hlog : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
        omega
      · have hpoly := nat_poly6_of_pow10_le hn hsz10
        have hpow : n ^ 6 ≤ (n + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
        exact Nat.le_trans hpoly (Nat.mul_le_mul_left _ hpow)
    · refine ⟨.const false, fun x => ?_, by simp [MonoFormula.depth], ?_⟩
      · have hw := hammingWeight_le x
        have hnot : ¬ (t ≤ hammingWeight x) := by omega
        simp [MonoFormula.eval, thresholdFn, hnot]
      · simp only [MonoFormula.leafSize, valiantSizeConst]
        have hpow : 1 ≤ (n + 2) ^ 6 := Nat.one_le_pow 6 (n + 2) (by omega)
        nlinarith

/-! ## Section 2: Formula-to-Circuit Compilation & Monotone `NC¹` (`mNC¹`) Containment -/

/-- State threaded through recursive compilation of a `MonoFormula n` into a `MonoBuilder n`. -/
private structure EmitFormulaResult {n : Nat} (b : MonoBuilder n) (φ : MonoFormula n) where
  builder : MonoBuilder n
  wire : MonoWire n
  len_ge : b.gates.length ≤ builder.gates.length
  len_eq : builder.gates.length = b.gates.length + φ.gateSize
  wire_valid : wire.valid builder.gates.length = true
  pres_eval : ∀ (z : Assignment n) (w : MonoWire n), w.valid b.gates.length = true →
    w.eval z (evalMonoGates z builder.gates []) = w.eval z (evalMonoGates z b.gates [])
  pres_depth : ∀ (w : MonoWire n), w.valid b.gates.length = true →
    wireDepth (evalMonoGateDepths builder.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w
  eval_eq : ∀ z : Assignment n, wire.eval z (evalMonoGates z builder.gates []) = φ.eval z
  depth_eq : wireDepth (evalMonoGateDepths builder.gates []) wire = φ.depth

/-- Emit a binary gate (`and` or `or`) combining two recursively compiled subformulas. -/
private def emitBinaryFormula {n : Nat} (b : MonoBuilder n) (isAnd : Bool)
    (l r : MonoFormula n) (rl : EmitFormulaResult b l) (rr : EmitFormulaResult rl.builder r) :
    EmitFormulaResult b (if isAnd then .and l r else .or l r) :=
  let wl_valid2 : rl.wire.valid rr.builder.gates.length = true :=
    MonoWire.valid_mono rr.len_ge rl.wire_valid
  let g : MonoGate n := if isAnd then .and rl.wire rr.wire else .or rl.wire rr.wire
  have hg : g.valid rr.builder.gates.length = true := by
    cases isAnd <;> simp [g, MonoGate.valid, wl_valid2, rr.wire_valid]
  let emitted := rr.builder.emit g hg
  have hspec := rr.builder.emit_spec g hg
  { builder := emitted.1
    wire := emitted.2
    len_ge := by
      dsimp only [emitted]
      have h1 := rl.len_ge
      have h2 := rr.len_ge
      have h3 := hspec.1
      omega
    len_eq := by
      dsimp only [emitted]
      have h1 := rl.len_eq
      have h2 := rr.len_eq
      have h3 := hspec.1
      cases isAnd <;> simp [MonoFormula.gateSize] <;> omega
    wire_valid := hspec.2.1
    pres_eval := fun z w hw => by
      have hw1 : w.valid rl.builder.gates.length = true := MonoWire.valid_mono rl.len_ge hw
      have hw2 : w.valid rr.builder.gates.length = true := MonoWire.valid_mono rr.len_ge hw1
      rw [hspec.2.2.1 z w hw2, rr.pres_eval z w hw1, rl.pres_eval z w hw]
    pres_depth := fun w hw => by
      have hw1 : w.valid rl.builder.gates.length = true := MonoWire.valid_mono rl.len_ge hw
      have hw2 : w.valid rr.builder.gates.length = true := MonoWire.valid_mono rr.len_ge hw1
      rw [hspec.2.2.2.1 w hw2, rr.pres_depth w hw1, rl.pres_depth w hw]
    eval_eq := fun z => by
      rw [hspec.2.2.2.2.1 z]
      have hwl := rr.pres_eval z rl.wire rl.wire_valid
      cases isAnd <;>
        simp [g, MonoGate.eval, MonoFormula.eval, hwl, rl.eval_eq z, rr.eval_eq z]
    depth_eq := by
      rw [hspec.2.2.2.2.2]
      have hwl := rr.pres_depth rl.wire rl.wire_valid
      cases isAnd <;>
        simp [g, gateDepth, MonoFormula.depth, hwl, rl.depth_eq, rr.depth_eq] }

/-- Recursive compiler emitting any `MonoFormula n` into a `MonoBuilder n`. -/
private def emitMonoFormula {n : Nat} (b : MonoBuilder n) :
    (φ : MonoFormula n) → EmitFormulaResult b φ
  | .var i =>
      { builder := b
        wire := .var i
        len_ge := Nat.le_refl _
        len_eq := by simp [MonoFormula.gateSize]
        wire_valid := rfl
        pres_eval := fun _ _ _ => rfl
        pres_depth := fun _ _ => rfl
        eval_eq := fun _ => rfl
        depth_eq := rfl }
  | .const c =>
      { builder := b
        wire := .const c
        len_ge := Nat.le_refl _
        len_eq := by simp [MonoFormula.gateSize]
        wire_valid := rfl
        pres_eval := fun _ _ _ => rfl
        pres_depth := fun _ _ => rfl
        eval_eq := fun _ => rfl
        depth_eq := rfl }
  | .and l r =>
      let rl := emitMonoFormula b l
      let rr := emitMonoFormula rl.builder r
      emitBinaryFormula b true l r rl rr
  | .or l r =>
      let rl := emitMonoFormula b l
      let rr := emitMonoFormula rl.builder r
      emitBinaryFormula b false l r rl rr

/-- Compile a fan-in-2 monotone formula `φ : MonoFormula n` into a well-formed
`MonotoneCircuit n`. -/
def monoFormulaToCircuit {n : Nat} (φ : MonoFormula n) : MonotoneCircuit n :=
  let res := emitMonoFormula (MonoBuilder.empty n) φ
  res.builder.toCircuit res.wire

/-- Exact semantics, well-formedness, gate-count, and depth preservation of
`monoFormulaToCircuit`. -/
theorem monoFormulaToCircuit_spec {n : Nat} (φ : MonoFormula n) :
    ComputesMonoFn (monoFormulaToCircuit φ) φ.eval ∧
    (monoFormulaToCircuit φ).size = φ.gateSize ∧
    (monoFormulaToCircuit φ).size ≤ φ.leafSize ∧
    circuitDepth (monoFormulaToCircuit φ) = φ.depth := by
  let res := emitMonoFormula (MonoBuilder.empty n) φ
  have hwf : (res.builder.toCircuit res.wire).WellFormed :=
    res.builder.toCircuit_wellFormed res.wire res.wire_valid
  have hsz : (res.builder.toCircuit res.wire).size = φ.gateSize := by
    change res.builder.gates.length = φ.gateSize
    have h := res.len_eq
    simpa [MonoBuilder.empty] using h
  have hsz_le : (res.builder.toCircuit res.wire).size ≤ φ.leafSize := by
    have h1 := φ.gateSize_add_one
    omega
  refine ⟨⟨hwf, fun z => res.eval_eq z⟩, hsz, hsz_le, res.depth_eq⟩

/-- The threshold Boolean function family parameterized by a threshold schedule `t : Nat → Nat`. -/
def thresholdFamily (t : Nat → Nat) : BoolFamily :=
  fun n x => thresholdFn n (t n) x

/-- The majority Boolean function family `MAJ_n` (`≥ ⌈n / 2⌉` ones). -/
def majorityFamily : BoolFamily :=
  thresholdFamily (fun n => (n + 1) / 2)

/-- The strict majority Boolean function family (`> n / 2` ones). -/
def strictMajorityFamily : BoolFamily :=
  thresholdFamily (fun n => n / 2 + 1)

/-- Every threshold family `thresholdFamily t` is monotone. -/
theorem isMonotone_thresholdFamily (t : Nat → Nat) : IsMonotoneFamily (thresholdFamily t) :=
  fun _ _ _ hxy h => thresholdFn_mono hxy h

/-- `majorityFamily` is monotone. -/
theorem isMonotone_majorityFamily : IsMonotoneFamily majorityFamily :=
  isMonotone_thresholdFamily _

/-- **Every Threshold Function Family Lies in Monotone `NC¹` (`valiant84_threshold_monotone_nc1`):**
For every schedule `t : Nat → Nat`, `thresholdFamily t` belongs to `InMonotoneNCLevel 1`.
(Non-uniform / non-constructive via `Classical.choice` from Valiant's probabilistic existence
theorem.) -/
theorem valiant84_threshold_monotone_nc1 (t : Nat → Nat) :
    InMonotoneNCLevel 1 (thresholdFamily t) := by
  classical
  let pick : (n : Nat) → MonoFormula n :=
    fun n => Classical.choose (valiant84_all_thresholds_monotone_formula n (t n))
  have hpick : ∀ n : Nat,
      (∀ x : Fin n → Bool, (pick n).eval x = thresholdFn n (t n) x) ∧
      (pick n).depth ≤ 6 * Nat.log 2 (n + 2) + 32 ∧
      (pick n).leafSize ≤ valiantSizeConst * (n + 2) ^ 6 :=
    fun n => Classical.choose_spec (valiant84_all_thresholds_monotone_formula n (t n))
  refine ⟨valiantSizeConst, 6, 6, 32, fun n => monoFormulaToCircuit (pick n), fun n => ?_⟩
  obtain ⟨hev, hdep, hleaf⟩ := hpick n
  obtain ⟨⟨hwf, hceval⟩, _, hsz_le, hcdep⟩ := monoFormulaToCircuit_spec (pick n)
  refine ⟨⟨hwf, fun z => (hceval z).trans (hev z)⟩, ?_, ?_⟩
  · dsimp only
    have h1 : (monoFormulaToCircuit (pick n)).size ≤ valiantSizeConst * (n + 2) ^ 6 :=
      Nat.le_trans hsz_le hleaf
    omega
  · dsimp only
    simp only [pow_one]
    omega

/-- **Majority Lies in Monotone `NC¹` (`valiant84_majority_monotone_nc1`):**
`InMonotoneNCLevel 1 majorityFamily`. -/
theorem valiant84_majority_monotone_nc1 : InMonotoneNCLevel 1 majorityFamily :=
  valiant84_threshold_monotone_nc1 (fun n => (n + 1) / 2)

/-- **Strict Majority Lies in Monotone `NC¹` (`valiant84_strict_majority_monotone_nc1`):**
`InMonotoneNCLevel 1 strictMajorityFamily`. -/
theorem valiant84_strict_majority_monotone_nc1 : InMonotoneNCLevel 1 strictMajorityFamily :=
  valiant84_threshold_monotone_nc1 (fun n => n / 2 + 1)

/-! ## Section 3: Live `mNC¹` Separation vs `STCONN` & `MAJ_3` Amplification Optimality -/

/-- **Live Monotone `NC¹` Separation (`majority_in_mNC1_stConn_not_in_mNC1`):**
`majorityFamily` (and every threshold family) belongs to `mNC¹`, whereas both directed and
undirected `s-t` connectivity lie strictly outside `mNC¹`. -/
theorem majority_in_mNC1_stConn_not_in_mNC1 :
    IsMonotoneFamily majorityFamily ∧
    InMonotoneNCLevel 1 majorityFamily ∧
    ¬ InMonotoneNCLevel 1 stConnFamily ∧
    ¬ InMonotoneNCLevel 1 undirSTConnFamily :=
  ⟨isMonotone_majorityFamily,
   valiant84_majority_monotone_nc1,
   stConn_not_in_mNC1,
   undirSTConn_not_in_mNC1⟩

/-- Exact integer exponent inequalities proving that 5-leaf `MAJ_3` amplification (slope `3/2`,
branching factor `5`) has Phase-1 exponent `> 39 / 10` and Phase-2 exponent `> 23 / 10`
(total `> 62 / 10 = 6.2`), strictly worse than Valiant's 4-leaf gadget (`< 53 / 10 = 5.3`). -/
theorem valiant_exponent_beats_maj3_exponent :
    4 ^ 10 * 40 ^ 33 ≤ 61 ^ 33 ∧
    3 ^ 39 < 5 ^ 10 * 2 ^ 39 ∧
    2 ^ 23 < 5 ^ 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Amplification Optimality of Valiant's 4-Leaf Gadget over `MAJ_3`:**
Combines (a) `valiantGadget` has `4` leaves vs. the exact `5`-leaf lower bound for every
fan-in-2 monotone formula computing `MAJ_3`, (b) Valiant's fixed-point slope `4 α = 6 - 2√5`
strictly exceeds `MAJ_3`'s slope `3/2`, and (c) the resulting integer exponent gap
(`5.3` vs `> 6.2`). -/
theorem valiant_vs_maj3_amplification_optimality :
    (∀ φ : MonoFormula 3, (∀ x, φ.eval x = majorityFn 3 x) → 5 ≤ φ.leafSize) ∧
    (valiantGadget (.var (0 : Fin 4)) (.var 1) (.var 2) (.var 3)).leafSize = 4 ∧
    (3 : ℝ) / 2 < valiantAmpMult goldenAlpha ∧
    (4 ^ 10 * 40 ^ 33 ≤ 61 ^ 33 ∧ 3 ^ 39 < 5 ^ 10 * 2 ^ 39 ∧ 2 ^ 23 < 5 ^ 10) :=
  ⟨maj3_min_leafSize_ge_five, rfl, valiant_slope_gt_maj3_slope,
   valiant_exponent_beats_maj3_exponent⟩

end PNP.Valiant84
