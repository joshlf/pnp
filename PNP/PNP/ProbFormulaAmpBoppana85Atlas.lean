/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.Bopp85ReadOnceAmpCore
import PNP.Bopp85AmplificationBoundsCore
import PNP.Bopp85OptimalReadOnceLBTheorem
import PNP.BasisFormulaBalancing
import PNP.BatcherMonotoneThresholdProofs
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.AC0ParityLowerBound
import PNP.GrandBarrierSynthesis

/-!
# Probabilistic Boolean Formula Amplification Atlas (Boppana 1985)

This module synthesizes the formalization of Ravi B. Boppana, *Amplification of probabilistic
boolean formulas*, 26th IEEE Symposium on Foundations of Computer Science (FOCS 1985),
pp. 20–29 (`doi:10.1109/sfcs.1985.5`; journal version in *Advances in Computing Research*,
Vol. 5, *Randomness and Computation*, pp. 27–45, JAI Press, 1989), built across
`PNP.Bopp85ReadOnceAmpCore`, `PNP.Bopp85AmplificationBoundsCore`, and
`PNP.Bopp85OptimalReadOnceLBTheorem`, and connects it via five live cross-module bridges.

## Five Live Cross-Module Bridges

1. **Formula Balancing (`PNP.BasisFormulaBalancing`):**
   Embeds monotone labeled formulas `LFormula` into `PNP.FregeTreeAndDepth.BForm` with exact
   semantics, AST size `2 * F.size - 1`, and depth preservation, connects read-once composition
   with `bSubst`, and applies `PNP.SpiraFormulaBalancing.spiraBalance` to obtain log-depth
   balanced `BForm` realizations of arbitrary monotone formulas (including Valiant's
   `O(n^5.3)` monotone formula for `MAJ_n`).
2. **Explicit Monotone Sorting & Threshold Circuits (`PNP.BatcherMonotoneThresholdProofs`):**
   Links strict majority on bitstrings (`majorityWord`) to `Bopp85OptimalReadOnceLBTheorem.majority`,
   proves that the middle wire of Batcher's explicit monotone bitonic sorting network
   `batcherBitonicSort` computes `majorityWord` on `2^r` inputs using `O(n log² n)` comparators
   and depth `O(log² n)`, embeds `LFormula` into `PNP.MonotoneSequentMLK.MonoForm`, and
   contrasts explicit `O(n log² n)` monotone DAG circuits (Batcher) and `n^{O(log n)}` monotone
   formulas (`divConqTH`) against Valiant's probabilistic `O(n^5.3)` log-depth monotone formulas.
3. **Threshold Circuits (`PNP.ThresholdAndNaturalProofsFrontier`):**
   Constructs an explicit depth-1, `(n + 1)`-gate `TC0Circuit` (`majorityTC0Circuit`) proving
   `majorityWord_in_TC0 : InTC0 majorityWord`, placing strict majority simultaneously in
   monotone `NC¹` (via Valiant's read-once amplification) and depth-1 `TC⁰`.
4. **Constant-Depth Lower Bounds (`PNP.AC0ParityLowerBound`):**
   Constructs an explicit constant-depth `AC0Circuit` reduction from `parityWord` to
   `majorityWord` (`parityFromMajCircuit`, depth `d + 2`, polynomial size), deducing
   unconditionally from `AC0ParityLowerBound.parity_not_in_AC0` that
   `majorityWord_not_in_AC0_3 : ¬ InAC0_3 majorityWord` (`MAJ_n ∉ AC⁰[3]`, hence `∉ AC⁰`),
   yielding the unconditional separation `MAJ_n ∈ mNC¹ ∩ TC⁰ \ AC⁰[3]`.
5. **Grand Barrier Atlas (`PNP.GrandBarrierSynthesis`):**
   Integrates Boppana's read-once tail (`Ω(n²)`) and central (`Ω(n³)`) lower bounds, Valiant's
   matching `O(n^5.3)` monotone `MAJ_n` upper bound, `MAJ_n ∈ mNC¹ ∩ TC⁰ \ AC⁰[3]`, Batcher's
   monotone sorting contrast, and `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`
   into the master theorem `bopp85_probabilistic_formula_amplification_atlas`.

## Prior Art and Honest Scope Notes

- **Prior formalization credit:** Read-once monotone formula definitions were previously
  mechanized in `open-goat/pequalnp-proofs` (`Defs/ReadOnceFormula.lean`). The development
  here builds independent definitions tailored to the real-analytic amplification inequalities,
  Valiant's random-leaf derandomization, and the `PNP` circuit-complexity bridges.
- **Literature lineage:** The probabilistic amplification method originates with Moore and
  Shannon (1956) and Leslie Valiant, *Short monotone formulae for the majority function*,
  *J. Algorithms* 5(3):363–366, 1984 (`doi:10.1016/0196-6774(84)90016-6`). Boppana (1985)
  proved matching lower bounds for read-once amplification, and Moshe Dubiner and Uri Zwick,
  *Amplification by read-once formulas*, FOCS 1992 (`doi:10.1109/sfcs.1992.267766`; journal
  version *SIAM J. Comput.* 26(1):15–38, 1997) analyzed sharper read-once amplification
  exponents and optimal threshold amplification behavior.
- **Exponent gap caveat (`n³` vs. `n^{3.27}`):** The central lower bound formalized in
  `PNP.Bopp85AmplificationBoundsCore` and `PNP.Bopp85OptimalReadOnceLBTheorem` uses the
  symmetric weight `(f (1 - f))^(2/3)` to prove the exact cubic derivative bound and an
  unconditional `Ω(δ⁻³)` / `Ω(n³)` central lower bound (strictly beating Moore–Shannon's
  `Ω(δ⁻²)` `arcsin` bound). Boppana (1985)'s full asymmetric-exponent sharpening closing the
  gap from exponent `3` up to Valiant's `log 4 / log (4 (1 - τ)) ≈ 3.27` is not formalized
  here, so the gap between `Ω(n³)` and `O(n^{3.27})` remains explicitly recorded.
-/

set_option autoImplicit false

namespace PNP.ProbFormulaAmpBoppana85Atlas

open PNP.Bopp85ReadOnceAmpCore
open PNP.Bopp85AmplificationBoundsCore
open PNP.Bopp85OptimalReadOnceLBTheorem
open PNP.BasisFormulaBalancing
open PNP.BatcherMonotoneThreshold
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.AC0ParityLowerBound
open PNP.FregeTreeAndDepth (BForm)
open PNP.SpiraFormulaBalancing (spiraBalance bEval_spiraBalance bDepth_spiraBalance_le
  bSize_spiraBalance_le)
open PNP.MonotoneSequentMLK (MonoForm)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)

/-! ## Section 1: Bridge to `PNP.BasisFormulaBalancing` (`BForm`, `bSubst`, `spiraBalance`) -/

/-- Translate a monotone formula over `Nat` variables into `PNP.FregeTreeAndDepth.BForm`. -/
def lFormulaToBForm : LFormula Nat → BForm
  | .leaf v => .var v
  | .and f g => .and (lFormulaToBForm f) (lFormulaToBForm g)
  | .or f g => .or (lFormulaToBForm f) (lFormulaToBForm g)

/-- Translate a monotone formula over `Fin n` variables into `BForm`. -/
def lFormulaFinToBForm {n : Nat} (F : LFormula (Fin n)) : BForm :=
  lFormulaToBForm (F.map Fin.val)

/-- Translating to `BForm` preserves exact Boolean evaluation. -/
theorem bEval_lFormulaToBForm (ρ : Nat → Bool) :
    ∀ F : LFormula Nat, (lFormulaToBForm F).bEval ρ = F.eval ρ
  | .leaf _ => rfl
  | .and f g => by
      simp only [lFormulaToBForm, BForm.bEval, LFormula.eval,
        bEval_lFormulaToBForm ρ f, bEval_lFormulaToBForm ρ g]
  | .or f g => by
      simp only [lFormulaToBForm, BForm.bEval, LFormula.eval,
        bEval_lFormulaToBForm ρ f, bEval_lFormulaToBForm ρ g]

/-- Translating a `Fin n`-labeled formula to `BForm` preserves evaluation on extended
assignments. -/
theorem bEval_lFormulaFinToBForm {n : Nat} (ρ : Nat → Bool) (F : LFormula (Fin n)) :
    (lFormulaFinToBForm F).bEval ρ = F.eval (fun i => ρ i.val) := by
  rw [lFormulaFinToBForm, bEval_lFormulaToBForm, LFormula.eval_map]

/-- Exact AST node count of `lFormulaToBForm F`: every binary tree with `s` leaves has
`2 * s - 1` nodes (`bSize + 1 = 2 * size`). -/
theorem bSize_lFormulaToBForm_add_one :
    ∀ F : LFormula Nat, (lFormulaToBForm F).bSize + 1 = 2 * F.size
  | .leaf _ => rfl
  | .and f g => by
      have hf := bSize_lFormulaToBForm_add_one f
      have hg := bSize_lFormulaToBForm_add_one g
      simp only [lFormulaToBForm, BForm.bSize, LFormula.size]
      omega
  | .or f g => by
      have hf := bSize_lFormulaToBForm_add_one f
      have hg := bSize_lFormulaToBForm_add_one g
      simp only [lFormulaToBForm, BForm.bSize, LFormula.size]
      omega

/-- AST size upper bound `(lFormulaToBForm F).bSize ≤ 2 * F.size`. -/
theorem bSize_lFormulaToBForm_le (F : LFormula Nat) :
    (lFormulaToBForm F).bSize ≤ 2 * F.size := by
  have h := bSize_lFormulaToBForm_add_one F
  omega

/-- Exact depth preservation `(lFormulaToBForm F).bDepth = F.depth`. -/
theorem bDepth_lFormulaToBForm :
    ∀ F : LFormula Nat, (lFormulaToBForm F).bDepth = F.depth
  | .leaf _ => rfl
  | .and f g => by
      simp only [lFormulaToBForm, BForm.bDepth, LFormula.depth,
        bDepth_lFormulaToBForm f, bDepth_lFormulaToBForm g]
  | .or f g => by
      simp only [lFormulaToBForm, BForm.bDepth, LFormula.depth,
        bDepth_lFormulaToBForm f, bDepth_lFormulaToBForm g]

/-- **Spira–BasisFormulaBalancing bridge:** any monotone formula `F` compiles to a balanced
`BForm` via `spiraBalance` with identical Boolean semantics, depth
`≤ 6 * Nat.log2 (2 * F.size + 2) + 4`, and polynomial size `≤ 6 * (2 * F.size + 1) ^ 4`. -/
theorem bopp85_monotone_formula_spira_balanced (F : LFormula Nat) :
    let B := spiraBalance (lFormulaToBForm F)
    (∀ ρ : Nat → Bool, B.bEval ρ = F.eval ρ) ∧
    B.bDepth ≤ 6 * Nat.log2 (2 * F.size + 2) + 4 ∧
    B.bSize ≤ 6 * (2 * F.size + 1) ^ 4 := by
  dsimp only
  have hsz := bSize_lFormulaToBForm_le F
  refine ⟨fun ρ => ?_, ?_, ?_⟩
  · rw [bEval_spiraBalance, bEval_lFormulaToBForm]
  · have hd := bDepth_spiraBalance_le (lFormulaToBForm F)
    have hlog := nat_log2_mono (by omega : (lFormulaToBForm F).bSize + 2 ≤ 2 * F.size + 2)
    omega
  · have hs := bSize_spiraBalance_le (lFormulaToBForm F)
    have hpow : ((lFormulaToBForm F).bSize + 1) ^ 4 ≤ (2 * F.size + 1) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    exact le_trans hs (Nat.mul_le_mul_left 6 hpow)

/-- Syntactic substitution of a `BForm` family into a monotone formula via `bSubst` satisfies
the exact size and depth bounds of `PNP.BasisFormulaBalancing`. -/
theorem bopp85_bSubst_lFormula_bounds (F : LFormula Nat) (τ : Nat → BForm) (M D : Nat)
    (hM : ∀ v, (τ v).bSize ≤ M) (hD : ∀ v, (τ v).bDepth ≤ D) :
    (bSubst τ (lFormulaToBForm F)).bSize ≤ (2 * F.size) * M ∧
    (bSubst τ (lFormulaToBForm F)).bDepth ≤ F.depth + D := by
  refine ⟨?_, ?_⟩
  · exact le_trans (bSize_bSubst_le τ M hM (lFormulaToBForm F))
      (Nat.mul_le_mul_right M (bSize_lFormulaToBForm_le F))
  · rw [← bDepth_lFormulaToBForm F]
    exact bDepth_bSubst_le τ D hD (lFormulaToBForm F)

/-- **Valiant majority formula in `BForm`:** for every `n ≥ 2`, there is a `BForm` computing
strict majority on `n` bits whose AST size is at most `2 * 1024 * (12 n)^α * n²` and whose
depth is already logarithmic (`2 ^ B.bDepth ≤ 1024 * (12 n)^α * n²`), with a Spira-balanced
companion of identical semantics. -/
theorem bopp85_valiant_majority_bForm_bridge (n : Nat) (hn : 2 ≤ n) :
    ∃ B : BForm,
      (B.bSize : ℝ) ≤ 2048 * (12 * (n : ℝ)) ^ valiantExponent * (n : ℝ) ^ 2 ∧
      (2 : ℝ) ^ B.bDepth ≤ 1024 * (12 * (n : ℝ)) ^ valiantExponent * (n : ℝ) ^ 2 ∧
      (∀ ρ : Nat → Bool, B.bEval ρ = majority (fun i : Fin n => ρ i.val)) ∧
      (∀ ρ : Nat → Bool, (spiraBalance B).bEval ρ = majority (fun i : Fin n => ρ i.val)) := by
  obtain ⟨F, hsz, hdep, hev⟩ := valiant_majority_formula_exists n hn
  refine ⟨lFormulaFinToBForm F, ?_, ?_, ?_, ?_⟩
  · have h1 : ((lFormulaFinToBForm F).bSize : ℝ) ≤ 2 * (F.size : ℝ) := by
      have hle := bSize_lFormulaToBForm_le (F.map Fin.val)
      rw [LFormula.size_map] at hle
      exact_mod_cast hle
    linarith
  · have h1 : (lFormulaFinToBForm F).bDepth = F.depth := by
      rw [lFormulaFinToBForm, bDepth_lFormulaToBForm, LFormula.depth_map]
    rw [h1]
    exact hdep
  · intro ρ
    rw [bEval_lFormulaFinToBForm, hev]
  · intro ρ
    rw [bEval_spiraBalance, bEval_lFormulaFinToBForm, hev]

/-! ## Section 2: Bridge to `PNP.BatcherMonotoneThresholdProofs` (Explicit vs. Probabilistic) -/

/-- Strict majority on arbitrary bitstrings: `true` iff strictly more than half of the bits
in `xs` are `true`. -/
def majorityWord (xs : List Bool) : Bool :=
  decide (xs.length < 2 * countTrue xs)

/-- `countTrue (List.ofFn x)` agrees with `hammingWeight x`. -/
theorem countTrue_ofFn_eq_hammingWeight :
    ∀ {n : Nat} (x : Fin n → Bool), countTrue (List.ofFn x) = hammingWeight x
  | 0, x => by
      simp [countTrue, hammingWeight]
  | n + 1, x => by
      rw [List.ofFn_succ, countTrue, countTrue_ofFn_eq_hammingWeight (fun i : Fin n => x i.succ)]
      unfold hammingWeight
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

/-- `majorityWord (List.ofFn x)` agrees identically with `majority x`. -/
theorem majorityWord_ofFn_eq_majority {n : Nat} (x : Fin n → Bool) :
    majorityWord (List.ofFn x) = majority x := by
  simp only [majorityWord, majority, List.length_ofFn, countTrue_ofFn_eq_hammingWeight]

/-- For any word `xs` of length `n`, `majorityWord xs` agrees with `majority` on its
coordinate lookup function. -/
theorem majorityWord_eq_majority_lookup {n : Nat} {xs : List Bool} (hlen : xs.length = n) :
    majorityWord xs = majority (fun i : Fin n => OracleCircuit.lookup xs i.val) := by
  have hof : List.ofFn (fun i : Fin n => OracleCircuit.lookup xs i.val) = xs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, OracleCircuit.lookup, List.getElem?_eq_getElem hi2,
        Option.getD_some]
  rw [← majorityWord_ofFn_eq_majority, hof]

/-- **Batcher monotone sorting computes `majorityWord` explicitly:** on any `2^r`-bit word
(`r ≥ 1`), output wire `2^(r - 1)` of `batcherBitonicSort r xs` equals `majorityWord xs`,
using at most `r * (r + 1) * 2^r` monotone comparators and depth `r * (r + 1) / 2`. -/
theorem batcherSort_majority_exact {r : Nat} (hr : 1 ≤ r) {xs : List Bool}
    (hlen : xs.length = 2 ^ r) :
    (batcherBitonicSort r xs).getD (2 ^ (r - 1)) false = majorityWord xs ∧
    batcherSortComparators r ≤ r * (r + 1) * 2 ^ r ∧
    batcherSortDepth r = r * (r + 1) / 2 := by
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have hpow : 2 ^ r = 2 ^ ((r - 1) + 1) := by congr 1; omega
    rw [hpow, Nat.pow_succ]; omega
  have hk : 2 ^ (r - 1) < 2 ^ r := by
    have hpos : 0 < 2 ^ (r - 1) := Nat.pow_pos (by decide)
    omega
  refine ⟨?_, batcherSortComparators_le r, rfl⟩
  have hiff := batcherSort_out_iff_card_ge hlen hk
  apply Bool.eq_iff_iff.mpr
  rw [hiff, majorityWord, decide_eq_true_eq, hlen, h2r]
  omega

/-- Translate a monotone formula over `Nat` variables into `PNP.MonotoneSequentMLK.MonoForm`. -/
def lFormulaToMonoForm : LFormula Nat → MonoForm
  | .leaf v => .var v
  | .and f g => .and (lFormulaToMonoForm f) (lFormulaToMonoForm g)
  | .or f g => .or (lFormulaToMonoForm f) (lFormulaToMonoForm g)

/-- Translating to `MonoForm` preserves exact Boolean evaluation. -/
theorem eval_lFormulaToMonoForm (α : Nat → Bool) :
    ∀ F : LFormula Nat, (lFormulaToMonoForm F).eval α = F.eval α
  | .leaf _ => rfl
  | .and f g => by
      simp only [lFormulaToMonoForm, MonoForm.eval, LFormula.eval,
        eval_lFormulaToMonoForm α f, eval_lFormulaToMonoForm α g]
  | .or f g => by
      simp only [lFormulaToMonoForm, MonoForm.eval, LFormula.eval,
        eval_lFormulaToMonoForm α f, eval_lFormulaToMonoForm α g]

/-- Exact AST size relation `(lFormulaToMonoForm F).size + 1 = 2 * F.size`. -/
theorem size_lFormulaToMonoForm_add_one :
    ∀ F : LFormula Nat, (lFormulaToMonoForm F).size + 1 = 2 * F.size
  | .leaf _ => rfl
  | .and f g => by
      have hf := size_lFormulaToMonoForm_add_one f
      have hg := size_lFormulaToMonoForm_add_one g
      simp only [lFormulaToMonoForm, MonoForm.size, LFormula.size]
      omega
  | .or f g => by
      have hf := size_lFormulaToMonoForm_add_one f
      have hg := size_lFormulaToMonoForm_add_one g
      simp only [lFormulaToMonoForm, MonoForm.size, LFormula.size]
      omega

/-- Exact depth preservation `(lFormulaToMonoForm F).depth = F.depth`. -/
theorem depth_lFormulaToMonoForm :
    ∀ F : LFormula Nat, (lFormulaToMonoForm F).depth = F.depth
  | .leaf _ => rfl
  | .and f g => by
      simp only [lFormulaToMonoForm, MonoForm.depth, LFormula.depth,
        depth_lFormulaToMonoForm f, depth_lFormulaToMonoForm g]
  | .or f g => by
      simp only [lFormulaToMonoForm, MonoForm.depth, LFormula.depth,
        depth_lFormulaToMonoForm f, depth_lFormulaToMonoForm g]

/-- **Explicit Batcher vs. Probabilistic Valiant & Boppana contrast:** for every power of two
`n = 2^r` (`r ≥ 1`):
1. Batcher's explicit monotone sorting network computes `majorityWord` with at most
   `r * (r + 1) * n` monotone comparators (`O(n log² n)`) and depth `r * (r + 1) / 2`;
2. `divConqTH` gives an explicit `MonoForm` of quasi-polynomial size `≤ (2^(r+2))^(r+1)`
   computing `TH_{n/2 + 1}`;
3. Valiant's probabilistic read-once construction gives a `MonoForm` of polynomial size
   `≤ 2 * 21233664 * n^5.3` and depth `O(log n)` computing `majority` on all `n`-bit inputs. -/
theorem bopp85_batcher_vs_valiant_majority_contrast (r : Nat) (hr : 1 ≤ r) :
    let n := 2 ^ r
    (∀ xs : List Bool, xs.length = n →
      (batcherBitonicSort r xs).getD (2 ^ (r - 1)) false = majorityWord xs) ∧
    batcherSortComparators r ≤ r * (r + 1) * n ∧
    (divConqTH n r 0 (2 ^ (r - 1) + 1)).size ≤ (2 ^ (r + 2)) ^ (r + 1) ∧
    (∃ M : MonoForm,
      (M.size : ℝ) ≤ 42467328 * (n : ℝ) ^ (5.3 : ℝ) ∧
      ∀ α : Nat → Bool, M.eval α = majority (fun i : Fin n => α i.val)) := by
  dsimp only
  have hn1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  refine ⟨fun xs hlen => (batcherSort_majority_exact hr hlen).1,
    batcherSortComparators_le r,
    size_divConqTHOf_le (inputLeaf (2 ^ r)) (fun i => (inputLeaf_size_maxVar (2 ^ r) i).1) r 0 _,
    ?_⟩
  obtain ⟨F, hsz, hev⟩ := bopp85_valiant_majority_n53 (2 ^ r) hn1
  refine ⟨lFormulaToMonoForm (F.map Fin.val), ?_, ?_⟩
  · have h1 : ((lFormulaToMonoForm (F.map Fin.val)).size : ℝ) ≤ 2 * (F.size : ℝ) := by
      have h2 := size_lFormulaToMonoForm_add_one (F.map Fin.val)
      rw [LFormula.size_map] at h2
      have h3 : (lFormulaToMonoForm (F.map Fin.val)).size ≤ 2 * F.size := by omega
      exact_mod_cast h3
    linarith
  · intro α
    rw [eval_lFormulaToMonoForm, LFormula.eval_map, hev]

/-! ## Section 3: Bridge to `PNP.ThresholdAndNaturalProofsFrontier` (`MAJ_n ∈ mNC¹ ∩ TC⁰`) -/

/-- Explicit depth-1, `(n + 1)`-gate `TC0Circuit` computing `majorityWord` on `n`-bit words:
`n` input gates followed by a single `.maj (List.range n)` gate. -/
def majorityTC0Circuit (n : Nat) : TC0Circuit :=
  { varCount := n
    gates := (List.range n).map TC0GateOp.input ++ [TC0GateOp.maj (List.range n)]
    output := n }

private theorem tc0EvalGates_inputs_local (x : List Bool) (n : Nat) :
    tc0EvalGates x ((List.range n).map TC0GateOp.input) [] =
      (List.range n).map (OracleCircuit.lookup x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0EvalGates,
        List.foldl_append]
      change tc0EvalGates x [TC0GateOp.input n]
        (tc0EvalGates x ((List.range n).map TC0GateOp.input) []) = _
      rw [ih, List.map_append]
      rfl

private theorem tc0Depths_inputs_local (n : Nat) :
    tc0Depths ((List.range n).map TC0GateOp.input) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0Depths,
        List.foldl_append]
      change ([TC0GateOp.input n]).foldl (fun ds g => ds ++ [tc0GateDepth ds g])
        (tc0Depths ((List.range n).map TC0GateOp.input)) = _
      rw [ih, List.foldl_cons, List.foldl_nil, tc0GateDepth, List.replicate_succ']

private theorem foldl_max_zero_replicate (n : Nat) :
    (List.replicate n 0).foldl max 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem foldl_max_getD_replicate (srcs : List Nat) (n : Nat) :
    srcs.foldl (fun acc s => max acc ((List.replicate n 0).getD s 0)) 0 = 0 := by
  have hget : ∀ s, (List.replicate n 0).getD s 0 = 0 := by
    intro s
    by_cases hs : s < n
    · simp [List.getD_eq_getElem?_getD, hs]
    · have hlen : (List.replicate n 0).length ≤ s := by simp; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
  have haux : ∀ (l : List Nat), l.foldl (fun acc s => max acc ((List.replicate n 0).getD s 0)) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih => simp only [List.foldl_cons, hget a, max_self]; exact ih
  exact haux srcs

/-- `majorityTC0Circuit n` is well-formed for every `n`. -/
theorem majorityTC0Circuit_wellFormed (n : Nat) : (majorityTC0Circuit n).WellFormed := by
  unfold TC0Circuit.WellFormed majorityTC0Circuit
  dsimp only
  refine ⟨by simp, ?_⟩
  intro ⟨i, hi⟩
  have hi' : i < n + 1 := by simpa using hi
  by_cases hin : i < n
  · have hlen : i < ((List.range n).map TC0GateOp.input).length := by simp [hin]
    rw [List.getElem_append_left hlen]
    simp [TC0GateOp.valid, hin]
  · have hlen : ((List.range n).map TC0GateOp.input).length ≤ i := by simp; omega
    rw [List.getElem_append_right hlen]
    have hsub : i - ((List.range n).map TC0GateOp.input).length = 0 := by simp; omega
    simp only [hsub, List.getElem_cons_zero, TC0GateOp.valid,
      List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro s hs
    omega

/-- `majorityTC0Circuit n` has exact threshold depth `1`. -/
theorem majorityTC0Circuit_depth (n : Nat) : (majorityTC0Circuit n).depth = 1 := by
  unfold TC0Circuit.depth majorityTC0Circuit
  rw [tc0Depths, List.foldl_append]
  have h1 : ((List.range n).map TC0GateOp.input).foldl (fun ds g => ds ++ [tc0GateDepth ds g]) [] =
      List.replicate n 0 := tc0Depths_inputs_local n
  rw [h1, List.foldl_cons, List.foldl_nil, tc0GateDepth, foldl_max_getD_replicate,
    List.foldl_append, foldl_max_zero_replicate]
  rfl

/-- `majorityTC0Circuit n` has `n + 1` gates. -/
theorem majorityTC0Circuit_size (n : Nat) : (majorityTC0Circuit n).gates.length = n + 1 := by
  simp [majorityTC0Circuit]

/-- `majorityTC0Circuit n` uses zero `LTF` weight (`maxAbsWeight = 0`). -/
theorem majorityTC0Circuit_maxAbsWeight (n : Nat) : (majorityTC0Circuit n).maxAbsWeight = 0 := by
  unfold TC0Circuit.maxAbsWeight majorityTC0Circuit
  dsimp only
  rw [List.foldl_append, List.foldl_map]
  have h1 : ∀ l : List Nat, l.foldl (fun acc _ => acc) (0 : Nat) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  dsimp only
  rw [h1 (List.range n)]
  rfl

private theorem filter_lookup_range_length (x : List Bool) :
    ((List.range x.length).filter (OracleCircuit.lookup x)).length = countTrue x := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
      have hmap : List.range (bs.length + 1) = 0 :: (List.range bs.length).map (· + 1) := by
        rw [List.range_succ_eq_map]
      rw [List.length_cons, hmap, List.filter_cons]
      have h0 : OracleCircuit.lookup (b :: bs) 0 = b := rfl
      have hshift : ((List.range bs.length).map (· + 1)).filter (OracleCircuit.lookup (b :: bs)) =
          ((List.range bs.length).filter (OracleCircuit.lookup bs)).map (· + 1) := by
        rw [List.filter_map]
        congr 1
      rw [h0, hshift, countTrue]
      cases b <;> simp [ih, Nat.add_comm]

/-- `majorityTC0Circuit n` computes `majorityWord` identically on all `n`-bit words. -/
theorem majorityTC0Circuit_eval (n : Nat) {x : List Bool} (hx : x ∈ wordsOfLen n) :
    (majorityTC0Circuit n).eval x = majorityWord x := by
  have hlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
  unfold TC0Circuit.eval majorityTC0Circuit
  rw [tc0EvalGates, List.foldl_append]
  have hinp : ((List.range n).map TC0GateOp.input).foldl (fun acc g => acc ++ [g.eval x acc]) [] =
      (List.range n).map (OracleCircuit.lookup x) := tc0EvalGates_inputs_local x n
  rw [hinp, List.foldl_cons, List.foldl_nil]
  have hprev : (List.range n).map (OracleCircuit.lookup x) = x := by
    rw [← hlen]; exact OracleCircuit.lookup_range x
  rw [hprev]
  have hlook : OracleCircuit.lookup (x ++ [TC0GateOp.eval x x (TC0GateOp.maj (List.range n))]) n =
      TC0GateOp.eval x x (TC0GateOp.maj (List.range n)) := by
    unfold OracleCircuit.lookup
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  rw [hlook, TC0GateOp.eval, List.length_range, ← hlen, filter_lookup_range_length, majorityWord]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- **`MAJ_n ∈ TC⁰`:** strict majority is decided by depth-1, `(n + 1)`-gate `TC0Circuit`s. -/
theorem majorityWord_in_TC0 : InTC0 majorityWord := by
  refine ⟨1, 1, 1, majorityTC0Circuit, majorityTC0Circuit_wellFormed, fun _ => rfl,
    fun n => by rw [majorityTC0Circuit_depth],
    fun n => by rw [majorityTC0Circuit_size, Nat.pow_one]; omega,
    fun n => by rw [majorityTC0Circuit_maxAbsWeight]; omega,
    fun n x hx => majorityTC0Circuit_eval n hx⟩

/-- **`MAJ_n ∈ mNC¹ ∩ TC⁰`:** strict majority lies in depth-1 `TC⁰`, admits Valiant's
`O(n^5.3)`-leaf `O(log n)`-depth monotone formulas (`mNC¹`), and coexists in `TC⁰` with
`parityWord`. -/
theorem bopp85_majority_in_mNC1_and_TC0 :
    InTC0 majorityWord ∧
    InTC0 parityWord ∧
    (∀ n : Nat, 2 ≤ n →
      ∃ F : LFormula (Fin n),
        (F.size : ℝ) ≤ 1024 * (12 * (n : ℝ)) ^ valiantExponent * (n : ℝ) ^ 2 ∧
        (2 : ℝ) ^ F.depth ≤ 1024 * (12 * (n : ℝ)) ^ valiantExponent * (n : ℝ) ^ 2 ∧
        ∀ x : Fin n → Bool, F.eval x = majority x) :=
  ⟨majorityWord_in_TC0, parity_in_TC0, fun n hn => valiant_majority_formula_exists n hn⟩

/-! ## Section 4: Bridge to `PNP.AC0ParityLowerBound` (`MAJ_n ∉ AC⁰[3]`, hence `MAJ_n ∉ AC⁰`) -/

private theorem countTrue_le_length : ∀ xs : List Bool, countTrue xs ≤ xs.length
  | [] => Nat.le_refl 0
  | b :: bs => by
      have ih := countTrue_le_length bs
      simp only [countTrue, List.length_cons]
      cases b <;> simp <;> omega

private theorem countTrue_replicate_true (m : Nat) :
    countTrue (List.replicate m true) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, countTrue, ih]; omega

private theorem countTrue_replicate_false (m : Nat) :
    countTrue (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, countTrue, ih]

private theorem parityWord_eq_decide_countTrue_mod :
    ∀ xs : List Bool, parityWord xs = decide (countTrue xs % 2 = 1)
  | [] => rfl
  | b :: bs => by
      rw [parityWord_cons, parityWord_eq_decide_countTrue_mod bs, countTrue]
      cases b
      · simp
      · simp only [ite_true, Bool.true_xor]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        omega

/-- Padded `2 * n`-bit word encoding threshold `t + 1` on an `n`-bit word `x`:
`x` followed by `n - t` copies of `true` and `t` copies of `false`. -/
def thresholdPadWord (n t : Nat) (x : List Bool) : List Bool :=
  x ++ List.replicate (n - t) true ++ List.replicate t false

private theorem thresholdPadWord_length {n t : Nat} {x : List Bool} (hx : x.length = n) (ht : t ≤ n) :
    (thresholdPadWord n t x).length = 2 * n := by
  simp only [thresholdPadWord, List.length_append, List.length_replicate, hx]
  omega

private theorem majorityWord_thresholdPadWord {n t : Nat} {x : List Bool} (hx : x.length = n)
    (ht : t < n) :
    majorityWord (thresholdPadWord n t x) = decide (t + 1 ≤ countTrue x) := by
  unfold majorityWord
  rw [thresholdPadWord_length hx (Nat.le_of_lt ht)]
  simp only [thresholdPadWord, countTrue_append, countTrue_replicate_true,
    countTrue_replicate_false, Nat.add_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem lookup_thresholdPadWord {n t : Nat} {x : List Bool} (hx : x.length = n)
    (idx : Nat) :
    OracleCircuit.lookup (thresholdPadWord n t x) idx =
      if idx < n then OracleCircuit.lookup x idx
      else if idx < n + (n - t) then true
      else false := by
  unfold OracleCircuit.lookup thresholdPadWord
  by_cases h1 : idx < n
  · simp only [h1, ite_true]
    have h1' : idx < (x ++ List.replicate (n - t) true).length := by
      simp [List.length_append, hx]; omega
    rw [List.getElem?_append_left h1', List.getElem?_append_left (by omega)]
  · simp only [h1, ite_false]
    by_cases h2 : idx < n + (n - t)
    · simp only [h2, ite_true]
      have h2' : idx < (x ++ List.replicate (n - t) true).length := by
        simp [List.length_append, hx]; omega
      rw [List.getElem?_append_left h2', List.getElem?_append_right (by omega), hx,
        List.getElem?_replicate]
      simp [show idx - n < n - t by omega]
    · simp only [h2, ite_false]
      have hlen1 : (x ++ List.replicate (n - t) true).length = n + (n - t) := by
        simp [List.length_append, hx]
      rw [List.getElem?_append_right (by omega), hlen1, List.getElem?_replicate]
      by_cases h3 : idx - (n + (n - t)) < t
      · simp [h3]
      · simp [h3]

/-- Relocate a single `AC0GateOp` of a `2 * n`-input circuit to wire offset `off`, specializing
padded inputs `≥ n` to constants for threshold `t + 1`. -/
def relocateMajGate (n t off : Nat) : AC0GateOp → AC0GateOp
  | .const b => .const b
  | .input idx =>
      if idx < n then .input idx
      else if idx < n + (n - t) then .const true
      else .const false
  | .neg s => .neg (off + s)
  | .andGate srcs => .andGate (srcs.map (off + ·))
  | .orGate srcs => .orGate (srcs.map (off + ·))
  | .mod3 srcs => .mod3 (srcs.map (off + ·))

private theorem ac0EvalGates_length_local (x : List Bool) :
    ∀ (gs : List AC0GateOp) (prev : List Bool),
      (ac0EvalGates x gs prev).length = prev.length + gs.length
  | [], prev => by simp [ac0EvalGates]
  | g :: gs, prev => by
      simp only [ac0EvalGates, List.foldl_cons] at *
      change (ac0EvalGates x gs (prev ++ [g.eval x prev])).length = prev.length + (g :: gs).length
      rw [ac0EvalGates_length_local x gs (prev ++ [g.eval x prev]),
        List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem lookup_append_right_shift (a b : List Bool) (s : Nat) :
    OracleCircuit.lookup (a ++ b) (a.length + s) = OracleCircuit.lookup b s := by
  unfold OracleCircuit.lookup
  rw [List.getElem?_append_right (Nat.le_add_right a.length s), Nat.add_sub_cancel_left]

private theorem eval_relocateMajGate {n t : Nat} {x : List Bool} (hx : x.length = n)
    (prev acc : List Bool) (g : AC0GateOp) :
    (relocateMajGate n t prev.length g).eval x (prev ++ acc) =
      g.eval (thresholdPadWord n t x) acc := by
  cases g with
  | const b => rfl
  | input idx =>
      simp only [relocateMajGate, AC0GateOp.eval]
      rw [lookup_thresholdPadWord hx idx]
      split_ifs <;> rfl
  | neg s =>
      simp only [relocateMajGate, AC0GateOp.eval, lookup_append_right_shift]
  | andGate srcs =>
      simp only [relocateMajGate, AC0GateOp.eval, List.all_map]
      congr 1
      funext s
      exact lookup_append_right_shift prev acc s
  | orGate srcs =>
      simp only [relocateMajGate, AC0GateOp.eval, List.any_map]
      congr 1
      funext s
      exact lookup_append_right_shift prev acc s
  | mod3 srcs =>
      simp only [relocateMajGate, AC0GateOp.eval]
      have hfilt : (srcs.map (prev.length + ·)).filter (OracleCircuit.lookup (prev ++ acc)) =
          (srcs.filter (OracleCircuit.lookup acc)).map (prev.length + ·) := by
        rw [List.filter_map]
        congr 1
        congr 1
        funext s
        exact lookup_append_right_shift prev acc s
      rw [hfilt, List.length_map]

private theorem ac0EvalGates_relocate {n t : Nat} {x : List Bool} (hx : x.length = n)
    (prev : List Bool) :
    ∀ (gs : List AC0GateOp) (acc : List Bool),
      ac0EvalGates x (gs.map (relocateMajGate n t prev.length)) (prev ++ acc) =
        prev ++ ac0EvalGates (thresholdPadWord n t x) gs acc
  | [], acc => rfl
  | g :: gs, acc => by
      simp only [List.map_cons, ac0EvalGates, List.foldl_cons]
      rw [eval_relocateMajGate hx prev acc g, List.append_assoc]
      exact ac0EvalGates_relocate hx prev gs (acc ++ [g.eval (thresholdPadWord n t x) acc])

private theorem ac0Depths_foldl_length (gs : List AC0GateOp) :
    ∀ (ds : List Nat),
      (gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds).length = ds.length + gs.length := by
  induction gs with
  | nil => intro ds; simp
  | cons g gs ih =>
      intro ds
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (ds ++ [ac0GateDepth ds g]), List.length_append, List.length_singleton]
      omega

private theorem getD_append_right_shift (a b : List Nat) (s : Nat) :
    (a ++ b).getD (a.length + s) 0 = b.getD s 0 := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right a.length s), Nat.add_sub_cancel_left]

private theorem ac0GateDepth_relocate (n t : Nat) (prev acc : List Nat) (g : AC0GateOp) :
    ac0GateDepth (prev ++ acc) (relocateMajGate n t prev.length g) = ac0GateDepth acc g := by
  have hfold : ∀ (srcs : List Nat) (init : Nat),
      (srcs.map (prev.length + ·)).foldl (fun a s => max a ((prev ++ acc).getD s 0)) init =
        srcs.foldl (fun a s => max a (acc.getD s 0)) init := by
    intro srcs
    induction srcs with
    | nil => intro init; rfl
    | cons s ss ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, getD_append_right_shift]
        exact ih _
  cases g with
  | const _ => rfl
  | input idx =>
      simp only [relocateMajGate, ac0GateDepth]
      split_ifs <;> rfl
  | neg s =>
      simp only [relocateMajGate, ac0GateDepth, getD_append_right_shift]
  | andGate srcs =>
      simp only [relocateMajGate, ac0GateDepth, hfold]
  | orGate srcs =>
      simp only [relocateMajGate, ac0GateDepth, hfold]
  | mod3 srcs =>
      simp only [relocateMajGate, ac0GateDepth, hfold]

private theorem ac0Depths_relocate (n t : Nat) (prev : List Nat) :
    ∀ (gs : List AC0GateOp) (acc : List Nat),
      (gs.map (relocateMajGate n t prev.length)).foldl
          (fun ds g => ds ++ [ac0GateDepth ds g]) (prev ++ acc) =
        prev ++ gs.foldl (fun ds g => ds ++ [ac0GateDepth ds g]) acc
  | [], acc => rfl
  | g :: gs, acc => by
      simp only [List.map_cons, List.foldl_cons]
      rw [ac0GateDepth_relocate n t prev acc g, List.append_assoc]
      exact ac0Depths_relocate n t prev gs (acc ++ [ac0GateDepth acc g])

/-- Concatenated `m` relocated copies of `M` computing thresholds `1, …, m` in parallel. -/
def thresholdBlocks (n : Nat) (M : AC0Circuit) : Nat → List AC0GateOp
  | 0 => []
  | m + 1 =>
      thresholdBlocks n M m ++ M.gates.map (relocateMajGate n m (m * M.gates.length))

private theorem thresholdBlocks_length (n : Nat) (M : AC0Circuit) :
    ∀ m : Nat, (thresholdBlocks n M m).length = m * M.gates.length
  | 0 => by simp [thresholdBlocks]
  | m + 1 => by
      simp only [thresholdBlocks, List.length_append, List.length_map,
        thresholdBlocks_length n M m, Nat.succ_mul]

private theorem thresholdBlocks_eval_wf (n : Nat) (M : AC0Circuit) (hM : M.WellFormed)
    {x : List Bool} (hx : x.length = n) :
    ∀ m : Nat, m ≤ n →
      ∀ t : Nat, t < m →
        OracleCircuit.lookup (ac0EvalGates x (thresholdBlocks n M m) [])
          (t * M.gates.length + M.output) = M.eval (thresholdPadWord n t x)
  | 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | m + 1, hm, t, ht => by
      rw [thresholdBlocks, ac0EvalGates, List.foldl_append]
      change OracleCircuit.lookup (ac0EvalGates x
          (M.gates.map (relocateMajGate n m (m * M.gates.length)))
          (ac0EvalGates x (thresholdBlocks n M m) []))
        (t * M.gates.length + M.output) = _
      set prev := ac0EvalGates x (thresholdBlocks n M m) []
      have hplen : prev.length = m * M.gates.length := by
        rw [ac0EvalGates_length_local, List.length_nil, Nat.zero_add, thresholdBlocks_length]
      have hrel : ac0EvalGates x (M.gates.map (relocateMajGate n m (m * M.gates.length))) prev =
          prev ++ ac0EvalGates (thresholdPadWord n m x) M.gates [] := by
        have h := ac0EvalGates_relocate (t := m) hx prev M.gates []
        simpa [hplen] using h
      rw [hrel]
      by_cases htm : t < m
      · have hlt : t * M.gates.length + M.output < prev.length := by
          rw [hplen]
          have h1 : (t + 1) * M.gates.length ≤ m * M.gates.length :=
            Nat.mul_le_mul_right _ htm
          rw [Nat.succ_mul] at h1
          have hmo := hM.1
          omega
        unfold OracleCircuit.lookup
        rw [List.getElem?_append_left hlt]
        exact thresholdBlocks_eval_wf n M hM hx m (by omega) t htm
      · have hteq : t = m := by omega
        subst hteq
        rw [← hplen, lookup_append_right_shift]
        rfl

private theorem foldl_max_le_of_all {d : Nat} :
    ∀ (l : List Nat) (init : Nat), init ≤ d → (∀ a ∈ l, a ≤ d) → l.foldl max init ≤ d
  | [], _, hinit, _ => hinit
  | a :: as, init, hinit, hall => by
      simp only [List.foldl_cons]
      exact foldl_max_le_of_all as (max init a) (Nat.max_le.mpr ⟨hinit, hall a (by simp)⟩)
        (fun b hb => hall b (by simp [hb]))

private theorem mem_le_foldl_max :
    ∀ (l : List Nat) (init : Nat),
      init ≤ l.foldl max init ∧ ∀ a ∈ l, a ≤ l.foldl max init
  | [], init => ⟨Nat.le_refl init, fun _ h => by cases h⟩
  | a :: as, init => by
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := mem_le_foldl_max as (max init a)
      refine ⟨le_trans (Nat.le_max_left init a) h1, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbs
      · exact le_trans (Nat.le_max_right init b) h1
      · exact h2 b hbs

private theorem ac0Depths_mem_le_depth (M : AC0Circuit) {a : Nat} (ha : a ∈ ac0Depths M.gates) :
    a ≤ M.depth :=
  (mem_le_foldl_max (ac0Depths M.gates) 0).2 a ha

private theorem thresholdBlocks_depths_le (n : Nat) (M : AC0Circuit) :
    ∀ m : Nat, ∀ a ∈ ac0Depths (thresholdBlocks n M m), a ≤ M.depth
  | 0, _, ha => by cases ha
  | m + 1, a, ha => by
      rw [thresholdBlocks, ac0Depths, List.foldl_append] at ha
      set prev := ac0Depths (thresholdBlocks n M m)
      have hplen : prev.length = m * M.gates.length := by
        dsimp only [prev, ac0Depths]
        rw [ac0Depths_foldl_length, List.length_nil, Nat.zero_add, thresholdBlocks_length]
      have hrel : (M.gates.map (relocateMajGate n m (m * M.gates.length))).foldl
            (fun ds g => ds ++ [ac0GateDepth ds g]) prev = prev ++ ac0Depths M.gates := by
        have h := ac0Depths_relocate n m prev M.gates []
        simpa [hplen, ac0Depths] using h
      change a ∈ (M.gates.map (relocateMajGate n m (m * M.gates.length))).foldl
          (fun ds g => ds ++ [ac0GateDepth ds g]) prev at ha
      rw [hrel, List.mem_append] at ha
      rcases ha with h1 | h2
      · exact thresholdBlocks_depths_le n M m a h1
      · exact ac0Depths_mem_le_depth M h2

private theorem valid_relocateMajGate {n t off prev : Nat} {g : AC0GateOp}
    (hg : g.valid (2 * n) prev = true) :
    (relocateMajGate n t off g).valid n (off + prev) = true := by
  cases g with
  | const _ => rfl
  | input idx =>
      simp only [relocateMajGate]
      split_ifs with h1
      · simp [AC0GateOp.valid, h1]
      · rfl
      · rfl
  | neg s =>
      simp only [AC0GateOp.valid, decide_eq_true_eq] at hg
      simp only [relocateMajGate, AC0GateOp.valid, decide_eq_true_eq]
      omega
  | andGate srcs =>
      simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      simp only [relocateMajGate, AC0GateOp.valid, List.all_eq_true, List.mem_map,
        decide_eq_true_eq]
      rintro _ ⟨s, hs, rfl⟩
      have := hg s hs
      omega
  | orGate srcs =>
      simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      simp only [relocateMajGate, AC0GateOp.valid, List.all_eq_true, List.mem_map,
        decide_eq_true_eq]
      rintro _ ⟨s, hs, rfl⟩
      have := hg s hs
      omega
  | mod3 srcs =>
      simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      simp only [relocateMajGate, AC0GateOp.valid, List.all_eq_true, List.mem_map,
        decide_eq_true_eq]
      rintro _ ⟨s, hs, rfl⟩
      have := hg s hs
      omega

private def listValid (n : Nat) (l : List AC0GateOp) : Prop :=
  ∀ (i : Nat) (hi : i < l.length), l[i].valid n i = true

private theorem valid_append {n : Nat} {a b : List AC0GateOp}
    (ha : listValid n a)
    (hb : ∀ (j : Nat) (hj : j < b.length), b[j].valid n (a.length + j) = true) :
    listValid n (a ++ b) := by
  intro i hi
  by_cases hia : i < a.length
  · rw [List.getElem_append_left hia]
    exact ha i hia
  · rw [List.getElem_append_right (Nat.le_of_not_lt hia)]
    have hj : i - a.length < b.length := by rw [List.length_append] at hi; omega
    have h := hb (i - a.length) hj
    have heq : a.length + (i - a.length) = i := by omega
    rwa [heq] at h

private theorem thresholdBlocks_valid (n : Nat) (M : AC0Circuit) (hM : M.WellFormed)
    (hvc : M.varCount = 2 * n) :
    ∀ m : Nat, listValid n (thresholdBlocks n M m) := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
      refine valid_append ih ?_
      intro j hj
      rw [thresholdBlocks_length]
      have hj' : j < M.gates.length := by simpa using hj
      simp only [List.getElem_map]
      have hg := hM.2 ⟨j, hj'⟩
      rw [hvc] at hg
      exact valid_relocateMajGate (t := m) (off := m * M.gates.length) hg

/-- Wire index of threshold `t + 1` inside `parityFromMajCircuit`: wire `t * S + out` for
`t < n`, and the constant-`false` wire `n * S` for `t = n`. -/
def thWire (n S out t : Nat) : Nat :=
  if t < n then t * S + out else n * S

/-- Explicit constant-depth `AC0Circuit` computing `parityWord` on `n`-bit inputs from an
`AC0Circuit` `M` computing `majorityWord` on `2 * n`-bit inputs. -/
def parityFromMajCircuit (n : Nat) (M : AC0Circuit) : AC0Circuit :=
  let S := M.gates.length
  let blocks := thresholdBlocks n M n
  let falseGate : List AC0GateOp := [.const false]
  let negGates : List AC0GateOp := (List.range n).map (fun t => .neg (thWire n S M.output (t + 1)))
  let sliceGates : List AC0GateOp :=
    (List.range n).map (fun t => .andGate [thWire n S M.output t, n * S + 1 + t])
  let topOr : List AC0GateOp :=
    [.orGate (((List.range n).filter (fun t => (t + 1) % 2 = 1)).map (fun t => n * S + 1 + n + t))]
  { varCount := n
    gates := blocks ++ falseGate ++ negGates ++ sliceGates ++ topOr
    output := n * S + 1 + n + n }

private theorem parityFromMajCircuit_gates_length (n : Nat) (M : AC0Circuit) :
    (parityFromMajCircuit n M).gates.length = n * M.gates.length + 1 + n + n + 1 := by
  simp only [parityFromMajCircuit, List.length_append, thresholdBlocks_length,
    List.length_singleton, List.length_map, List.length_range]

private theorem thWire_lt {n S out t : Nat} (hout : out < S) :
    thWire n S out t < n * S + 1 := by
  unfold thWire
  split_ifs with h
  · have h1 : (t + 1) * S ≤ n * S := Nat.mul_le_mul_right S h
    rw [Nat.succ_mul] at h1
    omega
  · omega

/-- `parityFromMajCircuit n M` is well-formed whenever `M` is well-formed with
`M.varCount = 2 * n`. -/
theorem parityFromMajCircuit_wellFormed (n : Nat) (M : AC0Circuit) (hM : M.WellFormed)
    (hvc : M.varCount = 2 * n) :
    (parityFromMajCircuit n M).WellFormed := by
  unfold AC0Circuit.WellFormed parityFromMajCircuit
  dsimp only
  refine ⟨by
    simp only [List.length_append, thresholdBlocks_length, List.length_singleton,
      List.length_map, List.length_range]
    omega, ?_⟩
  intro ⟨i, hi⟩
  have hv1 : listValid n (thresholdBlocks n M n ++ [.const false]) :=
    valid_append (thresholdBlocks_valid n M hM hvc n) fun j hj => by
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      rfl
  have hv2 : listValid n (thresholdBlocks n M n ++ [.const false] ++
      (List.range n).map (fun t => .neg (thWire n M.gates.length M.output (t + 1)))) :=
    valid_append hv1 fun j hj => by
      simp only [List.getElem_map, List.getElem_range, AC0GateOp.valid, decide_eq_true_eq,
        List.length_append, thresholdBlocks_length, List.length_singleton]
      have hw := thWire_lt (n := n) (t := j + 1) hM.1
      omega
  have hv3 : listValid n (thresholdBlocks n M n ++ [.const false] ++
      (List.range n).map (fun t => .neg (thWire n M.gates.length M.output (t + 1))) ++
      (List.range n).map (fun t => .andGate [thWire n M.gates.length M.output t,
        n * M.gates.length + 1 + t])) :=
    valid_append hv2 fun j hj => by
      have hj' : j < n := by simpa using hj
      simp only [List.getElem_map, List.getElem_range, AC0GateOp.valid, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
        List.length_append, thresholdBlocks_length, List.length_singleton, List.length_map,
        List.length_range]
      have hw := thWire_lt (n := n) (t := j) hM.1
      omega
  have hv4 := valid_append hv3 (b := [.orGate (((List.range n).filter (fun t => (t + 1) % 2 = 1)).map
      (fun t => n * M.gates.length + 1 + n + t))]) fun j hj => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp only [List.getElem_cons_zero, AC0GateOp.valid, List.all_eq_true, List.mem_map,
      List.mem_filter, List.mem_range, decide_eq_true_eq, List.length_append,
      thresholdBlocks_length, List.length_singleton, List.length_map, List.length_range]
    rintro _ ⟨t, ⟨ht, _⟩, rfl⟩
    omega
  exact hv4 i hi

private theorem getD_le_of_all {l : List Nat} {d : Nat} (hall : ∀ a ∈ l, a ≤ d) (s : Nat) :
    l.getD s 0 ≤ d := by
  by_cases hs : s < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
    exact hall _ (List.getElem_mem hs)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hs), Option.getD_none]
    exact Nat.zero_le d

private theorem foldl_max_getD_le {ds : List Nat} {d : Nat} (hds : ∀ a ∈ ds, a ≤ d) :
    ∀ (srcs : List Nat) (init : Nat), init ≤ d →
      srcs.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ d
  | [], _, hinit => hinit
  | s :: ss, init, hinit => by
      simp only [List.foldl_cons]
      exact foldl_max_getD_le hds ss _ (Nat.max_le.mpr ⟨hinit, getD_le_of_all hds s⟩)

private theorem depths_step_all_le {d : Nat} :
    ∀ (gs : List AC0GateOp) (ds : List Nat),
      (∀ a ∈ ds, a ≤ d) →
      (∀ g ∈ gs, ∀ cur : List Nat, (∀ a ∈ cur, a ≤ d) → ac0GateDepth cur g ≤ d) →
      ∀ a ∈ gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds, a ≤ d
  | [], ds, hds, _, a, ha => hds a ha
  | g :: gs, ds, hds, hgs, a, ha => by
      simp only [List.foldl_cons] at ha
      apply depths_step_all_le gs (ds ++ [ac0GateDepth ds g])
      · intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hds b h1
        · rw [List.mem_singleton.mp h2]
          exact hgs g (by simp) ds hds
      · exact fun g' hg' => hgs g' (by simp [hg'])
      · exact ha

private theorem getD_append_left_lt (a b : List Nat) {s : Nat} (hs : s < a.length) :
    (a ++ b).getD s 0 = a.getD s 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hs]

private theorem andLayer_depths_le {d : Nat} (base : List Nat) (hbase : ∀ a ∈ base, a ≤ d) :
    ∀ (pairs : List (Nat × Nat)) (extra : List Nat),
      (∀ a ∈ extra, a ≤ d + 1) →
      (∀ pr ∈ pairs, pr.1 < base.length ∧ pr.2 < base.length) →
      ∀ a ∈ (pairs.map (fun pr => AC0GateOp.andGate [pr.1, pr.2])).foldl
          (fun acc g => acc ++ [ac0GateDepth acc g]) (base ++ extra), a ≤ d + 1
  | [], extra, hextra, _, a, ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · exact Nat.le_succ_of_le (hbase a h1)
      · exact hextra a h2
  | pr :: prs, extra, hextra, hprs, a, ha => by
      simp only [List.map_cons, List.foldl_cons] at ha
      obtain ⟨h1, h2⟩ := hprs pr (by simp)
      have hcur : ac0GateDepth (base ++ extra) (.andGate [pr.1, pr.2]) ≤ d + 1 := by
        simp only [ac0GateDepth, List.foldl_cons, List.foldl_nil,
          getD_append_left_lt base extra h1, getD_append_left_lt base extra h2]
        have hd1 : base.getD pr.1 0 ≤ d := getD_le_of_all hbase pr.1
        have hd2 : base.getD pr.2 0 ≤ d := getD_le_of_all hbase pr.2
        omega
      rw [List.append_assoc] at ha
      apply andLayer_depths_le base hbase prs
        (extra ++ [ac0GateDepth (base ++ extra) (.andGate [pr.1, pr.2])])
      · intro b hb
        rcases List.mem_append.mp hb with hb1 | hb2
        · exact hextra b hb1
        · rw [List.mem_singleton.mp hb2]; exact hcur
      · exact fun p hp => hprs p (by simp [hp])
      · exact ha

/-- `parityFromMajCircuit n M` adds at most `2` to the depth of `M`. -/
theorem parityFromMajCircuit_depth_le (n : Nat) (M : AC0Circuit) (hM : M.WellFormed) :
    (parityFromMajCircuit n M).depth ≤ M.depth + 2 := by
  unfold AC0Circuit.depth parityFromMajCircuit
  dsimp only
  set S := M.gates.length
  set b := thresholdBlocks n M n
  set f : List AC0GateOp := [.const false]
  set ng : List AC0GateOp := (List.range n).map (fun t => .neg (thWire n S M.output (t + 1)))
  set sg : List AC0GateOp :=
    (List.range n).map (fun t => .andGate [thWire n S M.output t, n * S + 1 + t])
  set tp : List AC0GateOp :=
    [.orGate (((List.range n).filter (fun t => (t + 1) % 2 = 1)).map (fun t => n * S + 1 + n + t))]
  have h1 : ∀ a ∈ ac0Depths (b ++ f), a ≤ M.depth := by
    rw [ac0Depths, List.foldl_append]
    refine depths_step_all_le f (ac0Depths b) (thresholdBlocks_depths_le n M n) ?_
    intro g hg cur _
    rw [List.mem_singleton.mp hg]
    exact Nat.zero_le _
  have h2 : ∀ a ∈ ac0Depths (b ++ f ++ ng), a ≤ M.depth := by
    rw [ac0Depths, List.foldl_append]
    refine depths_step_all_le ng (ac0Depths (b ++ f)) h1 ?_
    intro g hg cur hcur
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    exact getD_le_of_all hcur _
  have h3 : ∀ a ∈ ac0Depths (b ++ f ++ ng ++ sg), a ≤ M.depth + 1 := by
    rw [ac0Depths, List.foldl_append]
    have hsg_eq : sg = ((List.range n).map (fun t => (thWire n S M.output t, n * S + 1 + t))).map
        (fun pr => AC0GateOp.andGate [pr.1, pr.2]) := by
      simp [sg, List.map_map]
    have hblen : (ac0Depths (b ++ f ++ ng)).length = n * S + 1 + n := by
      rw [ac0Depths, ac0Depths_foldl_length, List.length_nil, Nat.zero_add,
        List.length_append, List.length_append, thresholdBlocks_length]
      simp [f, ng, S]
    have hrun := andLayer_depths_le (ac0Depths (b ++ f ++ ng)) h2
      ((List.range n).map (fun t => (thWire n S M.output t, n * S + 1 + t))) [] (fun _ h => by cases h)
      (by
        intro pr hpr
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpr
        have ht' : t < n := List.mem_range.mp ht
        have hw := thWire_lt (n := n) (S := S) (t := t) hM.1
        rw [hblen]
        exact ⟨by omega, by omega⟩)
    rw [List.append_nil, ← hsg_eq] at hrun
    exact hrun
  have h4 : ∀ a ∈ ac0Depths (b ++ f ++ ng ++ sg ++ tp), a ≤ M.depth + 2 := by
    rw [ac0Depths, List.foldl_append]
    intro a ha
    change a ∈ (tp.foldl (fun ds g => ds ++ [ac0GateDepth ds g])
      (ac0Depths (b ++ f ++ ng ++ sg))) at ha
    simp only [tp, List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha1 | rfl
    · exact Nat.le_succ_of_le (h3 a ha1)
    · simp only [ac0GateDepth]
      have hle := foldl_max_getD_le h3
        (((List.range n).filter (fun t => (t + 1) % 2 = 1)).map (fun t => n * S + 1 + n + t))
        0 (Nat.zero_le _)
      omega
  exact foldl_max_le_of_all _ 0 (Nat.zero_le _) h4

private theorem ac0EvalGates_append_prefix (x : List Bool) (gs : List AC0GateOp) :
    ∀ prev : List Bool, ∃ tail : List Bool, ac0EvalGates x gs prev = prev ++ tail := by
  induction gs with
  | nil => intro prev; exact ⟨[], by simp [ac0EvalGates]⟩
  | cons g gs ih =>
      intro prev
      obtain ⟨tail, htail⟩ := ih (prev ++ [g.eval x prev])
      refine ⟨g.eval x prev :: tail, ?_⟩
      simp only [ac0EvalGates, List.foldl_cons] at htail ⊢
      rw [htail, List.append_assoc, List.singleton_append]

private theorem lookup_ac0EvalGates_prefix (x : List Bool) (gs : List AC0GateOp) (prev : List Bool)
    {i : Nat} (hi : i < prev.length) :
    OracleCircuit.lookup (ac0EvalGates x gs prev) i = OracleCircuit.lookup prev i := by
  obtain ⟨tail, htail⟩ := ac0EvalGates_append_prefix x gs prev
  rw [htail]
  unfold OracleCircuit.lookup
  rw [List.getElem?_append_left hi]

private theorem eval_neg_layer (x : List Bool) (base : List Bool) :
    ∀ (ws : List Nat) (acc : List Bool),
      (∀ w ∈ ws, w < base.length) →
      ac0EvalGates x (ws.map AC0GateOp.neg) (base ++ acc) =
        base ++ acc ++ ws.map (fun w => !(OracleCircuit.lookup base w))
  | [], acc, _ => by simp [ac0EvalGates]
  | w :: ws, acc, hws => by
      simp only [List.map_cons, ac0EvalGates, List.foldl_cons]
      have hw : w < base.length := hws w (by simp)
      have hev : (AC0GateOp.neg w).eval x (base ++ acc) = !(OracleCircuit.lookup base w) := by
        simp only [AC0GateOp.eval, OracleCircuit.lookup, List.getElem?_append_left hw]
      rw [hev, List.append_assoc]
      have ih := eval_neg_layer x base ws (acc ++ [!(OracleCircuit.lookup base w)])
        (fun u hu => hws u (by simp [hu]))
      simpa [ac0EvalGates, List.append_assoc] using ih

private theorem eval_and_pair_layer (x : List Bool) (base : List Bool) :
    ∀ (ps : List (Nat × Nat)) (acc : List Bool),
      (∀ pr ∈ ps, pr.1 < base.length ∧ pr.2 < base.length) →
      ac0EvalGates x (ps.map (fun pr => AC0GateOp.andGate [pr.1, pr.2])) (base ++ acc) =
        base ++ acc ++
          ps.map (fun pr => OracleCircuit.lookup base pr.1 && OracleCircuit.lookup base pr.2)
  | [], acc, _ => by simp [ac0EvalGates]
  | pr :: ps, acc, hps => by
      simp only [List.map_cons, ac0EvalGates, List.foldl_cons]
      obtain ⟨h1, h2⟩ := hps pr (by simp)
      have hev : (AC0GateOp.andGate [pr.1, pr.2]).eval x (base ++ acc) =
          (OracleCircuit.lookup base pr.1 && OracleCircuit.lookup base pr.2) := by
        simp only [AC0GateOp.eval, List.all_cons, List.all_nil, Bool.and_true,
          OracleCircuit.lookup, List.getElem?_append_left h1, List.getElem?_append_left h2]
      rw [hev, List.append_assoc]
      have ih := eval_and_pair_layer x base ps
        (acc ++ [OracleCircuit.lookup base pr.1 && OracleCircuit.lookup base pr.2])
        (fun u hu => hps u (by simp [hu]))
      simpa [ac0EvalGates, List.append_assoc] using ih

/-- `parityFromMajCircuit n M` computes `parityWord` on every `n`-bit word whenever `M` is
well-formed and computes `majorityWord` on all `2 * n`-bit words. -/
theorem parityFromMajCircuit_eval (n : Nat) (M : AC0Circuit) (hM : M.WellFormed)
    (hcomp : ∀ y ∈ wordsOfLen (2 * n), M.eval y = majorityWord y)
    {x : List Bool} (hx : x ∈ wordsOfLen n) :
    (parityFromMajCircuit n M).eval x = parityWord x := by
  have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
  set S := M.gates.length
  set b := thresholdBlocks n M n
  set f : List AC0GateOp := [.const false]
  set ng : List AC0GateOp := (List.range n).map (fun t => .neg (thWire n S M.output (t + 1)))
  set sg : List AC0GateOp :=
    (List.range n).map (fun t => .andGate [thWire n S M.output t, n * S + 1 + t])
  set tp : List AC0GateOp :=
    [.orGate (((List.range n).filter (fun t => (t + 1) % 2 = 1)).map (fun t => n * S + 1 + n + t))]
  set v0 := ac0EvalGates x b []
  set v1 := v0 ++ [false]
  have hv0_len : v0.length = n * S := by
    rw [ac0EvalGates_length_local, List.length_nil, Nat.zero_add, thresholdBlocks_length]
  have hv1_len : v1.length = n * S + 1 := by simp [v1, hv0_len]
  have hv1_eq : ac0EvalGates x (b ++ f) [] = v1 := by
    rw [ac0EvalGates, List.foldl_append]
    rfl
  have hth : ∀ t : Nat, t ≤ n →
      OracleCircuit.lookup v1 (thWire n S M.output t) = decide (t + 1 ≤ countTrue x) := by
    intro t ht
    unfold thWire
    by_cases htn : t < n
    · simp only [htn, ite_true]
      have hlt : t * S + M.output < v0.length := by
        rw [hv0_len]
        have h1 : (t + 1) * S ≤ n * S := Nat.mul_le_mul_right S htn
        rw [Nat.succ_mul] at h1
        have hmo := hM.1
        omega
      have hl : OracleCircuit.lookup v1 (t * S + M.output) =
          OracleCircuit.lookup v0 (t * S + M.output) := by
        unfold OracleCircuit.lookup
        rw [List.getElem?_append_left hlt]
      rw [hl, thresholdBlocks_eval_wf n M hM hxlen n (Nat.le_refl n) t htn,
        hcomp (thresholdPadWord n t x)
          ((mem_wordsOfLen_iff (2 * n) _).mpr (thresholdPadWord_length hxlen (Nat.le_of_lt htn))),
        majorityWord_thresholdPadWord hxlen htn]
    · simp only [htn, ite_false]
      have hteq : t = n := by omega
      rw [hteq]
      have hlook : OracleCircuit.lookup v1 (n * S) = false := by
        unfold OracleCircuit.lookup
        rw [List.getElem?_append_right (by omega), hv0_len, Nat.sub_self]
        rfl
      rw [hlook]
      have hcnt : countTrue x ≤ n := by rw [← hxlen]; exact countTrue_le_length x
      symm
      simp [show ¬ (n + 1 ≤ countTrue x) by omega]
  -- Evaluate `ng` over `v1`.
  set negVals := (List.range n).map (fun t => !(decide (t + 2 ≤ countTrue x)))
  set v2 := v1 ++ negVals
  have hv2_eq : ac0EvalGates x (b ++ f ++ ng) [] = v2 := by
    rw [ac0EvalGates, List.foldl_append]
    change ac0EvalGates x ng (ac0EvalGates x (b ++ f) []) = v2
    rw [hv1_eq]
    have hng_eq : ng = ((List.range n).map (fun t => thWire n S M.output (t + 1))).map
        AC0GateOp.neg := by simp [ng, List.map_map]
    rw [hng_eq]
    have hrun := eval_neg_layer x v1 ((List.range n).map (fun t => thWire n S M.output (t + 1))) []
      (by
        intro w hw
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw
        rw [hv1_len]
        exact thWire_lt hM.1)
    rw [List.append_nil] at hrun
    rw [hrun]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    have ht' : t < n := List.mem_range.mp ht
    simp only [Function.comp_apply]
    rw [hth (t + 1) (by omega)]
  have hv2_len : v2.length = n * S + 1 + n := by
    simp [v2, hv1_len, negVals]
  have hv2_th : ∀ t : Nat, t ≤ n →
      OracleCircuit.lookup v2 (thWire n S M.output t) = decide (t + 1 ≤ countTrue x) := by
    intro t ht
    have hlt : thWire n S M.output t < v1.length := by rw [hv1_len]; exact thWire_lt hM.1
    have hl : OracleCircuit.lookup v2 (thWire n S M.output t) =
        OracleCircuit.lookup v1 (thWire n S M.output t) := by
      unfold OracleCircuit.lookup
      rw [List.getElem?_append_left hlt]
    rw [hl, hth t ht]
  have hv2_neg : ∀ t : Nat, t < n →
      OracleCircuit.lookup v2 (n * S + 1 + t) = !(decide (t + 2 ≤ countTrue x)) := by
    intro t ht
    rw [← hv1_len, lookup_append_right_shift]
    unfold OracleCircuit.lookup
    have hlen_neg : t < negVals.length := by simp [negVals, ht]
    rw [List.getElem?_eq_getElem hlen_neg, Option.getD_some]
    simp [negVals]
  -- Evaluate `sg` over `v2`.
  set sliceVals := (List.range n).map (fun t => decide (countTrue x = t + 1))
  set v3 := v2 ++ sliceVals
  have hv3_eq : ac0EvalGates x (b ++ f ++ ng ++ sg) [] = v3 := by
    rw [ac0EvalGates, List.foldl_append]
    change ac0EvalGates x sg (ac0EvalGates x (b ++ f ++ ng) []) = v3
    rw [hv2_eq]
    have hsg_eq : sg = ((List.range n).map (fun t => (thWire n S M.output t, n * S + 1 + t))).map
        (fun pr => AC0GateOp.andGate [pr.1, pr.2]) := by simp [sg, List.map_map]
    rw [hsg_eq]
    have hrun := eval_and_pair_layer x v2
      ((List.range n).map (fun t => (thWire n S M.output t, n * S + 1 + t))) []
      (by
        intro pr hpr
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpr
        have ht' : t < n := List.mem_range.mp ht
        have hw := thWire_lt (n := n) (S := S) (t := t) hM.1
        rw [hv2_len]
        exact ⟨by omega, by omega⟩)
    rw [List.append_nil] at hrun
    rw [hrun]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    have ht' : t < n := List.mem_range.mp ht
    simp only [Function.comp_apply]
    rw [hv2_th t (Nat.le_of_lt ht'), hv2_neg t ht']
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  have hv3_slice : ∀ t : Nat, t < n →
      OracleCircuit.lookup v3 (n * S + 1 + n + t) = decide (countTrue x = t + 1) := by
    intro t ht
    rw [← hv2_len, lookup_append_right_shift]
    unfold OracleCircuit.lookup
    have hlen_s : t < sliceVals.length := by simp [sliceVals, ht]
    rw [List.getElem?_eq_getElem hlen_s, Option.getD_some]
    simp [sliceVals]
  have hv3_len : v3.length = n * S + 1 + n + n := by
    simp [v3, hv2_len, sliceVals]
  -- Evaluate the top `OR` gate and read the output wire.
  unfold AC0Circuit.eval parityFromMajCircuit
  dsimp only
  rw [ac0EvalGates, List.foldl_append]
  change OracleCircuit.lookup
    (ac0EvalGates x tp (ac0EvalGates x (b ++ f ++ ng ++ sg) [])) (n * S + 1 + n + n) = _
  rw [hv3_eq]
  simp only [tp, ac0EvalGates, List.foldl_cons, List.foldl_nil]
  have hlook_out : OracleCircuit.lookup
      (v3 ++ [(AC0GateOp.orGate
        (((List.range n).filter (fun t => (t + 1) % 2 = 1)).map (fun t => n * S + 1 + n + t))).eval
        x v3])
      (n * S + 1 + n + n) =
      (AC0GateOp.orGate
        (((List.range n).filter (fun t => (t + 1) % 2 = 1)).map (fun t => n * S + 1 + n + t))).eval
        x v3 := by
    unfold OracleCircuit.lookup
    rw [List.getElem?_append_right (by omega), hv3_len, Nat.sub_self]
    rfl
  rw [hlook_out, AC0GateOp.eval, parityWord_eq_decide_countTrue_mod]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨w, ⟨t, ⟨ht, hodd⟩, rfl⟩, htrue⟩
    rw [hv3_slice t ht, decide_eq_true_eq] at htrue
    omega
  · intro hodd
    have hcnt : countTrue x ≤ n := by rw [← hxlen]; exact countTrue_le_length x
    have hpos : 1 ≤ countTrue x := by omega
    refine ⟨n * S + 1 + n + (countTrue x - 1),
      ⟨countTrue x - 1, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    rw [hv3_slice (countTrue x - 1) (by omega), decide_eq_true_eq]
    omega

/-- **Unconditional `MAJ_n ∉ AC⁰[3]` (and hence `MAJ_n ∉ AC⁰`):** no constant-depth,
polynomial-size `AC0Circuit` family computes `majorityWord`, proved by constant-depth
reduction from `PNP.AC0ParityLowerBound.parity_not_in_AC0`. -/
theorem majorityWord_not_in_AC0_3 : ¬ InAC0_3 majorityWord := by
  rintro ⟨d, A, k, C, hwf, hvc, hdepth, hsize, hcomp⟩
  let P : Nat → AC0Circuit := fun n => parityFromMajCircuit n (C (2 * n))
  refine parity_not_in_AC0 (d + 2) (A * 2 ^ k + 3) (k + 1) P
    (fun n => parityFromMajCircuit_wellFormed n (C (2 * n)) (hwf (2 * n)) (hvc (2 * n)))
    (fun _ => rfl)
    (fun n => le_trans (parityFromMajCircuit_depth_le n (C (2 * n)) (hwf (2 * n)))
      (Nat.add_le_add_right (hdepth (2 * n)) 2))
    (fun n => ?_)
    (fun n x hx => parityFromMajCircuit_eval n (C (2 * n)) (hwf (2 * n)) (hcomp (2 * n)) hx)
  dsimp only [P]
  rw [parityFromMajCircuit_gates_length]
  have hS : (C (2 * n)).gates.length ≤ A * (2 * n + 2) ^ k := hsize (2 * n)
  have h2 : (2 * n + 2) ^ k ≤ 2 ^ k * (n + 2) ^ k := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) k
  have hS2 : (C (2 * n)).gates.length ≤ (A * 2 ^ k) * (n + 2) ^ k := by
    calc (C (2 * n)).gates.length ≤ A * (2 * n + 2) ^ k := hS
      _ ≤ A * (2 ^ k * (n + 2) ^ k) := Nat.mul_le_mul_left A h2
      _ = (A * 2 ^ k) * (n + 2) ^ k := by ring
  have hpow_ge : 1 ≤ (n + 2) ^ k := Nat.one_le_pow k (n + 2) (by omega)
  have hnS : n * (C (2 * n)).gates.length ≤ (A * 2 ^ k) * (n + 2) ^ (k + 1) := by
    calc n * (C (2 * n)).gates.length
        ≤ (n + 2) * ((A * 2 ^ k) * (n + 2) ^ k) := Nat.mul_le_mul (by omega) hS2
      _ = (A * 2 ^ k) * ((n + 2) ^ k * (n + 2)) := by ring
      _ = (A * 2 ^ k) * (n + 2) ^ (k + 1) := by rw [Nat.pow_succ]
  have hlin : 1 + n + n + 1 ≤ 3 * (n + 2) ^ (k + 1) := by
    have h1 : n + 2 ≤ (n + 2) ^ (k + 1) := by
      rw [Nat.pow_succ]
      calc n + 2 = 1 * (n + 2) := (Nat.one_mul _).symm
        _ ≤ (n + 2) ^ k * (n + 2) := Nat.mul_le_mul_right (n + 2) hpow_ge
    omega
  calc n * (C (2 * n)).gates.length + 1 + n + n + 1
      = n * (C (2 * n)).gates.length + (1 + n + n + 1) := by omega
    _ ≤ (A * 2 ^ k) * (n + 2) ^ (k + 1) + 3 * (n + 2) ^ (k + 1) := Nat.add_le_add hnS hlin
    _ = (A * 2 ^ k + 3) * (n + 2) ^ (k + 1) := by ring

/-- **Unconditional `MAJ_n ∈ mNC¹ ∩ TC⁰ \ AC⁰[3]` separation:** strict majority is
decided by depth-1 `TC⁰` circuits and by Valiant's `O(n^5.3)`-leaf, `O(log n)`-depth
monotone formulas, yet cannot be computed by any `AC⁰[3]` (hence `AC⁰`) circuit family. -/
theorem majority_separates_mNC1_and_TC0_from_AC0_3 :
    InTC0 majorityWord ∧
    ¬ InAC0_3 majorityWord ∧
    (∀ n : Nat, 1 ≤ n →
      ∃ F : LFormula (Fin n),
        (F.size : ℝ) ≤ 21233664 * (n : ℝ) ^ (5.3 : ℝ) ∧
        ∀ x : Fin n → Bool, F.eval x = majority x) :=
  ⟨majorityWord_in_TC0, majorityWord_not_in_AC0_3, fun n hn => bopp85_valiant_majority_n53 n hn⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Master Atlas -/

/-- **Boppana (1985) Probabilistic Boolean Formula Amplification Atlas:**
Master synthesis theorem combining:
1. Boppana's exact log-product inequality and `Ω(n²)` tail lower bound;
2. Boppana's cubic slope bound and unconditional `Ω(n³)` central lower bound on the
   `1/n` majority threshold gap (strictly beating Moore–Shannon's `Ω(n²)` `arcsin` bound);
3. Valiant's matching `O((1/δ)^{log 4 / log(4(1-τ))} · n²)` read-once amplifier and
   `O(n^5.3)` monotone formula for `MAJ_n`;
4. The unconditional separation `MAJ_n ∈ mNC¹ ∩ TC⁰ \ AC⁰[3]`, together with Batcher's
   explicit `O(n log² n)` monotone sorting network and Spira formula balancing;
5. Integration with `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem bopp85_probabilistic_formula_amplification_atlas :
    -- (1) Boppana's exact log-product inequality and `Ω(n²)` two-sided tail lower bound:
    (∀ (φ : ROFormula) (p : ℝ), 0 < p → p < 1 →
      (Real.log (φ.probPoly p) / Real.log p) * (Real.log (1 - φ.probPoly p) / Real.log (1 - p))
        ≤ φ.size) ∧
    (∀ (φ : ROFormula) (n : Nat),
      φ.probPoly (1 / 4) ≤ (1 / 2) ^ n → 1 - (1 / 2) ^ n ≤ φ.probPoly (3 / 4) →
        n ^ 2 ≤ 4 * φ.size) ∧
    -- (2) Cubic slope bound and `Ω(n³)` central amplification lower bound:
    (∀ (φ : ROFormula) (p : ℝ), 0 < p → p < 1 →
      φ.probPolyDeriv p / (φ.probPoly p * (1 - φ.probPoly p)) ^ (2 / 3 : ℝ)
        ≤ (φ.size : ℝ) ^ (1 / 3 : ℝ) / (p * (1 - p)) ^ (2 / 3 : ℝ)) ∧
    (∀ (φ : ROFormula) (n : Nat), 4 ≤ n →
      φ.probPoly (1 / 2 - 1 / n) ≤ 1 / 4 → 3 / 4 ≤ φ.probPoly (1 / 2 + 1 / n) →
        (9 / 1024 : ℝ) * (n : ℝ) ^ 3 ≤ φ.size) ∧
    -- (3) Valiant's matching `O(n^5.3)` monotone formula for `MAJ_n`:
    (∀ n : Nat, 1 ≤ n →
      ∃ F : LFormula (Fin n),
        (F.size : ℝ) ≤ 21233664 * (n : ℝ) ^ (5.3 : ℝ) ∧
        ∀ x : Fin n → Bool, F.eval x = majority x) ∧
    -- (4) `MAJ_n ∈ TC⁰ \ AC⁰[3]` separation and explicit Batcher `O(n log² n)` contrast:
    InTC0 majorityWord ∧
    ¬ InAC0_3 majorityWord ∧
    (∀ r : Nat, 1 ≤ r →
      (∀ xs : List Bool, xs.length = 2 ^ r →
        (batcherBitonicSort r xs).getD (2 ^ (r - 1)) false = majorityWord xs) ∧
      batcherSortComparators r ≤ r * (r + 1) * 2 ^ r) ∧
    -- (5) Grand Barrier Synthesis constructive separation anchor:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun φ _ h0 h1 => bopp85_log_product_bound φ h0 h1,
   fun φ n h1 h2 => bopp85_tail_quadratic_lb φ n h1 h2,
   fun φ _ h0 h1 => bopp85_cubic_derivative_bound φ h0 h1,
   fun φ n hn h1 h2 => bopp85_majority_gap_cubic_lb φ n hn h1 h2,
   fun n hn => bopp85_valiant_majority_n53 n hn,
   majorityWord_in_TC0,
   majorityWord_not_in_AC0_3,
   fun r hr => ⟨fun _ hlen => (batcherSort_majority_exact hr hlen).1,
     batcherSortComparators_le r⟩,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.ProbFormulaAmpBoppana85Atlas

