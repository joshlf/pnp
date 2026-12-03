/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Valiant84ShortMonotoneMajTheorem
import PNP.BatcherMonotoneThresholdProofs
import PNP.SpiraFormulaBalancing
import PNP.BasisFormulaBalancing
import PNP.AC0ParityLowerBound

/-!
# Atlas: Short Monotone Formulas for Majority & Thresholds (Valiant, 1984)

This capstone atlas unites the four-module Lean 4 formalization of Leslie G. Valiant,
*"Short monotone formulae for the majority function"*, *Journal of Algorithms* **5**(3):363–366,
1984, `doi:10.1016/0196-6774(84)90016-6`, and connects it directly to four published circuit and
formula complexity modules in `PNP`.

## Four-Pillar Architecture

1. **`AmplificationFixedPoint` (`PNP.Valiant84MajorityAmplifyCore`):**
   - Concrete fan-in-2 monotone formulas (`MonoFormula n`), Hamming weight, `MAJ_n`, and general
     thresholds `Th_t^n`.
   - Valiant's 4-leaf, depth-2 gadget `(a ∨ b) ∧ (c ∨ d)` with probability map
     `valiantMap p = (1 - (1 - p)²)² = (2p - p²)²`, unique interior golden-ratio fixed point
     `goldenAlpha = (3 - √5) / 2`, exact repulsion factorization
     `valiantMap p - α = (p - α) * (1 + p(1 - p)(3 - α - p))`, central repulsion `≥ 61 / 40` on
     `[3/8, 1/2]`, 11-step middle bridge, and doubly-exponential tail decay.
   - `MAJ_3` comparison proving every fan-in-2 monotone formula computing `MAJ_3` needs `≥ 5`
     leaves and has fixed-point slope `3/2 < 4 α = 6 - 2√5`.

2. **`RandomTreeProbabilisticMethod` (`PNP.Valiant84RandomFormulaTreeCore`):**
   - Exact finite product space `AmpTree M k` of complete 4-ary trees (`card = M ^ (4 ^ k)`),
     compiling to monotone formulas of exact leaf size `4 ^ k` and exact depth `2 * k`.
   - Exact `k`-fold amplification recurrence `trueProb dict k x = valiantMap^[k] (trueProb dict 0 x)`.
   - Probabilistic-method union bound (`valiant84_probabilistic_existence`) and `16 * n`-slot
     calibrated leaf dictionaries (`thresholdLeafDict`) achieving `≥ 1 / (16 * n)` separation
     around `goldenAlpha` for every threshold `1 ≤ t ≤ n`.

3. **`ShortMonotoneMajAndThresholds` (`PNP.Valiant84ShortMonotoneMajTheorem`):**
   - Unconditional `O(n^{5.3})` leaf size and `≤ 6 * Nat.log 2 n + 32` depth monotone formulas
     for `MAJ_n`, strict majority, and every threshold `Th_t^n`.
   - Exact formula-to-circuit compilation into `MonotoneCircuit n`, placing `majorityFamily` and
     every `thresholdFamily t` unconditionally in `InMonotoneNCLevel 1` (`mNC¹`).

4. **`PublishedBatcherAndFormulaBridges` (this module):**
   - **Constructive vs. Probabilistic Thresholds (`PNP.BatcherMonotoneThresholdProofs`):**
     Batcher's bitonic sorting network computes every threshold constructively in monotone depth
     `O(log² n)` (`batcherSort_out_iff_card_ge`), whereas Valiant's probabilistic argument drops
     the monotone depth to `O(log n)` (`mNC¹`) non-constructively.
   - **General Formula Balancing (`PNP.SpiraFormulaBalancing`, `PNP.BasisFormulaBalancing`):**
     Spira's theorem (`bDepth_spiraBalance_le`, `bSize_spiraBalance_le`) and general-basis
     balancing (`dyadicToBForm_bounds`, `bEval_dyadicToBForm`) rebalance arbitrary Boolean
     formulas into `O(log |φ|)` depth over a full (non-monotone) basis; Valiant achieves
     `O(log n)` depth directly inside the monotone `{∧, ∨}` basis.
   - **Monotone `NC¹` Separation (`PNP.STConnMonotoneDepthLowerBound`):**
     `majorityFamily ∈ mNC¹` while both directed and undirected `s-t` connectivity lie strictly
     outside `mNC¹`.
   - **Constant-Depth Contrast (`PNP.AC0ParityLowerBound`):**
     `PARITY ∉ AC⁰` (`parity_not_in_AC0`), contrasting bounded-fan-in logarithmic-depth monotone
     formulas (`MAJ ∈ mNC¹`) with unbounded-fan-in constant-depth non-monotone circuits (`AC⁰`).

## Honest Scope Notes

- Every field of `Valiant84MonotoneMajorityAtlas` is proved unconditionally using only the
  standard axioms `[propext, Classical.choice, Quot.sound]`.
- Valiant's 1984 existence proof is inherently non-constructive: extracting a uniform family of
  circuits for `InMonotoneNCLevel 1` invokes `Classical.choice` on the finite existence witness.
  Constructive `O(log n)`-depth monotone sorting networks (Ajtai–Komlós–Szemerédi 1983) are a
  separate development and are not formalized here.
-/

namespace PNP.Valiant84

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneNCHierarchyCore
open PNP.STConnMonotoneKWGameCore
open PNP.STConnMonotoneDepthLowerBound
open PNP.BatcherMonotoneThreshold
open PNP.FregeTreeAndDepth
open PNP.SpiraFormulaBalancing
open PNP.GeneralFregeRobustness
open PNP.BasisFormulaBalancing
open PNP.AC0ParityLowerBound
open PNP.ConstructiveKarpLipton

/-- **Pillar 1 (`AmplificationFixedPoint`):**
Fixed-point, repulsion, middle-bridge, tail-decay, and `MAJ_3` optimality guarantees for
Valiant's 4-leaf amplification gadget. -/
structure AmplificationFixedPoint : Prop where
  -- `goldenAlpha = (3 - √5) / 2` is the unique interior fixed point of `valiantMap`.
  fixed_point : valiantMap goldenAlpha = goldenAlpha ∧
    ∀ p : ℝ, 0 < p → p < 1 → valiantMap p = p → p = goldenAlpha
  -- Exact algebraic repulsion identity `g(p) - α = (p - α) * M(p)`.
  repulsion_factor : ∀ p : ℝ,
    valiantMap p - goldenAlpha = (p - goldenAlpha) * valiantAmpMult p
  -- Central repulsion slope `≥ 61 / 40 = 1.525` throughout `[3/8, 1/2]`.
  central_repulsion : ∀ p : ℝ, (3 : ℝ) / 8 ≤ p → p ≤ 1 / 2 →
    (61 : ℝ) / 40 ≤ valiantAmpMult p
  -- Eleven middle-bridge steps map `[0, 3/8]` into `[0, 1/8]` and `[1/2, 1]` into `[3/4, 1]`.
  middle_bridge :
    (∀ p : ℝ, 0 ≤ p → p ≤ 3 / 8 → valiantMap^[valiantMidSteps] p ≤ 1 / 8) ∧
    (∀ p : ℝ, (1 : ℝ) / 2 ≤ p → p ≤ 1 → (3 : ℝ) / 4 ≤ valiantMap^[valiantMidSteps] p)
  -- Doubly-exponential tail decay on both tails of `[0, 1]`.
  tail_decay :
    (∀ (p : ℝ) (m : Nat), 0 ≤ p → p ≤ 1 →
      4 * valiantMap^[m] p ≤ (4 * p) ^ (2 ^ m)) ∧
    (∀ (p : ℝ) (m : Nat), 0 ≤ p → p ≤ 1 →
      2 * (1 - valiantMap^[m] p) ≤ (2 * (1 - p)) ^ (2 ^ m))
  -- Optimality over `MAJ_3`: `5`-leaf lower bound vs. `4` leaves, and slope `3/2 < 4 α`.
  beats_maj3 :
    (∀ φ : MonoFormula 3, (∀ x, φ.eval x = majorityFn 3 x) → 5 ≤ φ.leafSize) ∧
    (valiantGadget (.var (0 : Fin 4)) (.var 1) (.var 2) (.var 3)).leafSize = 4 ∧
    (3 : ℝ) / 2 < valiantAmpMult goldenAlpha ∧
    (4 ^ 10 * 40 ^ 33 ≤ 61 ^ 33 ∧ 3 ^ 39 < 5 ^ 10 * 2 ^ 39 ∧ 2 ^ 23 < 5 ^ 10)

/-- Proof of Pillar 1 (`AmplificationFixedPoint`). -/
theorem amplificationFixedPoint_holds : AmplificationFixedPoint where
  fixed_point := ⟨valiantMap_goldenAlpha, fun _ hp0 hp1 h => valiantMap_fixedPoint_unique hp0 hp1 h⟩
  repulsion_factor := valiantMap_sub_goldenAlpha
  central_repulsion _ hlo hhi := valiantAmpMult_ge_61_40 hlo hhi
  middle_bridge := ⟨fun _ hp0 hp => valiantMap_mid_below hp0 hp,
    fun _ hp hp1 => valiantMap_mid_above hp hp1⟩
  tail_decay := ⟨fun _ m hp0 hp1 => valiantMap_iterate_four_mul_le hp0 hp1 m,
    fun _ m hp0 hp1 => valiantMap_iterate_two_mul_one_sub_le hp0 hp1 m⟩
  beats_maj3 := valiant_vs_maj3_amplification_optimality

/-- **Pillar 2 (`RandomTreeProbabilisticMethod`):**
Exact finite-product independence recurrence, union-bound existence, and calibrated `1 / (16 n)`
threshold separation. -/
structure RandomTreeProbabilisticMethod : Prop where
  -- Exact cardinality `Fintype.card (AmpTree M k) = M ^ (4 ^ k)`.
  tree_card : ∀ M k : Nat, Fintype.card (AmpTree M k) = M ^ (4 ^ k)
  -- Exact `k`-fold amplification recurrence `trueProb dict k x = valiantMap^[k] (trueProb dict 0 x)`.
  iterate_recurrence : ∀ (n M k : Nat) (_hM : 0 < M) (dict : Fin M → MonoFormula n)
    (x : Fin n → Bool), trueProb dict k x = valiantMap^[k] (trueProb dict 0 x)
  -- Probabilistic-method union bound producing a zero-error formula of size `4 ^ k` and depth `2 k`.
  union_bound : ∀ (n M k : Nat) (_hM : 0 < M) (dict : Fin M → MonoFormula n),
    IsAtomicDict dict → ∀ f : (Fin n → Bool) → Bool,
    (∀ x : Fin n → Bool, errProb dict k f x < ((1 : ℝ) / 2) ^ n) →
    ∃ φ : MonoFormula n, (∀ x, φ.eval x = f x) ∧ φ.leafSize = 4 ^ k ∧ φ.depth = 2 * k
  -- Symmetric `≥ 1 / (16 n)` separation around `goldenAlpha` for every threshold `1 ≤ t ≤ n`.
  threshold_calibration : ∀ (n t : Nat) (hn : 1 ≤ n), 1 ≤ t → t ≤ n →
    (∀ x : Fin n → Bool, hammingWeight x < t →
      1 / (16 * (n : ℝ)) ≤ goldenAlpha - trueProb (thresholdLeafDict n t hn) 0 x) ∧
    (∀ x : Fin n → Bool, t ≤ hammingWeight x →
      1 / (16 * (n : ℝ)) ≤ trueProb (thresholdLeafDict n t hn) 0 x - goldenAlpha)

/-- Proof of Pillar 2 (`RandomTreeProbabilisticMethod`). -/
theorem randomTreeProbabilisticMethod_holds : RandomTreeProbabilisticMethod where
  tree_card := card_ampTree
  iterate_recurrence _ _ k hM dict x := trueProb_eq_iterate hM dict k x
  union_bound _ _ _ hM dict hdict f herr := valiant84_probabilistic_existence hM dict hdict f herr
  threshold_calibration _ _ hn ht1 htn :=
    ⟨fun _ hx => thresholdLeafDict_gap_below hn ht1 htn hx,
     fun _ hx => thresholdLeafDict_gap_above hn ht1 htn hx⟩

/-- **Pillar 3 (`ShortMonotoneMajAndThresholds`):**
Valiant's `O(n^{5.3})` monotone formula theorems for `MAJ_n`, strict majority, and every
threshold `Th_t^n`, together with `mNC¹` containment. -/
structure ShortMonotoneMajAndThresholds : Prop where
  -- Every threshold `Th_t^n` (`1 ≤ t ≤ n`) has a monotone formula of depth `≤ 6 log₂ n + 32`
  -- and leaf size `O(n^{5.3})`.
  general_threshold : ∀ n t : Nat, 1 ≤ n → 1 ≤ t → t ≤ n →
    ∃ φ : MonoFormula n,
      (∀ x : Fin n → Bool, φ.eval x = thresholdFn n t x) ∧
      φ.depth ≤ 6 * Nat.log 2 n + 32 ∧
      φ.leafSize ^ 10 ≤ valiantSizeConst ^ 10 * n ^ 53 ∧
      (φ.leafSize : ℝ) ≤ (valiantSizeConst : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10)
  -- `MAJ_n` (`≥ ⌈n / 2⌉` ones) has a monotone formula of depth `≤ 6 log₂ n + 32` and leaf size
  -- `O(n^{5.3})`.
  majority_formula : ∀ n : Nat, 1 ≤ n →
    ∃ φ : MonoFormula n,
      (∀ x : Fin n → Bool, φ.eval x = majorityFn n x) ∧
      φ.depth ≤ 6 * Nat.log 2 n + 32 ∧
      φ.leafSize ^ 10 ≤ valiantSizeConst ^ 10 * n ^ 53 ∧
      (φ.leafSize : ℝ) ≤ (valiantSizeConst : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10)
  -- Strict majority (`> n / 2`) enjoys the same `O(n^{5.3})` size and `O(log n)` depth bounds.
  strict_majority_formula : ∀ n : Nat, 1 ≤ n →
    ∃ φ : MonoFormula n,
      (∀ x : Fin n → Bool, φ.eval x = strictMajorityFn n x) ∧
      φ.depth ≤ 6 * Nat.log 2 n + 32 ∧
      φ.leafSize ^ 10 ≤ valiantSizeConst ^ 10 * n ^ 53 ∧
      (φ.leafSize : ℝ) ≤ (valiantSizeConst : ℝ) * (n : ℝ) ^ ((53 : ℝ) / 10)
  -- Every threshold family `thresholdFamily t` (and hence `majorityFamily`) belongs to `mNC¹`.
  thresholds_in_mNC1 :
    (∀ t : Nat → Nat, InMonotoneNCLevel 1 (thresholdFamily t)) ∧
    InMonotoneNCLevel 1 majorityFamily ∧
    InMonotoneNCLevel 1 strictMajorityFamily

/-- Proof of Pillar 3 (`ShortMonotoneMajAndThresholds`). -/
theorem shortMonotoneMajAndThresholds_holds : ShortMonotoneMajAndThresholds where
  general_threshold _ _ hn ht1 htn := valiant84_threshold_monotone_formula hn ht1 htn
  majority_formula _ hn := valiant84_short_monotone_majority_formula hn
  strict_majority_formula _ hn := valiant84_strict_majority_formula hn
  thresholds_in_mNC1 :=
    ⟨valiant84_threshold_monotone_nc1,
     valiant84_majority_monotone_nc1,
     valiant84_strict_majority_monotone_nc1⟩

/-- **Pillar 4 (`PublishedBatcherAndFormulaBridges`):**
Live bridges connecting Valiant (1984) to published `PNP` theorems on Batcher sorting networks,
Spira/basis formula balancing, `STCONN ∉ mNC¹`, and `PARITY ∉ AC⁰`. -/
structure PublishedBatcherAndFormulaBridges : Prop where
  -- Constructive Batcher bitonic sorting network computes every threshold on `2 ^ r` inputs.
  batcher_constructive_threshold :
    ∀ (r : Nat) (xs : List Bool), xs.length = 2 ^ r →
      ∀ k : Nat, k < 2 ^ r →
        ((batcherBitonicSort r xs).getD k false = true ↔ k + 1 ≤ countTrue xs)
  -- Spira (1971) logarithmic-depth and quartic-size balancing for arbitrary Boolean formulas.
  spira_balancing :
    ∀ (φ : BForm),
      (∀ ρ : Nat → Bool, (spiraBalance φ).bEval ρ = φ.bEval ρ) ∧
      (spiraBalance φ).bDepth ≤ 6 * Nat.log2 (φ.bSize + 2) + 4 ∧
      (spiraBalance φ).bSize ≤ 6 * (φ.bSize + 1) ^ 4
  -- General finite-basis formula balancing to logarithmic depth and polynomial size.
  basis_balancing :
    ∀ (B : ConnectiveSig) (φ : BasisForm B),
      (∀ ρ : Nat → Bool, (dyadicToBForm φ).bEval ρ = φ.eval ρ) ∧
      (dyadicToBForm φ).bDepth ≤ (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
      (dyadicToBForm φ).bSize ≤ 40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity)
  -- Live `mNC¹` separation: `majorityFamily ∈ mNC¹`, while `stConnFamily ∉ mNC¹` and
  -- `undirSTConnFamily ∉ mNC¹`.
  mNC1_separation :
    IsMonotoneFamily majorityFamily ∧
    InMonotoneNCLevel 1 majorityFamily ∧
    ¬ InMonotoneNCLevel 1 stConnFamily ∧
    ¬ InMonotoneNCLevel 1 undirSTConnFamily
  -- Constant-depth contrast: `PARITY` has no polynomial-size constant-depth `AC⁰` circuits.
  parity_not_ac0 :
    ∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) →
      (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)

/-- Proof of Pillar 4 (`PublishedBatcherAndFormulaBridges`). -/
theorem publishedBatcherAndFormulaBridges_holds : PublishedBatcherAndFormulaBridges where
  batcher_constructive_threshold := fun r xs hlen k hk =>
    @batcherSort_out_iff_card_ge r xs hlen k hk
  spira_balancing φ :=
    ⟨fun ρ => bEval_spiraBalance ρ φ, bDepth_spiraBalance_le φ, bSize_spiraBalance_le φ⟩
  basis_balancing _ φ :=
    ⟨fun ρ => bEval_dyadicToBForm ρ φ, (dyadicToBForm_bounds φ).1, (dyadicToBForm_bounds φ).2⟩
  mNC1_separation := majority_in_mNC1_stConn_not_in_mNC1
  parity_not_ac0 d A k C hwf hvc hdep hsz := parity_not_in_AC0 d A k C hwf hvc hdep hsz

/-- **Four-Pillar Capstone Atlas (`Valiant84MonotoneMajorityAtlas`):**
Bundles all four pillars of the Valiant (1984) short monotone majority formula development. -/
structure Valiant84MonotoneMajorityAtlas : Prop where
  -- Pillar 1: monotone formulas, Valiant's 4-leaf gadget, golden-ratio repulsion, and `MAJ_3`
  -- optimality.
  pillar1_amplify : AmplificationFixedPoint
  -- Pillar 2: finite random 4-ary amplification trees, exact `k`-fold recurrence, and
  -- probabilistic-method union bound.
  pillar2_random_tree : RandomTreeProbabilisticMethod
  -- Pillar 3: `O(n^{5.3})` monotone formulas for `MAJ_n` and `Th_t^n`, and `mNC¹` containment.
  pillar3_short_maj : ShortMonotoneMajAndThresholds
  -- Pillar 4: published bridges to Batcher networks, Spira/basis balancing, `STCONN ∉ mNC¹`,
  -- and `PARITY ∉ AC⁰`.
  pillar4_bridges : PublishedBatcherAndFormulaBridges

/-- **Master Atlas Theorem (`valiant84_monotone_majority_atlas`):**
All four pillars of the Valiant (1984) monotone majority formula atlas hold unconditionally. -/
theorem valiant84_monotone_majority_atlas : Valiant84MonotoneMajorityAtlas where
  pillar1_amplify := amplificationFixedPoint_holds
  pillar2_random_tree := randomTreeProbabilisticMethod_holds
  pillar3_short_maj := shortMonotoneMajAndThresholds_holds
  pillar4_bridges := publishedBatcherAndFormulaBridges_holds

end PNP.Valiant84
