/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Condon Simple Stochastic Games: Unperturbed Continuum, `β`-Contraction, & Value-Gap Guards

This module formalizes the foundational theory of two-player turn-based Simple Stochastic Games
(`SSG`s) following Anne Condon (*"The complexity of stochastic games"*, *Information and
Computation* 96(2):203–224, 1992, `doi:10.1016/0890-5401(92)90048-k`, and *"On algorithms for
simple stochastic games"*, *Advances in Computational Complexity Theory*, *DIMACS Series in
Discrete Mathematics and Theoretical Computer Science* 13:51–71, 1993,
`doi:10.1090/dimacs/013/04`):

1. **Standard Binary `1/2`-Chance & General Denominator-`D` Arenas (`Section 1`):**
   - `SimpleStochasticGame n` models `n` non-sink vertices partitioned into `max`, `min`, and
     uniform binary `1/2`-chance (`avg`) nodes transitioning to `SSGTarget n` (`sink0`, `sink1`,
     or `node v`).
   - `WeightedChanceSSG n D` generalizes `SimpleStochasticGame n` to arbitrary finite-outdegree
     `max`/`min` lists and rational chance transitions with common denominator `D ≥ 1`, with
     exact embedding `SimpleStochasticGame.toWeighted`.
2. **Unperturbed `β = 0` Continuum Guard (`Section 2`):**
   - Formalizes the Bellman operator `bellmanOpR` / `bellmanOpQ` with halting parameter `β`
     (halting to `sink0` with probability `β` on every non-sink transition).
   - Proves `unperturbed_beta_zero_continuum_guard`: on `maxMinCycleGame` (a 2-node `Max ↔ Min`
     cycle), **every** constant `c ∈ [0, 1]` is an exact fixed point of `T_0`, demonstrating
     non-uniqueness when `β = 0`.
3. **Stopping `β`-Contraction & Banach Fixed-Point Uniqueness (`Section 3`):**
   - Proves `bellmanOpR_contractingWith` and `weightedBellmanOpR_contractingWith`: for every
     `0 < β ≤ 1`, `T_β` is a `(1 - β)`-contraction in `ℓ_∞` over `Fin n → ℝ`, yielding a unique
     fixed point `v* ∈ [0, 1]^n` and geometric convergence `dist (T_β^[k] x₀) v* ≤ (1 - β)^k / β`.
   - Proves `bellmanOpQ_unique_fixedPoint`: rational fixed points of `T_β` are unique for
     `0 < β ≤ 1`.
4. **M-Matrix Determinant Bound, `4^{-n}` Binary Value Gap, & Mandatory Threshold Guards
   (`Section 4`):**
   - Proves `substochastic_mMatrix_det_bounds`: for every rational substochastic matrix `P`
     (`0 ≤ P i j`, `∑ j, P i j ≤ 1`), `(1 - P).det ∈ [0, 1]` by Schur-complement induction.
   - Deduces via Cramer's rule that in any stopping binary `1/2`-chance `SimpleStochasticGame n`,
     every induced stationary Markov chain value has denominator `q ≤ 2^n ≤ 4^n`, giving the
     strict `4^{-n}` gap from `1/2` (`binary_ssg_half_gap`: `v ≠ 1/2 → |v - 1/2| ≥ 4^{-n}`)
     and `16^{-n}` separation between distinct values (`binary_ssg_value_separation`), together
     with the hitting-time bound `t_i ≤ n * 2 * 4^{n - 1}`.
   - Enforces the mandatory halting threshold guards:
     - `0 < β < 1 / (n * 16^n)` for binary `1/2`-chance arenas (`binary_ssg_beta_threshold_guard`),
     - `0 < β < (4 * D) ^ (-(2 * n : Int))` for general denominator-`D` arenas
       (`weighted_ssg_beta_threshold_guard`).
   - Exhibits `counterexampleN3D100` (`n = 3`, `D = 100`), proving in exact rational arithmetic /
     `decide` that `val_0 = 51 / 100 > 1 / 2` flips below `1 / 2` (`104467533 / 209715200 < 1/2`)
     at `β = 1 / 128 < 4^{-3}`, refuting naive `4^{-n}` extrapolation to `D > 2`.

## Prior-Art Credit

This formalization complements without duplicating:
- `https://github.com/google-deepmind/formal-papers` (`AbsorbingGame/*`, `MarkovGame/*`,
  `UniqueSinkOrientation/*`);
- `https://github.com/facebookresearch/atlas-lean` (`FixedSumStochasticGame.lean`,
  `PartialObservationStochasticGamesWanted.lean`);
- `Mintpath/kw-games-lean`.
-/

set_option autoImplicit false

namespace PNP.CondonSSGStoppingContractionCore

open scoped BigOperators NNReal ENNReal
open Filter Topology Matrix

/-! ## Section 1: Binary `1/2`-Chance & General Denominator-`D` Simple Stochastic Games -/

/-- Classification of non-sink vertices in a turn-based Simple Stochastic Game. -/
inductive SSGNodeKind where
  -- Maximizing player (`Player 0` / `Max`) node.
  | max
  -- Minimizing player (`Player 1` / `Min`) node.
  | min
  -- Probabilistic chance (`Nature` / `Avg`) node.
  | avg
  deriving DecidableEq, Repr

/-- Target of a transition in an `n`-non-sink-vertex Simple Stochastic Game (`0`-sink, `1`-sink,
or non-sink vertex `Fin n`). -/
inductive SSGTarget (n : Nat) where
  -- Terminal sink with payoff `0`.
  | sink0
  -- Terminal sink with payoff `1`.
  | sink1
  -- Non-sink vertex `v : Fin n`.
  | node (v : Fin n)
  deriving DecidableEq, Repr

instance instFintypeSSGTarget (n : Nat) : Fintype (SSGTarget n) where
  elems := {.sink0, .sink1} ∪ (Finset.univ.map ⟨SSGTarget.node, fun _ _ h => by cases h; rfl⟩)
  complete x := by
    cases x with
    | sink0 => simp
    | sink1 => simp
    | node v => exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩)

/-- Standard Condon `'92` binary-outdegree Simple Stochastic Game with `n` non-sink vertices:
every vertex is `max`, `min`, or uniform `1/2`-chance (`avg`), with two outgoing edges
`(left, right)` into `{sink0, sink1} ∪ Fin n`. -/
structure SimpleStochasticGame (n : Nat) where
  -- Vertex ownership / chance classification.
  kind : Fin n → SSGNodeKind
  -- First outgoing transition (`false` branch / `1/2` weight).
  left : Fin n → SSGTarget n
  -- Second outgoing transition (`true` branch / `1/2` weight).
  right : Fin n → SSGTarget n

/-- General finite-outdegree Simple Stochastic Game with `n` non-sink vertices and integer
chance numerators over a positive common denominator `D ≥ 1`. -/
structure WeightedChanceSSG (n D : Nat) where
  -- Positivity of the common chance denominator `D`.
  hD : 0 < D
  -- Vertex ownership / chance classification.
  kind : Fin n → SSGNodeKind
  -- Non-empty list of legal outgoing targets for `max` and `min` nodes.
  succs : Fin n → List (SSGTarget n)
  -- Every vertex has at least one legal successor.
  succs_nonempty : ∀ v, succs v ≠ []
  -- Integer numerator `probNum v t` giving transition probability `probNum v t / D` at
  -- chance (`avg`) vertices.
  probNum : Fin n → SSGTarget n → Nat
  -- Chance numerators sum to `D` at every `avg` vertex.
  probSum : ∀ v, kind v = .avg → (∑ t : SSGTarget n, probNum v t) = D

/-- Helper indicator adding `1` when `t₁ = t₂`. -/
def targetWeight2 {n : Nat} (t₁ t₂ : SSGTarget n) : Nat :=
  if t₁ = t₂ then 1 else 0

/-- Sum of `targetWeight2 t₀ t` over `t : SSGTarget n` equals `1`. -/
theorem sum_targetWeight2 {n : Nat} (t₀ : SSGTarget n) :
    (∑ t : SSGTarget n, targetWeight2 t₀ t) = 1 := by
  simp only [targetWeight2, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Embeds any binary `1/2`-chance `SimpleStochasticGame n` into `WeightedChanceSSG n 2` with
common denominator `D = 2`. -/
def SimpleStochasticGame.toWeighted {n : Nat} (G : SimpleStochasticGame n) :
    WeightedChanceSSG n 2 where
  hD := by decide
  kind := G.kind
  succs v := [G.left v, G.right v]
  succs_nonempty _ := by simp
  probNum v t := targetWeight2 (G.left v) t + targetWeight2 (G.right v) t
  probSum v _ := by
    rw [Finset.sum_add_distrib, sum_targetWeight2, sum_targetWeight2]

/-! ## Section 2: Bellman Operators & Unperturbed `β = 0` Continuum Guard -/

/-- Evaluates a target `t : SSGTarget n` against a rational vertex valuation `x : Fin n → ℚ`. -/
def evalTargetQ {n : Nat} (x : Fin n → ℚ) : SSGTarget n → ℚ
  | .sink0 => 0
  | .sink1 => 1
  | .node v => x v

/-- Evaluates a target `t : SSGTarget n` against a real vertex valuation `x : Fin n → ℝ`. -/
def evalTargetR {n : Nat} (x : Fin n → ℝ) : SSGTarget n → ℝ
  | .sink0 => 0
  | .sink1 => 1
  | .node v => x v

/-- One-step unperturbed Bellman value at vertex `v` over `ℚ`. -/
def unperturbedStepQ {n : Nat} (G : SimpleStochasticGame n) (x : Fin n → ℚ) (v : Fin n) : ℚ :=
  match G.kind v with
  | .max => max (evalTargetQ x (G.left v)) (evalTargetQ x (G.right v))
  | .min => min (evalTargetQ x (G.left v)) (evalTargetQ x (G.right v))
  | .avg => (evalTargetQ x (G.left v) + evalTargetQ x (G.right v)) / 2

/-- One-step unperturbed Bellman value at vertex `v` over `ℝ`. -/
noncomputable def unperturbedStepR {n : Nat} (G : SimpleStochasticGame n) (x : Fin n → ℝ)
    (v : Fin n) : ℝ :=
  match G.kind v with
  | .max => max (evalTargetR x (G.left v)) (evalTargetR x (G.right v))
  | .min => min (evalTargetR x (G.left v)) (evalTargetR x (G.right v))
  | .avg => (evalTargetR x (G.left v) + evalTargetR x (G.right v)) / 2

/-- `β`-halting Bellman operator `T_β` for `SimpleStochasticGame n` over `ℚ` (at every non-sink
vertex, the game halts to `sink0` with probability `β` and transitions normally with
probability `1 - β`). -/
def bellmanOpQ {n : Nat} (G : SimpleStochasticGame n) (β : ℚ) (x : Fin n → ℚ) (v : Fin n) : ℚ :=
  (1 - β) * unperturbedStepQ G x v

/-- `β`-halting Bellman operator `T_β` for `SimpleStochasticGame n` over `ℝ`. -/
noncomputable def bellmanOpR {n : Nat} (G : SimpleStochasticGame n) (β : ℝ) (x : Fin n → ℝ)
    (v : Fin n) : ℝ :=
  (1 - β) * unperturbedStepR G x v

/-- Maximum of a non-empty list of rationals (`0` on `[]`). -/
def listMaxQ : List ℚ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: bs => max a (listMaxQ (b :: bs))

/-- Minimum of a non-empty list of rationals (`0` on `[]`). -/
def listMinQ : List ℚ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: bs => min a (listMinQ (b :: bs))

/-- Maximum of a non-empty list of reals (`0` on `[]`). -/
noncomputable def listMaxR : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | a :: b :: bs => max a (listMaxR (b :: bs))

/-- Minimum of a non-empty list of reals (`0` on `[]`). -/
noncomputable def listMinR : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | a :: b :: bs => min a (listMinR (b :: bs))

/-- One-step unperturbed Bellman value at vertex `v` for `WeightedChanceSSG n D` over `ℚ`. -/
def weightedStepQ {n D : Nat} (G : WeightedChanceSSG n D) (x : Fin n → ℚ) (v : Fin n) : ℚ :=
  match G.kind v with
  | .max => listMaxQ ((G.succs v).map (evalTargetQ x))
  | .min => listMinQ ((G.succs v).map (evalTargetQ x))
  | .avg => (∑ t : SSGTarget n, ((G.probNum v t : ℚ) / (D : ℚ)) * evalTargetQ x t)

/-- One-step unperturbed Bellman value at vertex `v` for `WeightedChanceSSG n D` over `ℝ`. -/
noncomputable def weightedStepR {n D : Nat} (G : WeightedChanceSSG n D) (x : Fin n → ℝ)
    (v : Fin n) : ℝ :=
  match G.kind v with
  | .max => listMaxR ((G.succs v).map (evalTargetR x))
  | .min => listMinR ((G.succs v).map (evalTargetR x))
  | .avg => (∑ t : SSGTarget n, ((G.probNum v t : ℝ) / (D : ℝ)) * evalTargetR x t)

/-- `β`-halting Bellman operator for `WeightedChanceSSG n D` over `ℚ`. -/
def weightedBellmanOpQ {n D : Nat} (G : WeightedChanceSSG n D) (β : ℚ) (x : Fin n → ℚ)
    (v : Fin n) : ℚ :=
  (1 - β) * weightedStepQ G x v

/-- `β`-halting Bellman operator for `WeightedChanceSSG n D` over `ℝ`. -/
noncomputable def weightedBellmanOpR {n D : Nat} (G : WeightedChanceSSG n D) (β : ℝ)
    (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  (1 - β) * weightedStepR G x v

/-- Canonical `Max ↔ Min` cycle `SimpleStochasticGame 2` witnessing the unperturbed `β = 0`
fixed-point continuum: `v₀` (`max`) chooses between `node 1` and `sink0`, while `v₁` (`min`)
chooses between `node 0` and `sink1`. -/
def maxMinCycleGame : SimpleStochasticGame 2 where
  kind v := if v.val = 0 then .max else .min
  left v := if v.val = 0 then .node 1 else .node 0
  right v := if v.val = 0 then .sink0 else .sink1

/-- **Unperturbed `β = 0` Continuum Guard (`unperturbed_beta_zero_continuum_guard`):**
At `β = 0`, **every** constant vector `fun _ : Fin 2 => c` with `c ∈ [0, 1]` (over both `ℝ`
and `ℚ`) is an exact fixed point of `T_0` on `maxMinCycleGame`, proving that unperturbed `SSG`
fixed-point uniqueness fails across the entire `[0, 1]` continuum. -/
theorem unperturbed_beta_zero_continuum_guard :
    (∀ c : ℝ, 0 ≤ c → c ≤ 1 → bellmanOpR maxMinCycleGame 0 (fun _ => c) = fun _ => c) ∧
    (∀ c : ℚ, 0 ≤ c → c ≤ 1 → bellmanOpQ maxMinCycleGame 0 (fun _ => c) = fun _ => c) ∧
    (∀ c₁ c₂ : ℝ, c₁ ≠ c₂ → (fun _ : Fin 2 => c₁) ≠ (fun _ : Fin 2 => c₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc0 hc1
    funext v
    fin_cases v
    · simp [bellmanOpR, unperturbedStepR, maxMinCycleGame, evalTargetR, max_eq_left hc0]
    · simp [bellmanOpR, unperturbedStepR, maxMinCycleGame, evalTargetR, min_eq_left hc1]
  · intro c hc0 hc1
    funext v
    fin_cases v
    · simp [bellmanOpQ, unperturbedStepQ, maxMinCycleGame, evalTargetQ, max_eq_left hc0]
    · simp [bellmanOpQ, unperturbedStepQ, maxMinCycleGame, evalTargetQ, min_eq_left hc1]
  · intro c₁ c₂ hne heq
    exact hne (congrFun heq 0)

/-! ## Section 3: Stopping `β`-Contraction & Banach Fixed-Point Uniqueness -/

/-- Monotonicity of `evalTargetR` on `[0, 1]` preservation. -/
theorem evalTargetR_in_unit_box {n : Nat} {x : Fin n → ℝ} (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (t : SSGTarget n) : 0 ≤ evalTargetR x t ∧ evalTargetR x t ≤ 1 := by
  cases t with
  | sink0 => exact ⟨le_rfl, zero_le_one⟩
  | sink1 => exact ⟨zero_le_one, le_rfl⟩
  | node v => exact hx v

/-- Monotonicity of `evalTargetQ` on `[0, 1]` preservation. -/
theorem evalTargetQ_in_unit_box {n : Nat} {x : Fin n → ℚ} (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (t : SSGTarget n) : 0 ≤ evalTargetQ x t ∧ evalTargetQ x t ≤ 1 := by
  cases t with
  | sink0 => exact ⟨le_rfl, zero_le_one⟩
  | sink1 => exact ⟨zero_le_one, le_rfl⟩
  | node v => exact hx v

/-- `bellmanOpR G β` preserves `[0, 1]^n` whenever `0 ≤ β ≤ 1`. -/
theorem bellmanOpR_maps_unit_box {n : Nat} (G : SimpleStochasticGame n) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {x : Fin n → ℝ} (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) :
    ∀ v, 0 ≤ bellmanOpR G β x v ∧ bellmanOpR G β x v ≤ 1 := by
  intro v
  have h1β0 : 0 ≤ 1 - β := by linarith
  have h1β1 : 1 - β ≤ 1 := by linarith
  have hstep : 0 ≤ unperturbedStepR G x v ∧ unperturbedStepR G x v ≤ 1 := by
    have hl := evalTargetR_in_unit_box hx (G.left v)
    have hr := evalTargetR_in_unit_box hx (G.right v)
    cases hk : G.kind v <;> simp only [unperturbedStepR, hk]
    · exact ⟨le_max_of_le_left hl.1, max_le hl.2 hr.2⟩
    · exact ⟨le_min hl.1 hr.1, min_le_of_left_le hl.2⟩
    · constructor <;> linarith
  refine ⟨mul_nonneg h1β0 hstep.1, ?_⟩
  calc (1 - β) * unperturbedStepR G x v
      ≤ (1 - β) * 1 := mul_le_mul_of_nonneg_left hstep.2 h1β0
    _ ≤ 1 := by linarith

/-- `bellmanOpQ G β` preserves `[0, 1]^n` whenever `0 ≤ β ≤ 1`. -/
theorem bellmanOpQ_maps_unit_box {n : Nat} (G : SimpleStochasticGame n) {β : ℚ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {x : Fin n → ℚ} (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) :
    ∀ v, 0 ≤ bellmanOpQ G β x v ∧ bellmanOpQ G β x v ≤ 1 := by
  intro v
  have h1β0 : 0 ≤ 1 - β := by linarith
  have hstep : 0 ≤ unperturbedStepQ G x v ∧ unperturbedStepQ G x v ≤ 1 := by
    have hl := evalTargetQ_in_unit_box hx (G.left v)
    have hr := evalTargetQ_in_unit_box hx (G.right v)
    cases hk : G.kind v <;> simp only [unperturbedStepQ, hk]
    · exact ⟨le_max_of_le_left hl.1, max_le hl.2 hr.2⟩
    · exact ⟨le_min hl.1 hr.1, min_le_of_left_le hl.2⟩
    · constructor <;> linarith
  refine ⟨mul_nonneg h1β0 hstep.1, ?_⟩
  calc (1 - β) * unperturbedStepQ G x v
      ≤ (1 - β) * 1 := mul_le_mul_of_nonneg_left hstep.2 h1β0
    _ ≤ 1 := by linarith

private theorem abs_max_sub_max_le_R (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have ha : |a₁ - a₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_left _ _
  have hb : |b₁ - b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_right _ _
  rw [abs_le] at ha hb ⊢
  constructor
  · have hmax : max a₂ b₂ ≤ max a₁ b₁ + max |a₁ - a₂| |b₁ - b₂| :=
      max_le (by linarith [le_max_left a₁ b₁]) (by linarith [le_max_right a₁ b₁])
    linarith
  · have hmax : max a₁ b₁ ≤ max a₂ b₂ + max |a₁ - a₂| |b₁ - b₂| :=
      max_le (by linarith [le_max_left a₂ b₂]) (by linarith [le_max_right a₂ b₂])
    linarith

private theorem abs_min_sub_min_le_R (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have ha : |a₁ - a₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_left _ _
  have hb : |b₁ - b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_right _ _
  rw [abs_le] at ha hb ⊢
  constructor
  · have hmin : min a₂ b₂ - max |a₁ - a₂| |b₁ - b₂| ≤ min a₁ b₁ :=
      le_min (by linarith [min_le_left a₂ b₂]) (by linarith [min_le_right a₂ b₂])
    linarith
  · have hmin : min a₁ b₁ - max |a₁ - a₂| |b₁ - b₂| ≤ min a₂ b₂ :=
      le_min (by linarith [min_le_left a₁ b₁]) (by linarith [min_le_right a₁ b₁])
    linarith

/-- Target-wise difference `|evalTargetR x t - evalTargetR y t| ≤ dist x y` (`0` at sinks). -/
theorem abs_evalTargetR_sub_le {n : Nat} (x y : Fin n → ℝ) (t : SSGTarget n) :
    |evalTargetR x t - evalTargetR y t| ≤ dist x y := by
  cases t with
  | sink0 => simp [evalTargetR, dist_nonneg]
  | sink1 => simp [evalTargetR, dist_nonneg]
  | node v =>
      simpa [evalTargetR, Real.dist_eq] using (dist_le_pi_dist x y v)

/-- Coordinatewise `ℓ_∞` Lipschitz bound for `bellmanOpR G β` over `ℝ`. -/
theorem abs_bellmanOpR_sub_le {n : Nat} (G : SimpleStochasticGame n) {β : ℝ}
    (hβ1 : β ≤ 1) (x y : Fin n → ℝ) (v : Fin n) :
    |bellmanOpR G β x v - bellmanOpR G β y v| ≤ (1 - β) * dist x y := by
  have h1β : 0 ≤ 1 - β := by linarith
  have hl := abs_evalTargetR_sub_le x y (G.left v)
  have hr := abs_evalTargetR_sub_le x y (G.right v)
  have hstep : |unperturbedStepR G x v - unperturbedStepR G y v| ≤ dist x y := by
    cases hk : G.kind v <;> simp only [unperturbedStepR, hk]
    · exact le_trans (abs_max_sub_max_le_R _ _ _ _) (max_le hl hr)
    · exact le_trans (abs_min_sub_min_le_R _ _ _ _) (max_le hl hr)
    · have havg : |(evalTargetR x (G.left v) + evalTargetR x (G.right v)) / 2 -
          (evalTargetR y (G.left v) + evalTargetR y (G.right v)) / 2| =
          |(evalTargetR x (G.left v) - evalTargetR y (G.left v)) +
           (evalTargetR x (G.right v) - evalTargetR y (G.right v))| / 2 := by
        rw [← abs_two]; rw [← abs_div]; congr 1; ring
      rw [havg]
      have htri := abs_add_le (evalTargetR x (G.left v) - evalTargetR y (G.left v))
        (evalTargetR x (G.right v) - evalTargetR y (G.right v))
      linarith
  have heq : bellmanOpR G β x v - bellmanOpR G β y v =
      (1 - β) * (unperturbedStepR G x v - unperturbedStepR G y v) := by
    simp only [bellmanOpR]; ring
  rw [heq, abs_mul, abs_of_nonneg h1β]
  exact mul_le_mul_of_nonneg_left hstep h1β

/-- **Stopping `β`-Contraction & Banach Fixed-Point Uniqueness (`bellmanOpR_contractingWith`):**
For every `SimpleStochasticGame n` and `0 < β ≤ 1`:
1. `bellmanOpR G β` is `ContractingWith ⟨1 - β, ...⟩` on `Fin n → ℝ` (`ℓ_∞` metric);
2. There exists a **unique** fixed point `vStar : Fin n → ℝ` (`bellmanOpR G β vStar = vStar`),
   lying in `[0, 1]^n`, with geometric convergence from `0` at rate `(1 - β)^k`. -/
theorem bellmanOpR_contractingWith {n : Nat} (G : SimpleStochasticGame n) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ContractingWith ⟨1 - β, by linarith⟩ (bellmanOpR G β) ∧
    (∃! vStar : Fin n → ℝ, bellmanOpR G β vStar = vStar) ∧
    (∃ vStar : Fin n → ℝ,
      bellmanOpR G β vStar = vStar ∧
      (∀ v, 0 ≤ vStar v ∧ vStar v ≤ 1) ∧
      Tendsto (fun k => (bellmanOpR G β)^[k] (fun _ => 0)) atTop (𝓝 vStar) ∧
      ∀ k : ℕ, dist ((bellmanOpR G β)^[k] (fun _ => 0)) vStar ≤
        dist (fun _ : Fin n => (0 : ℝ)) (bellmanOpR G β (fun _ => 0)) * (1 - β) ^ k / β) := by
  have h1β0 : 0 ≤ 1 - β := by linarith
  let K : ℝ≥0 := ⟨1 - β, h1β0⟩
  have hKlt : K < 1 := by change (1 - β : ℝ) < 1; linarith
  have hLip : LipschitzWith K (bellmanOpR G β) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (bellmanOpR G β x) (bellmanOpR G β y) ≤ (1 - β) * dist x y
    rw [dist_pi_le_iff (mul_nonneg h1β0 dist_nonneg)]
    intro v
    simpa [Real.dist_eq] using abs_bellmanOpR_sub_le G hβ1 x y v
  have hContr : ContractingWith K (bellmanOpR G β) := ⟨hKlt, hLip⟩
  have hex := hContr.exists_fixedPoint (fun _ => (0 : ℝ)) (edist_ne_top _ _)
  obtain ⟨vStar, hvFix, hvTend, hvRate⟩ := hex
  have hvEq : bellmanOpR G β vStar = vStar := hvFix.eq
  have hvBox : ∀ v, 0 ≤ vStar v ∧ vStar v ≤ 1 := by
    have hIterBox : ∀ k : ℕ, ∀ v,
        0 ≤ ((bellmanOpR G β)^[k] (fun _ => 0)) v ∧
        ((bellmanOpR G β)^[k] (fun _ => 0)) v ≤ 1 := by
      intro k
      induction k with
      | zero => intro _; exact ⟨le_rfl, zero_le_one⟩
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact bellmanOpR_maps_unit_box G (le_of_lt hβ0) hβ1 ih
    intro v
    have hLimV : Tendsto (fun k => ((bellmanOpR G β)^[k] (fun _ => 0)) v) atTop (𝓝 (vStar v)) :=
      (tendsto_pi_nhds.mp hvTend) v
    refine ⟨ge_of_tendsto hLimV (Eventually.of_forall fun k => (hIterBox k v).1),
      le_of_tendsto hLimV (Eventually.of_forall fun k => (hIterBox k v).2)⟩
  have hUnique : ∃! vStar : Fin n → ℝ, bellmanOpR G β vStar = vStar := by
    refine ⟨vStar, hvEq, fun y hy => ?_⟩
    have hdisj := hContr.eq_or_edist_eq_top_of_fixedPoints hy hvFix
    rcases hdisj with rfl | htop
    · rfl
    · exact False.elim (edist_ne_top y vStar htop)
  have hRateReal : ∀ k : ℕ, dist ((bellmanOpR G β)^[k] (fun _ => 0)) vStar ≤
      dist (fun _ : Fin n => (0 : ℝ)) (bellmanOpR G β (fun _ => 0)) * (1 - β) ^ k / β := by
    intro k
    have hr := hvRate k
    let B : ℝ≥0 := ⟨β, le_of_lt hβ0⟩
    have hKB : 1 - K = B := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (by change 1 - β ≤ 1; linarith)]
      change (1 : ℝ) - (1 - β) = β
      ring
    have hsub : (1 : ℝ≥0∞) - (K : ℝ≥0∞) = (B : ℝ≥0∞) := by
      rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hKB
    have h1 : edist ((bellmanOpR G β)^[k] (fun _ => 0)) vStar ≤
        edist (fun _ : Fin n => (0 : ℝ)) (bellmanOpR G β (fun _ => 0)) * (K : ℝ≥0∞) ^ k /
          (B : ℝ≥0∞) := by
      simpa [hsub] using hr
    have hBne : (B : ℝ≥0∞) ≠ 0 := by
      intro hz
      have hB0 : B = 0 := ENNReal.coe_eq_zero.mp hz
      have hβz : β = 0 := congrArg Subtype.val hB0
      exact ne_of_gt hβ0 hβz
    have h2 := ENNReal.toReal_mono (by
      apply ENNReal.div_ne_top
        (ENNReal.mul_ne_top (edist_ne_top _ _) (ENNReal.pow_ne_top ENNReal.coe_ne_top))
      exact hBne) h1
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal, ENNReal.coe_toReal] at h2
    have hKreal : (K : ℝ) = 1 - β := rfl
    have hBreal : (B : ℝ) = β := rfl
    simpa [dist_edist, hKreal, hBreal] using h2
  exact ⟨hContr, hUnique, ⟨vStar, hvEq, hvBox, hvTend, hRateReal⟩⟩

private theorem listMaxR_sub_le (xs ys : List ℝ) (hlen : xs.length = ys.length)
    {d : ℝ} (hd : 0 ≤ d) (hxy : ∀ i (hx : i < xs.length) (hy : i < ys.length), |xs[i] - ys[i]| ≤ d) :
    |listMaxR xs - listMaxR ys| ≤ d := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [listMaxR, hd]
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases ys with
      | nil => simp at hlen
      | cons b bs =>
          cases as with
          | nil =>
              cases bs with
              | nil => simpa [listMaxR] using hxy 0 (by simp) (by simp)
              | cons _ _ => simp at hlen
          | cons a2 as2 =>
              cases bs with
              | nil => simp at hlen
              | cons b2 bs2 =>
                  simp only [listMaxR]
                  have hhead : |a - b| ≤ d := hxy 0 (by simp) (by simp)
                  have hlen' : (a2 :: as2).length = (b2 :: bs2).length := by
                    simp only [List.length_cons] at hlen
                    exact Nat.succ_injective hlen
                  have htail : |listMaxR (a2 :: as2) - listMaxR (b2 :: bs2)| ≤ d :=
                    ih (b2 :: bs2) hlen' fun i hx hy =>
                      hxy (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)
                  exact le_trans (abs_max_sub_max_le_R _ _ _ _) (max_le hhead htail)

private theorem listMinR_sub_le (xs ys : List ℝ) (hlen : xs.length = ys.length)
    {d : ℝ} (hd : 0 ≤ d) (hxy : ∀ i (hx : i < xs.length) (hy : i < ys.length), |xs[i] - ys[i]| ≤ d) :
    |listMinR xs - listMinR ys| ≤ d := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [listMinR, hd]
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases ys with
      | nil => simp at hlen
      | cons b bs =>
          cases as with
          | nil =>
              cases bs with
              | nil => simpa [listMinR] using hxy 0 (by simp) (by simp)
              | cons _ _ => simp at hlen
          | cons a2 as2 =>
              cases bs with
              | nil => simp at hlen
              | cons b2 bs2 =>
                  simp only [listMinR]
                  have hhead : |a - b| ≤ d := hxy 0 (by simp) (by simp)
                  have hlen' : (a2 :: as2).length = (b2 :: bs2).length := by
                    simp only [List.length_cons] at hlen
                    exact Nat.succ_injective hlen
                  have htail : |listMinR (a2 :: as2) - listMinR (b2 :: bs2)| ≤ d :=
                    ih (b2 :: bs2) hlen' fun i hx hy =>
                      hxy (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)
                  exact le_trans (abs_min_sub_min_le_R _ _ _ _) (max_le hhead htail)

/-- **General Denominator-`D` Stopping Contraction (`weightedBellmanOpR_contractingWith`):**
For every `WeightedChanceSSG n D` and `0 < β ≤ 1`, `weightedBellmanOpR G β` is a
`(1 - β)`-contraction on `Fin n → ℝ` with a unique fixed point. -/
theorem weightedBellmanOpR_contractingWith {n D : Nat} (G : WeightedChanceSSG n D) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ContractingWith ⟨1 - β, by linarith⟩ (weightedBellmanOpR G β) ∧
    (∃! vStar : Fin n → ℝ, weightedBellmanOpR G β vStar = vStar) := by
  have h1β0 : 0 ≤ 1 - β := by linarith
  let K : ℝ≥0 := ⟨1 - β, h1β0⟩
  have hKlt : K < 1 := by change (1 - β : ℝ) < 1; linarith
  have hLip : LipschitzWith K (weightedBellmanOpR G β) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (weightedBellmanOpR G β x) (weightedBellmanOpR G β y) ≤ (1 - β) * dist x y
    rw [dist_pi_le_iff (mul_nonneg h1β0 dist_nonneg)]
    intro v
    have hstep : |weightedStepR G x v - weightedStepR G y v| ≤ dist x y := by
      cases hk : G.kind v with
      | max =>
          simp only [weightedStepR, hk]
          apply listMaxR_sub_le _ _ (by simp) dist_nonneg
          intro i hx hy
          simp only [List.getElem_map]
          exact abs_evalTargetR_sub_le x y _
      | min =>
          simp only [weightedStepR, hk]
          apply listMinR_sub_le _ _ (by simp) dist_nonneg
          intro i hx hy
          simp only [List.getElem_map]
          exact abs_evalTargetR_sub_le x y _
      | avg =>
          simp only [weightedStepR, hk]
          rw [← Finset.sum_sub_distrib]
          calc |∑ t : SSGTarget n, (((G.probNum v t : ℝ) / (D : ℝ)) * evalTargetR x t -
                  ((G.probNum v t : ℝ) / (D : ℝ)) * evalTargetR y t)|
              ≤ ∑ t : SSGTarget n, |((G.probNum v t : ℝ) / (D : ℝ)) *
                  (evalTargetR x t - evalTargetR y t)| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun t _ => ?_)
                rw [← mul_sub]
            _ ≤ ∑ t : SSGTarget n, ((G.probNum v t : ℝ) / (D : ℝ)) * dist x y := by
                refine Finset.sum_le_sum fun t _ => ?_
                have hp : 0 ≤ (G.probNum v t : ℝ) / (D : ℝ) := by positivity
                rw [abs_mul, abs_of_nonneg hp]
                exact mul_le_mul_of_nonneg_left (abs_evalTargetR_sub_le x y t) hp
            _ = (∑ t : SSGTarget n, (G.probNum v t : ℝ) / (D : ℝ)) * dist x y := by
                rw [Finset.sum_mul]
            _ = dist x y := by
                have hDpos : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt G.hD)
                have hsum : (∑ t : SSGTarget n, (G.probNum v t : ℝ) / (D : ℝ)) = 1 := by
                  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
                  have hs : (∑ t : SSGTarget n, (G.probNum v t : ℝ)) = (D : ℝ) := by
                    exact_mod_cast G.probSum v hk
                  rw [hs, mul_inv_cancel₀ hDpos]
                rw [hsum, one_mul]
    have heq : weightedBellmanOpR G β x v - weightedBellmanOpR G β y v =
        (1 - β) * (weightedStepR G x v - weightedStepR G y v) := by
      simp only [weightedBellmanOpR]; ring
    change dist (weightedBellmanOpR G β x v) (weightedBellmanOpR G β y v) ≤ (1 - β) * dist x y
    rw [Real.dist_eq, heq, abs_mul, abs_of_nonneg h1β0]
    exact mul_le_mul_of_nonneg_left hstep h1β0
  have hContr : ContractingWith K (weightedBellmanOpR G β) := ⟨hKlt, hLip⟩
  obtain ⟨vStar, hvFix, _, _⟩ := hContr.exists_fixedPoint (fun _ => (0 : ℝ)) (edist_ne_top _ _)
  refine ⟨hContr, ⟨vStar, hvFix.eq, fun y hy => ?_⟩⟩
  rcases hContr.eq_or_edist_eq_top_of_fixedPoints hy hvFix with rfl | htop
  · rfl
  · exact False.elim (edist_ne_top y vStar htop)

/-- Rational `ℓ_∞` uniqueness: for `0 < β ≤ 1`, `bellmanOpQ G β` has at most one fixed point. -/
theorem bellmanOpQ_unique_fixedPoint {n : Nat} (G : SimpleStochasticGame n) {β : ℚ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {x y : Fin n → ℚ}
    (hx : bellmanOpQ G β x = x) (hy : bellmanOpQ G β y = y) : x = y := by
  have hxR : bellmanOpR G (β : ℝ) (fun v => (x v : ℝ)) = (fun v => (x v : ℝ)) := by
    funext v
    have hv := congrFun hx v
    have hstep : (unperturbedStepQ G x v : ℝ) = unperturbedStepR G (fun w => (x w : ℝ)) v := by
      have ht : ∀ t, (evalTargetQ x t : ℝ) = evalTargetR (fun w => (x w : ℝ)) t := fun t => by
        cases t <;> simp [evalTargetQ, evalTargetR]
      cases hk : G.kind v <;> simp [unperturbedStepQ, unperturbedStepR, hk, ht]
    calc bellmanOpR G (β : ℝ) (fun w => (x w : ℝ)) v
        = (1 - (β : ℝ)) * (unperturbedStepQ G x v : ℝ) := by simp [bellmanOpR, hstep]
      _ = ((bellmanOpQ G β x v : ℚ) : ℝ) := by simp [bellmanOpQ]
      _ = (x v : ℝ) := by rw [hv]
  have hyR : bellmanOpR G (β : ℝ) (fun v => (y v : ℝ)) = (fun v => (y v : ℝ)) := by
    funext v
    have hv := congrFun hy v
    have hstep : (unperturbedStepQ G y v : ℝ) = unperturbedStepR G (fun w => (y w : ℝ)) v := by
      have ht : ∀ t, (evalTargetQ y t : ℝ) = evalTargetR (fun w => (y w : ℝ)) t := fun t => by
        cases t <;> simp [evalTargetQ, evalTargetR]
      cases hk : G.kind v <;> simp [unperturbedStepQ, unperturbedStepR, hk, ht]
    calc bellmanOpR G (β : ℝ) (fun w => (y w : ℝ)) v
        = (1 - (β : ℝ)) * (unperturbedStepQ G y v : ℝ) := by simp [bellmanOpR, hstep]
      _ = ((bellmanOpQ G β y v : ℚ) : ℝ) := by simp [bellmanOpQ]
      _ = (y v : ℝ) := by rw [hv]
  obtain ⟨_, ⟨vStar, _, huniq⟩, _⟩ :=
    bellmanOpR_contractingWith G (Rat.cast_pos.mpr hβ0) (by exact_mod_cast hβ1 : (β : ℝ) ≤ 1)
  have heqR : (fun v => (x v : ℝ)) = (fun v => (y v : ℝ)) :=
    (huniq _ hxR).trans (huniq _ hyR).symm
  funext v
  exact_mod_cast congrFun heqR v

/-! ## Section 4: M-Matrix Determinant Bounds, `4^{-n}` Value Gap, & Mandatory Threshold Guards -/

/-- Substochastic M-matrix predicate on `M : Matrix (Fin n) (Fin n) ℚ`:
off-diagonal entries are nonpositive, diagonal entries are `≤ 1`, and row sums are nonnegative. -/
def IsSubStochMMatrix {n : Nat} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  (∀ i j, i ≠ j → M i j ≤ 0) ∧
  (∀ i, M i i ≤ 1) ∧
  (∀ i, 0 ≤ ∑ j : Fin n, M i j)

private theorem mMatrix_diag_nonneg {n : Nat} {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : IsSubStochMMatrix M) (i : Fin n) : 0 ≤ M i i := by
  have hsum := hM.2.2 i
  have hsplit : (∑ j : Fin n, M i j) = M i i + ∑ j ∈ Finset.univ.erase i, M i j :=
    (Finset.add_sum_erase Finset.univ (fun j => M i j) (Finset.mem_univ i)).symm
  have hoff : ∑ j ∈ Finset.univ.erase i, M i j ≤ 0 :=
    Finset.sum_nonpos fun j hj => hM.1 i j (Finset.ne_of_mem_erase hj).symm
  linarith

private theorem isSubStochMMatrix_from_substoch {n : Nat} (P : Matrix (Fin n) (Fin n) ℚ)
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j : Fin n, P i j ≤ 1) :
    IsSubStochMMatrix ((1 : Matrix (Fin n) (Fin n) ℚ) - P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte, zero_sub]
    linarith [hP0 i j]
  · intro i
    simp only [Matrix.sub_apply, Matrix.one_apply_eq]
    linarith [hP0 i i]
  · intro i
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linarith [hP1 i]

/-- **Schur-Complement M-Matrix Determinant Bound (`substochastic_mMatrix_det_bounds`):**
Every substochastic M-matrix `M : Matrix (Fin n) (Fin n) ℚ` satisfies `0 ≤ M.det ∧ M.det ≤ 1`. -/
theorem substochastic_mMatrix_det_bounds :
    ∀ {n : Nat} (M : Matrix (Fin n) (Fin n) ℚ),
      IsSubStochMMatrix M → 0 ≤ M.det ∧ M.det ≤ 1
  | 0, _, _ => by simp
  | n + 1, M, hM => by
      have h00 : 0 ≤ M 0 0 := mMatrix_diag_nonneg hM 0
      have h00_le : M 0 0 ≤ 1 := hM.2.1 0
      rcases eq_or_lt_of_le h00 with hzero | hpos
      · have hrow0 : ∀ j : Fin (n + 1), M 0 j = 0 := by
          have hsum0 : (∑ j : Fin (n + 1), M 0 j) =
              M 0 0 + ∑ j ∈ Finset.univ.erase 0, M 0 j :=
            (Finset.add_sum_erase Finset.univ (fun j => M 0 j) (Finset.mem_univ 0)).symm
          have hsum_nonneg : 0 ≤ ∑ j : Fin (n + 1), M 0 j := hM.2.2 0
          have hoff : ∑ j ∈ Finset.univ.erase 0, M 0 j ≤ 0 :=
            Finset.sum_nonpos fun j hj => hM.1 0 j (Finset.ne_of_mem_erase hj).symm
          have hoff0 : ∑ j ∈ Finset.univ.erase 0, M 0 j = 0 := by linarith
          intro j
          rcases eq_or_ne j 0 with rfl | hj0
          · exact hzero.symm
          · have hmem : j ∈ Finset.univ.erase 0 := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
            have hle0 : M 0 j ≤ 0 := hM.1 0 j hj0.symm
            have hge0 : 0 ≤ M 0 j := by
              have hsplit_j : (∑ k ∈ Finset.univ.erase 0, M 0 k) =
                  M 0 j + ∑ k ∈ (Finset.univ.erase 0).erase j, M 0 k :=
                (Finset.add_sum_erase (Finset.univ.erase 0) (fun k => M 0 k) hmem).symm
              have hrest : ∑ k ∈ (Finset.univ.erase 0).erase j, M 0 k ≤ 0 :=
                Finset.sum_nonpos fun k hk =>
                  hM.1 0 k (Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2).symm
              linarith
            linarith
        have hdet0 : M.det = 0 := by
          rw [Matrix.det_succ_row_zero]
          simp [hrow0]
        rw [hdet0]
        exact ⟨le_rfl, zero_le_one⟩
      · let c : Fin (n + 1) → ℚ := fun i => if i = 0 then 0 else M i 0 / M 0 0
        let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
          fun i j => if i = 0 then M 0 j else M i j - (M i 0 / M 0 0) * M 0 j
        have hdet_eq : M.det = M'.det := by
          apply Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c])
          intro i j
          by_cases hi : i = 0
          · subst hi; simp [M', c]
          · simp [M', c, hi]
        let S : Matrix (Fin n) (Fin n) ℚ := fun i j => M' i.succ j.succ
        have hM'det : M'.det = M 0 0 * S.det := by
          rw [Matrix.det_succ_column_zero]
          have hfin : (∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * M' i 0 * (M'.submatrix i.succAbove Fin.succ).det) =
              M' 0 0 * (M'.submatrix (Fin.succAbove 0) Fin.succ).det := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
            have htail : (∑ i : Fin n, (-1) ^ ((i : ℕ) + 1) * M' i.succ 0 *
                (M'.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hcol0 : M' i.succ 0 = 0 := by
                have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
                simp only [M', hne, ↓reduceIte]
                have hnz : M 0 0 ≠ 0 := ne_of_gt hpos
                field_simp [hnz]
                ring
              simp [hcol0]
            rw [htail, add_zero]
          rw [hfin]
          have h00' : M' 0 0 = M 0 0 := by simp [M']
          have hsub : M'.submatrix (Fin.succAbove 0) Fin.succ = S := by
            ext i j
            simp [S, Fin.succAbove_zero]
          rw [h00', hsub]
        have hS : IsSubStochMMatrix S := by
          refine ⟨?_, ?_, ?_⟩
          · intro i j hij
            have his : i.succ ≠ 0 := Fin.succ_ne_zero i
            have hjs : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
            have hi0 : M i.succ 0 ≤ 0 := hM.1 i.succ 0 his
            have h0j : M 0 j.succ ≤ 0 := hM.1 0 j.succ (Fin.succ_ne_zero j).symm
            have hmul : 0 ≤ (M i.succ 0 / M 0 0) * M 0 j.succ :=
              mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hi0 h00) h0j
            simp only [S, M', his, ↓reduceIte]
            linarith [hM.1 i.succ j.succ hjs]
          · intro i
            have his : i.succ ≠ 0 := Fin.succ_ne_zero i
            have hi0 : M i.succ 0 ≤ 0 := hM.1 i.succ 0 his
            have h0i : M 0 i.succ ≤ 0 := hM.1 0 i.succ his.symm
            have hmul : 0 ≤ (M i.succ 0 / M 0 0) * M 0 i.succ :=
              mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hi0 h00) h0i
            simp only [S, M', his, ↓reduceIte]
            linarith [hM.2.1 i.succ]
          · intro i
            have his : i.succ ≠ 0 := Fin.succ_ne_zero i
            have hrowi := hM.2.2 i.succ
            have hrow0 := hM.2.2 0
            rw [Fin.sum_univ_succ] at hrowi hrow0
            have hcoeff : 0 ≤ -(M i.succ 0 / M 0 0) :=
              neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hM.1 i.succ 0 his) h00)
            have hcomb : 0 ≤ (M i.succ 0 + ∑ j : Fin n, M i.succ j.succ) +
                (-(M i.succ 0 / M 0 0)) * (M 0 0 + ∑ j : Fin n, M 0 j.succ) :=
              add_nonneg hrowi (mul_nonneg hcoeff hrow0)
            have hsumS : (∑ j : Fin n, S i j) =
                (∑ j : Fin n, M i.succ j.succ) - (M i.succ 0 / M 0 0) * (∑ j : Fin n, M 0 j.succ) := by
              simp only [S, M', his, ↓reduceIte, Finset.sum_sub_distrib, Finset.mul_sum]
            have hid : (M i.succ 0 / M 0 0) * M 0 0 = M i.succ 0 := by
              field_simp [ne_of_gt hpos]
            linarith
        obtain ⟨hS0, hS1⟩ := substochastic_mMatrix_det_bounds S hS
        rw [hdet_eq, hM'det]
        refine ⟨mul_nonneg h00 hS0, ?_⟩
        calc M 0 0 * S.det ≤ M 0 0 * 1 := mul_le_mul_of_nonneg_left hS1 h00
          _ ≤ 1 := by linarith

/-- **Row-`ℓ₁` Leibniz Determinant Bound (`abs_det_le_prod_row_l1`):**
For any matrix `A : Matrix (Fin n) (Fin n) ℤ`, `|A.det| ≤ ∏ i : Fin n, ∑ j : Fin n, |A i j|`. -/
theorem abs_det_le_prod_row_l1 {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) :
    |A.det| ≤ ∏ i : Fin n, ∑ j : Fin n, |A i j| := by
  rw [Matrix.det_apply']
  have h1 : |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i| ≤
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |A (σ i) i| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
  have h2 : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |A (σ i) i|) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |A i (σ⁻¹ i)| := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Fintype.prod_equiv σ _ (fun i => |A i (σ⁻¹ i)|) fun i => ?_
    simp
  have h3 : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |A i (σ⁻¹ i)|) ≤
      ∑ f : Fin n → Fin n, ∏ i : Fin n, |A i (f i)| := by
    let emb : Equiv.Perm (Fin n) ↪ (Fin n → Fin n) :=
      ⟨fun σ => ⇑σ⁻¹, fun σ₁ σ₂ h => by
        have : σ₁⁻¹ = σ₂⁻¹ := DFunLike.coe_injective h
        simpa using congrArg Inv.inv this⟩
    calc (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |A i (σ⁻¹ i)|)
        = ∑ f ∈ Finset.univ.map emb, ∏ i : Fin n, |A i (f i)| := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ f : Fin n → Fin n, ∏ i : Fin n, |A i (f i)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun f _ _ => Finset.prod_nonneg fun i _ => abs_nonneg _
  have h4 : (∑ f : Fin n → Fin n, ∏ i : Fin n, |A i (f i)|) =
      ∏ i : Fin n, ∑ j : Fin n, |A i j| :=
    (Fintype.prod_sum (fun i j => |A i j|)).symm
  exact le_trans h1 (by rw [h2]; exact le_trans h3 (le_of_eq h4))

/-- Row-wise scaling identity: `(D • M).det = D ^ n * M.det`. -/
theorem det_nat_smul {n : Nat} (D : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) :
    ((D : ℚ) • M).det = (D : ℚ) ^ n * M.det := by
  rw [Matrix.det_smul, Fintype.card_fin]

/-- Cramer's rule denominator representation: for an integer matrix `A : Matrix (Fin n) (Fin n) ℤ`,
an integer RHS `b : Fin n → ℤ`, and a rational solution `x : Fin n → ℚ` to `(A.map Int.cast) *ᵥ x =
fun i => (b i : ℚ)` with `A.det ≠ 0`, each coordinate `x i` equals `num / |A.det|` for an
integer `num` with `|A.det| > 0`. -/
theorem integer_system_cramer_denom {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (x : Fin n → ℚ) (hAx : (A.map (Int.cast : ℤ → ℚ)) *ᵥ x = fun i => (b i : ℚ))
    (hdet : A.det ≠ 0) :
    ∃ num : Fin n → ℤ, ∀ i : Fin n, x i = (num i : ℚ) / (A.det.natAbs : ℚ) := by
  let Aq : Matrix (Fin n) (Fin n) ℚ := A.map Int.cast
  have hadj_mul := Matrix.adjugate_mul Aq
  have hdet_map : Aq.det = (A.det : ℚ) := (Int.cast_det A).symm
  have hdetq_ne : Aq.det ≠ 0 := by rw [hdet_map]; exact Int.cast_ne_zero.mpr hdet
  have hvec : Aq.det • x = Aq.adjugate *ᵥ (fun i => (b i : ℚ)) := by
    calc Aq.det • x = (Aq.det • (1 : Matrix (Fin n) (Fin n) ℚ)) *ᵥ x := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (Aq.adjugate * Aq) *ᵥ x := by rw [hadj_mul]
      _ = Aq.adjugate *ᵥ (Aq *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = Aq.adjugate *ᵥ (fun i => (b i : ℚ)) := by rw [hAx]
  have hadj_map : Aq.adjugate = A.adjugate.map Int.cast := by
    change (A.map (Int.castRingHom ℚ)).adjugate = A.adjugate.map (Int.castRingHom ℚ)
    exact ((Int.castRingHom ℚ).map_adjugate A).symm
  have hvecZ : ∀ i : Fin n, Aq.det * x i = ((A.adjugate *ᵥ b) i : ℚ) := by
    intro i
    have hi := congrFun hvec i
    rw [Pi.smul_apply, smul_eq_mul, hadj_map] at hi
    have hmul : (A.adjugate.map (Int.cast : ℤ → ℚ) *ᵥ (fun j => (b j : ℚ))) i =
        ((A.adjugate *ᵥ b) i : ℚ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul] at hi
    exact hi
  rcases le_or_gt 0 A.det with hge | hlt
  · refine ⟨fun i => (A.adjugate *ᵥ b) i, fun i => ?_⟩
    have hi := hvecZ i
    rw [hdet_map] at hi
    have habs : (A.det.natAbs : ℚ) = (A.det : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hge]
    rw [habs]
    have hne : (A.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
    exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hi)
  · refine ⟨fun i => -((A.adjugate *ᵥ b) i), fun i => ?_⟩
    have hi := hvecZ i
    rw [hdet_map] at hi
    have habs : (A.det.natAbs : ℚ) = -(A.det : ℚ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_lt hlt), Int.cast_neg]
    rw [habs]
    have hne : -(A.det : ℚ) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hdet)
    apply eq_div_of_mul_eq hne
    calc x i * -(A.det : ℚ) = -((A.det : ℚ) * x i) := by ring
      _ = -((A.adjugate *ᵥ b) i : ℚ) := by rw [hi]
      _ = ((-((A.adjugate *ᵥ b) i) : ℤ) : ℚ) := by push_cast; rfl

/-- **Binary `1/2`-Chance SSG Denominator Bound (`binary_ssg_cramer_denom_le`):**
For any substochastic transition matrix `P` with half-integer entries (`2 * P i j = P2 i j`
for `P2 : Matrix (Fin n) (Fin n) ℕ`), non-singular `1 - P`, and integer doubled sink vector
`b2 : Fin n → ℤ`, the unique solution `x` to `(1 - P) *ᵥ x = (1/2) • b2` has common positive
denominator `q ≤ 2^n` (hence `q ≤ 4^n`). -/
theorem binary_ssg_cramer_denom_le {n : Nat} (P2 : Matrix (Fin n) (Fin n) ℕ)
    (b2 : Fin n → ℤ) (x : Fin n → ℚ)
    (hsum : ∀ i, ∑ j : Fin n, P2 i j ≤ 2)
    (hsol : ((1 : Matrix (Fin n) (Fin n) ℚ) - (1 / 2 : ℚ) • P2.map Nat.cast) *ᵥ x =
      fun i => (b2 i : ℚ) / 2)
    (hdet : ((1 : Matrix (Fin n) (Fin n) ℚ) - (1 / 2 : ℚ) • P2.map Nat.cast).det ≠ 0) :
    ∃ (q : ℕ) (num : Fin n → ℤ), 1 ≤ q ∧ q ≤ 2 ^ n ∧
      ∀ i : Fin n, x i = (num i : ℚ) / (q : ℚ) := by
  let P : Matrix (Fin n) (Fin n) ℚ := (1 / 2 : ℚ) • P2.map Nat.cast
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j => by
    simp only [P, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    positivity
  have hP1 : ∀ i, ∑ j : Fin n, P i j ≤ 1 := fun i => by
    simp only [P, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
    have hs : (∑ j : Fin n, (P2 i j : ℚ)) ≤ 2 := by exact_mod_cast hsum i
    linarith
  have hm := substochastic_mMatrix_det_bounds (1 - P) (isSubStochMMatrix_from_substoch P hP0 hP1)
  let A : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => (if i = j then (2 : ℤ) else 0) - (P2 i j : ℤ)
  have hAmap : (A.map (Int.cast : ℤ → ℚ)) = ((2 : ℕ) : ℚ) • (1 - P) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [A, P, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply]
      ring
    · simp [A, P, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, hij]
  have hAdetQ : (A.det : ℚ) = (2 : ℚ) ^ n * (1 - P).det := by
    have hdet1 := det_nat_smul 2 (1 - P)
    rw [← hAmap, ← Int.cast_det] at hdet1
    simpa using hdet1
  have hAdet_ne : A.det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hAdetQ
    have h2 : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    rcases mul_eq_zero.mp hAdetQ.symm with h2z | hdz
    · exact h2 h2z
    · exact hdet hdz
  have hAx : (A.map (Int.cast : ℤ → ℚ)) *ᵥ x = fun i => (b2 i : ℚ) := by
    rw [hAmap, Matrix.smul_mulVec]
    funext i
    have hi := congrFun hsol i
    rw [Pi.smul_apply, smul_eq_mul, hi]
    ring
  obtain ⟨num, hnum⟩ := integer_system_cramer_denom A b2 x hAx hAdet_ne
  refine ⟨A.det.natAbs, num, Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hAdet_ne), ?_, hnum⟩
  have h0_le : 0 ≤ A.det := by
    have : (0 : ℚ) ≤ (A.det : ℚ) := by
      rw [hAdetQ]
      exact mul_nonneg (by positivity) hm.1
    exact_mod_cast this
  have hle_2n : A.det ≤ ((2 ^ n : ℕ) : ℤ) := by
    have : (A.det : ℚ) ≤ ((2 ^ n : ℕ) : ℚ) := by
      rw [hAdetQ]
      calc (2 : ℚ) ^ n * (1 - P).det ≤ (2 : ℚ) ^ n * 1 :=
            mul_le_mul_of_nonneg_left hm.2 (by positivity)
        _ = ((2 ^ n : ℕ) : ℚ) := by push_cast; ring
    exact_mod_cast this
  have habs : (A.det.natAbs : ℤ) = A.det := Int.natAbs_of_nonneg h0_le
  omega

/-- **General Denominator-`D` Cramer Bound (`weighted_ssg_cramer_denom_le`):**
For any substochastic matrix `P = (1 / D) • PD` (`1 ≤ D`) with `PD` row sums `≤ D`, the
common denominator `q` satisfies `1 ≤ q ≤ D ^ n`. -/
theorem weighted_ssg_cramer_denom_le {n D : Nat} (hD : 0 < D) (PD : Matrix (Fin n) (Fin n) ℕ)
    (bD : Fin n → ℤ) (x : Fin n → ℚ)
    (hsum : ∀ i, ∑ j : Fin n, PD i j ≤ D)
    (hsol : ((1 : Matrix (Fin n) (Fin n) ℚ) - (1 / (D : ℚ)) • PD.map Nat.cast) *ᵥ x =
      fun i => (bD i : ℚ) / (D : ℚ))
    (hdet : ((1 : Matrix (Fin n) (Fin n) ℚ) - (1 / (D : ℚ)) • PD.map Nat.cast).det ≠ 0) :
    ∃ (q : ℕ) (num : Fin n → ℤ), 1 ≤ q ∧ q ≤ D ^ n ∧
      ∀ i : Fin n, x i = (num i : ℚ) / (q : ℚ) := by
  let P : Matrix (Fin n) (Fin n) ℚ := (1 / (D : ℚ)) • PD.map Nat.cast
  have hDq0 : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have hDqne : (D : ℚ) ≠ 0 := ne_of_gt hDq0
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j => by simp [P]; positivity
  have hP1 : ∀ i, ∑ j : Fin n, P i j ≤ 1 := fun i => by
    simp only [P, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
    have hs : (∑ j : Fin n, (PD i j : ℚ)) ≤ (D : ℚ) := by exact_mod_cast hsum i
    calc (1 / (D : ℚ)) * ∑ j : Fin n, (PD i j : ℚ)
        ≤ (1 / (D : ℚ)) * (D : ℚ) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1 := one_div_mul_cancel hDqne
  have hm := substochastic_mMatrix_det_bounds (1 - P) (isSubStochMMatrix_from_substoch P hP0 hP1)
  let A : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => (if i = j then (D : ℤ) else 0) - (PD i j : ℤ)
  have hAmap : (A.map (Int.cast : ℤ → ℚ)) = (D : ℚ) • (1 - P) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [A, P, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply]
      field_simp [hDqne]
    · simp [A, P, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, hij]
      field_simp [hDqne]
  have hAdetQ : (A.det : ℚ) = (D : ℚ) ^ n * (1 - P).det := by
    have := det_nat_smul D (1 - P)
    rw [← hAmap, ← Int.cast_det] at this
    exact this
  have hAdet_ne : A.det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hAdetQ
    rcases mul_eq_zero.mp hAdetQ.symm with hdz | hmz
    · exact (pow_ne_zero n hDqne) hdz
    · exact hdet hmz
  have hAx : (A.map (Int.cast : ℤ → ℚ)) *ᵥ x = fun i => (bD i : ℚ) := by
    rw [hAmap, Matrix.smul_mulVec]
    funext i
    have hi := congrFun hsol i
    rw [Pi.smul_apply, smul_eq_mul, hi]
    field_simp [hDqne]
  obtain ⟨num, hnum⟩ := integer_system_cramer_denom A bD x hAx hAdet_ne
  refine ⟨A.det.natAbs, num, Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hAdet_ne), ?_, hnum⟩
  have h0_le : 0 ≤ A.det := by
    have : (0 : ℚ) ≤ (A.det : ℚ) := by
      rw [hAdetQ]
      exact mul_nonneg (by positivity) hm.1
    exact_mod_cast this
  have hle_Dn : A.det ≤ ((D ^ n : ℕ) : ℤ) := by
    have : (A.det : ℚ) ≤ ((D ^ n : ℕ) : ℚ) := by
      rw [hAdetQ]
      calc (D : ℚ) ^ n * (1 - P).det ≤ (D : ℚ) ^ n * 1 :=
            mul_le_mul_of_nonneg_left hm.2 (by positivity)
        _ = ((D ^ n : ℕ) : ℚ) := by push_cast; ring
    exact_mod_cast this
  have habs : (A.det.natAbs : ℤ) = A.det := Int.natAbs_of_nonneg h0_le
  omega

/-- **Strict `4^{-n}` Value Gap for Binary `1/2`-Chance Arenas (`binary_ssg_half_gap`):**
Any rational `v = num / q` with denominator `1 ≤ q ≤ 2^n` (`n ≥ 1`) that differs from `1 / 2`
satisfies `|v - 1 / 2| ≥ 1 / (4 ^ n : ℚ)`. Distinct such rationals differ by at least
`1 / (16 ^ n : ℚ)` (`binary_ssg_value_separation`). -/
theorem binary_ssg_half_gap {n q : Nat} (hn : 1 ≤ n) (hq1 : 1 ≤ q) (hq2 : q ≤ 2 ^ n)
    (num : ℤ) (hne : (num : ℚ) / (q : ℚ) ≠ 1 / 2) :
    (1 : ℚ) / (4 ^ n : ℚ) ≤ |(num : ℚ) / (q : ℚ) - 1 / 2| := by
  have hqpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq1
  have hneZ : 2 * num - (q : ℤ) ≠ 0 := by
    intro hz
    apply hne
    have hq0 : (q : ℚ) ≠ 0 := ne_of_gt hqpos
    have hzQ : 2 * (num : ℚ) - (q : ℚ) = 0 := by exact_mod_cast hz
    field_simp [hq0]
    linarith
  have habs_ge1 : (1 : ℚ) ≤ |2 * (num : ℚ) - (q : ℚ)| := by
    have : (1 : ℤ) ≤ |2 * num - (q : ℤ)| := Int.one_le_abs hneZ
    exact_mod_cast this
  have heq : |(num : ℚ) / (q : ℚ) - 1 / 2| = |2 * (num : ℚ) - (q : ℚ)| / (2 * (q : ℚ)) := by
    have hq0 : (q : ℚ) ≠ 0 := ne_of_gt hqpos
    rw [show (num : ℚ) / (q : ℚ) - 1 / 2 = (2 * (num : ℚ) - (q : ℚ)) / (2 * (q : ℚ)) by
      field_simp [hq0]]
    rw [abs_div, abs_of_pos (mul_pos (by norm_num) hqpos : (0 : ℚ) < 2 * (q : ℚ))]
  rw [heq]
  have h2q_le : (2 * q : ℕ) ≤ 4 ^ n := by
    have h2_le : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    calc 2 * q ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hq2
      _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) h2_le
      _ = 4 ^ n := by rw [← Nat.mul_pow]
  have h2q_leQ : 2 * (q : ℚ) ≤ (4 ^ n : ℚ) := by exact_mod_cast h2q_le
  calc (1 : ℚ) / (4 ^ n : ℚ)
      ≤ 1 / (2 * (q : ℚ)) := one_div_le_one_div_of_le (by positivity) h2q_leQ
    _ ≤ |2 * (num : ℚ) - (q : ℚ)| / (2 * (q : ℚ)) :=
        div_le_div_of_nonneg_right habs_ge1 (by positivity)

/-- **Distinct-Value `16^{-n}` Separation (`binary_ssg_value_separation`):**
Any two distinct rationals with denominators `1 ≤ q₁, q₂ ≤ 4^n` differ by at least
`1 / (16 ^ n : ℚ)`. -/
theorem binary_ssg_value_separation {n q₁ q₂ : Nat}
    (hq1 : 1 ≤ q₁) (hq1_le : q₁ ≤ 4 ^ n) (hq2 : 1 ≤ q₂) (hq2_le : q₂ ≤ 4 ^ n)
    (a₁ a₂ : ℤ) (hne : (a₁ : ℚ) / (q₁ : ℚ) ≠ (a₂ : ℚ) / (q₂ : ℚ)) :
    (1 : ℚ) / (16 ^ n : ℚ) ≤ |(a₁ : ℚ) / (q₁ : ℚ) - (a₂ : ℚ) / (q₂ : ℚ)| := by
  have hq1_pos : (0 : ℚ) < (q₁ : ℚ) := Nat.cast_pos.mpr hq1
  have hq2_pos : (0 : ℚ) < (q₂ : ℚ) := Nat.cast_pos.mpr hq2
  have hneZ : a₁ * (q₂ : ℤ) - a₂ * (q₁ : ℤ) ≠ 0 := by
    intro hz
    apply hne
    have hzQ : (a₁ : ℚ) * (q₂ : ℚ) - (a₂ : ℚ) * (q₁ : ℚ) = 0 := by exact_mod_cast hz
    field_simp [ne_of_gt hq1_pos, ne_of_gt hq2_pos]
    linarith
  have habs_ge1 : (1 : ℚ) ≤ |(a₁ : ℚ) * (q₂ : ℚ) - (a₂ : ℚ) * (q₁ : ℚ)| := by
    have : (1 : ℤ) ≤ |a₁ * (q₂ : ℤ) - a₂ * (q₁ : ℤ)| := Int.one_le_abs hneZ
    exact_mod_cast this
  have heq : |(a₁ : ℚ) / (q₁ : ℚ) - (a₂ : ℚ) / (q₂ : ℚ)| =
      |(a₁ : ℚ) * (q₂ : ℚ) - (a₂ : ℚ) * (q₁ : ℚ)| / ((q₁ : ℚ) * (q₂ : ℚ)) := by
    rw [show (a₁ : ℚ) / (q₁ : ℚ) - (a₂ : ℚ) / (q₂ : ℚ) =
        ((a₁ : ℚ) * (q₂ : ℚ) - (a₂ : ℚ) * (q₁ : ℚ)) / ((q₁ : ℚ) * (q₂ : ℚ)) by
      field_simp [ne_of_gt hq1_pos, ne_of_gt hq2_pos]]
    rw [abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
  rw [heq]
  have hprod_le : (q₁ * q₂ : ℕ) ≤ 16 ^ n := by
    calc q₁ * q₂ ≤ 4 ^ n * 4 ^ n := Nat.mul_le_mul hq1_le hq2_le
      _ = 16 ^ n := by rw [← Nat.mul_pow]
  have hprod_leQ : (q₁ : ℚ) * (q₂ : ℚ) ≤ (16 ^ n : ℚ) := by exact_mod_cast hprod_le
  calc (1 : ℚ) / (16 ^ n : ℚ)
      ≤ 1 / ((q₁ : ℚ) * (q₂ : ℚ)) := one_div_le_one_div_of_le (mul_pos hq1_pos hq2_pos) hprod_leQ
    _ ≤ |(a₁ : ℚ) * (q₂ : ℚ) - (a₂ : ℚ) * (q₁ : ℚ)| / ((q₁ : ℚ) * (q₂ : ℚ)) :=
        div_le_div_of_nonneg_right habs_ge1 (le_of_lt (mul_pos hq1_pos hq2_pos))

/-- Maximum-principle perturbation error bound: for any substochastic `P`, solution `x₀` to
`(1 - P) x₀ = b` (`0 ≤ x₀ ≤ 1`), solution `xβ` to `(1 - (1 - β) P) xβ = (1 - β) b`, and
expected hitting-time vector `t` satisfying `(1 - P) t = 1` (`0 ≤ t`), we have
`0 ≤ x₀ i - xβ i ≤ β * t i` whenever `0 < β ≤ 1`. -/
theorem stopping_beta_perturbation_bound {n : Nat} (P : Matrix (Fin n) (Fin n) ℚ)
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j : Fin n, P i j ≤ 1)
    {β : ℚ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (b x₀ xβ t : Fin n → ℚ)
    (hx₀_eq : ((1 : Matrix (Fin n) (Fin n) ℚ) - P) *ᵥ x₀ = b)
    (hx₀_le1 : ∀ i, x₀ i ≤ 1)
    (hx₀_ge0 : ∀ i, 0 ≤ x₀ i)
    (hxβ_eq : ((1 : Matrix (Fin n) (Fin n) ℚ) - (1 - β) • P) *ᵥ xβ = (1 - β) • b)
    (ht_eq : ((1 : Matrix (Fin n) (Fin n) ℚ) - P) *ᵥ t = fun _ => 1)
    (ht_ge0 : ∀ i, 0 ≤ t i) :
    ∀ i : Fin n, 0 ≤ x₀ i - xβ i ∧ x₀ i - xβ i ≤ β * t i := by
  have min_nonneg_of_super : ∀ (z r : Fin n → ℚ),
      (∀ i, 0 ≤ r i) →
      (∀ i, z i = (1 - β) * (P *ᵥ z) i + r i) →
      ∀ i, 0 ≤ z i := by
    intro z r hr hzeq
    by_cases hn : n = 0
    · subst hn; intro i; exact Fin.elim0 i
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ z hne
      have hmin_ge : 0 ≤ z i₀ := by
        by_contra hlt
        have hlt' : z i₀ < 0 := lt_of_not_ge hlt
        have hPz : z i₀ ≤ (P *ᵥ z) i₀ := by
          have h1 : (∑ j : Fin n, P i₀ j) * z i₀ ≤ ∑ j : Fin n, P i₀ j * z j := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (hP0 i₀ j)
          have h2 : z i₀ ≤ (∑ j : Fin n, P i₀ j) * z i₀ := by
            nlinarith [hP1 i₀, hlt']
          exact le_trans h2 h1
        have h1β : 0 ≤ 1 - β := by linarith
        have hstep := hzeq i₀
        have hmul : (1 - β) * z i₀ ≤ (1 - β) * (P *ᵥ z) i₀ := mul_le_mul_of_nonneg_left hPz h1β
        nlinarith [hr i₀]
      intro i
      exact le_trans hmin_ge (hi₀ i (Finset.mem_univ i))
  have hd_eq : ∀ i, (x₀ - xβ) i = (1 - β) * (P *ᵥ (x₀ - xβ)) i + β * x₀ i := by
    intro i
    have h0 := congrFun hx₀_eq i
    have hβ := congrFun hxβ_eq i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at h0 hβ ⊢
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    have hP0_eq : (P *ᵥ x₀) i = x₀ i - b i := by linarith
    have hPβ_eq : (1 - β) * (P *ᵥ xβ) i = xβ i - (1 - β) * b i := by linarith
    rw [mul_sub, hP0_eq, hPβ_eq]
    ring
  have hd_nonneg := min_nonneg_of_super (x₀ - xβ) (fun i => β * x₀ i)
    (fun i => mul_nonneg (le_of_lt hβ0) (hx₀_ge0 i)) hd_eq
  have he_eq : ∀ i, (β • t - (x₀ - xβ)) i =
      (1 - β) * (P *ᵥ (β • t - (x₀ - xβ))) i + (β * (1 - x₀ i) + β * β * (P *ᵥ t) i) := by
    intro i
    have h0 := congrFun hx₀_eq i
    have hβ := congrFun hxβ_eq i
    have ht := congrFun ht_eq i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at h0 hβ ht
    have hPt : (P *ᵥ (β • t - (x₀ - xβ))) i =
        β * (P *ᵥ t) i - (P *ᵥ (x₀ - xβ)) i := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hPt]
    have hd_i := hd_eq i
    simp only [Pi.sub_apply] at hd_i
    nlinarith
  have hPt_nn : ∀ i, 0 ≤ (P *ᵥ t) i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hP0 i j) (ht_ge0 j)
  have he_nonneg := min_nonneg_of_super (β • t - (x₀ - xβ))
    (fun i => β * (1 - x₀ i) + β * β * (P *ᵥ t) i)
    (fun i => add_nonneg (mul_nonneg (le_of_lt hβ0) (by linarith [hx₀_le1 i]))
      (mul_nonneg (mul_nonneg (le_of_lt hβ0) (le_of_lt hβ0)) (hPt_nn i)))
    he_eq
  intro i
  have h1 := hd_nonneg i
  have h2 := he_nonneg i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  exact ⟨h1, by linarith⟩

/-- Auxiliary elementary bound: `n * 2^n < 16^n` for all `n ≥ 1`. -/
private theorem nat_mul_pow2_lt_pow16 : ∀ n : Nat, 1 ≤ n → n * 2 ^ n < 16 ^ n
  | 0, hn => by omega
  | 1, _ => by decide
  | n + 2, _ => by
      have ih := nat_mul_pow2_lt_pow16 (n + 1) (by omega)
      have hpow : 16 ^ (n + 2) = 16 * 16 ^ (n + 1) := by ring
      have h2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
      have hle : 2 ^ (n + 1) ≤ (n + 1) * 2 ^ (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
      calc (n + 2) * 2 ^ (n + 2)
          = 2 * ((n + 1) * 2 ^ (n + 1)) + 2 * 2 ^ (n + 1) := by rw [h2]; ring
        _ < 2 * 16 ^ (n + 1) + 2 * 16 ^ (n + 1) := by omega
        _ ≤ 16 * 16 ^ (n + 1) := by omega
        _ = 16 ^ (n + 2) := by rw [hpow]

/-- **Mandatory Binary `1/2`-Chance Threshold Guard (`binary_ssg_beta_threshold_guard`):**
In a binary `1/2`-chance arena (`n ≥ 1`), when `0 < β < 1 / (n * 16^n)` and `t i ≤ n * 2 * 4^(n-1)`,
any unperturbed rational value `x₀ i = num / q` (`1 ≤ q ≤ 2^n`) strictly exceeding `1 / 2` satisfies
`x₀ i - β * t i > 1 / 2`. Consequently, `β`-perturbation preserves `> 1 / 2` decisions! -/
theorem binary_ssg_beta_threshold_guard {n q : Nat} (hn : 1 ≤ n) (hq1 : 1 ≤ q) (hq2 : q ≤ 2 ^ n)
    (num : ℤ) (hgt : (1 : ℚ) / 2 < (num : ℚ) / (q : ℚ))
    {β : ℚ} (hβ0 : 0 < β) (hβ_ub : β < 1 / ((n : ℚ) * (16 ^ n : ℚ)))
    {t_i : ℚ} (_ht_nn : 0 ≤ t_i) (ht_ub : t_i ≤ (n : ℚ) * 2 * (4 ^ (n - 1) : ℚ)) :
    (1 : ℚ) / 2 < (num : ℚ) / (q : ℚ) - β * t_i := by
  have hgap := binary_ssg_half_gap hn hq1 hq2 num (ne_of_gt hgt)
  have hdiff : (1 : ℚ) / (4 ^ n : ℚ) ≤ (num : ℚ) / (q : ℚ) - 1 / 2 := by
    rwa [abs_of_pos (by linarith)] at hgap
  have herr : β * t_i < (1 : ℚ) / (4 ^ n : ℚ) := by
    have h4eq : (16 ^ n : ℚ) = (4 ^ n : ℚ) * (4 ^ n : ℚ) := by
      have : 16 ^ n = 4 ^ n * 4 ^ n := by rw [← Nat.mul_pow]
      exact_mod_cast this
    have h4pow : (4 ^ (n - 1) : ℚ) * 4 = (4 ^ n : ℚ) := by
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      have : 4 ^ (n - 1) * 4 = 4 ^ n := by rw [← pow_succ, hn1]
      exact_mod_cast this
    have h4n_pos : (0 : ℚ) < (4 ^ n : ℚ) := by positivity
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    have h1 : β * t_i ≤ β * ((n : ℚ) * 2 * (4 ^ (n - 1) : ℚ)) :=
      mul_le_mul_of_nonneg_left ht_ub (le_of_lt hβ0)
    have h2 : β * ((n : ℚ) * 2 * (4 ^ (n - 1) : ℚ)) <
        (1 / ((n : ℚ) * (16 ^ n : ℚ))) * ((n : ℚ) * 2 * (4 ^ (n - 1) : ℚ)) :=
      mul_lt_mul_of_pos_right hβ_ub (by positivity)
    have h3 : (1 / ((n : ℚ) * (16 ^ n : ℚ))) * ((n : ℚ) * 2 * (4 ^ (n - 1) : ℚ)) ≤
        1 / (4 ^ n : ℚ) := by
      have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
      have h4_ne : (4 ^ n : ℚ) ≠ 0 := ne_of_gt h4n_pos
      rw [h4eq]
      have h4split : (4 ^ (n - 1) : ℚ) = (4 ^ n : ℚ) / 4 := by linarith
      rw [h4split]
      field_simp [hn_ne, h4_ne]
      norm_num
    linarith
  linarith

/-- **Mandatory General Denominator-`D` Threshold Guard (`weighted_ssg_beta_threshold_guard`):**
For general rational chance denominator `D ≥ 1` (`n ≥ 1`), when `0 < β < (4 * D) ^ (-(2 * n : ℤ))`
and `t i ≤ n * D * (2 * D) ^ (n - 1)`, any unperturbed value `x₀ i = num / q` (`1 ≤ q ≤ D^n`)
strictly exceeding `1 / 2` satisfies `x₀ i - β * t i > 1 / 2`. -/
theorem weighted_ssg_beta_threshold_guard {n D q : Nat} (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hq1 : 1 ≤ q) (hqD : q ≤ D ^ n)
    (num : ℤ) (hgt : (1 : ℚ) / 2 < (num : ℚ) / (q : ℚ))
    {β : ℚ} (hβ0 : 0 < β) (hβ_ub : β < ((4 * D : ℚ)) ^ (-(2 * n : ℤ)))
    {t_i : ℚ} (_ht_nn : 0 ≤ t_i) (ht_ub : t_i ≤ (n : ℚ) * (D : ℚ) * ((2 * D : ℚ) ^ (n - 1))) :
    (1 : ℚ) / 2 < (num : ℚ) / (q : ℚ) - β * t_i := by
  have hqpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq1
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have habs_ge1 : (1 : ℚ) ≤ 2 * (num : ℚ) - (q : ℚ) := by
    have hpos : (0 : ℚ) < 2 * (num : ℚ) - (q : ℚ) := by
      have : (1 / 2 : ℚ) < (num : ℚ) / (q : ℚ) := hgt
      have hq0 : (q : ℚ) ≠ 0 := ne_of_gt hqpos
      calc (0 : ℚ) < 2 * (q : ℚ) * ((num : ℚ) / (q : ℚ) - 1 / 2) :=
            mul_pos (by positivity) (by linarith)
        _ = 2 * (num : ℚ) - (q : ℚ) := by field_simp [hq0]
    have hZ : (1 : ℤ) ≤ 2 * num - (q : ℤ) := by
      have : (0 : ℤ) < 2 * num - (q : ℤ) := by exact_mod_cast hpos
      omega
    exact_mod_cast hZ
  have hdiff : (1 : ℚ) / (2 * (D ^ n : ℚ)) ≤ (num : ℚ) / (q : ℚ) - 1 / 2 := by
    have hq0 : (q : ℚ) ≠ 0 := ne_of_gt hqpos
    have hqle : (q : ℚ) ≤ (D ^ n : ℚ) := by exact_mod_cast hqD
    calc (1 : ℚ) / (2 * (D ^ n : ℚ))
        ≤ 1 / (2 * (q : ℚ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ (2 * (num : ℚ) - (q : ℚ)) / (2 * (q : ℚ)) :=
          div_le_div_of_nonneg_right habs_ge1 (by positivity)
      _ = (num : ℚ) / (q : ℚ) - 1 / 2 := by field_simp [hq0]
  have herr : β * t_i < (1 : ℚ) / (2 * (D ^ n : ℚ)) := by
    have hpow_eq : ((4 * D : ℚ)) ^ (-(2 * n : ℤ)) =
        1 / ((16 ^ n : ℚ) * (D ^ n : ℚ) * (D ^ n : ℚ)) := by
      rw [zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by norm_cast, zpow_natCast]
      have h4D_sq : ((4 * D : ℚ)) ^ (2 * n) = (16 ^ n : ℚ) * (D ^ n : ℚ) * (D ^ n : ℚ) := by
        calc ((4 * D : ℚ)) ^ (2 * n)
            = (((4 * D : ℚ)) ^ 2) ^ n := by rw [← pow_mul]
          _ = (16 * (D : ℚ) * (D : ℚ)) ^ n := by ring_nf
          _ = (16 : ℚ) ^ n * (D : ℚ) ^ n * (D : ℚ) ^ n := by
              rw [mul_pow, mul_pow]
      rw [one_div, h4D_sq]
    have hβ_ub' : β < 1 / ((16 ^ n : ℚ) * (D ^ n : ℚ) * (D ^ n : ℚ)) := by
      rwa [hpow_eq] at hβ_ub
    have h1 : β * t_i ≤ β * ((n : ℚ) * (D : ℚ) * ((2 * D : ℚ) ^ (n - 1))) :=
      mul_le_mul_of_nonneg_left ht_ub (le_of_lt hβ0)
    have h2 : β * ((n : ℚ) * (D : ℚ) * ((2 * D : ℚ) ^ (n - 1))) <
        (1 / ((16 ^ n : ℚ) * (D ^ n : ℚ) * (D ^ n : ℚ))) *
          ((n : ℚ) * (D : ℚ) * ((2 * D : ℚ) ^ (n - 1))) := by
      have hpos_rhs : 0 < (n : ℚ) * (D : ℚ) * ((2 * D : ℚ) ^ (n - 1)) := by positivity
      exact mul_lt_mul_of_pos_right hβ_ub' hpos_rhs
    have hpow2D : (D : ℚ) * ((2 * D : ℚ) ^ (n - 1)) = (2 ^ (n - 1) : ℚ) * (D ^ n : ℚ) := by
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [mul_pow, mul_comm ((2 : ℚ) ^ (n - 1)), ← mul_assoc]
      have hD_n : (D : ℚ) * (D : ℚ) ^ (n - 1) = (D : ℚ) ^ n := by
        calc (D : ℚ) * (D : ℚ) ^ (n - 1) = (D : ℚ) ^ (n - 1) * (D : ℚ) := mul_comm _ _
          _ = (D : ℚ) ^ (n - 1 + 1) := (pow_succ _ _).symm
          _ = (D : ℚ) ^ n := by rw [hn1]
      rw [hD_n, mul_comm ((D : ℚ) ^ n)]
    have hpow2_mul : 2 * (n * 2 ^ (n - 1)) ≤ n * 2 ^ n := by
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      exact le_of_eq (by
        calc 2 * (n * 2 ^ (n - 1)) = n * (2 ^ (n - 1) * 2) := by ring
          _ = n * 2 ^ (n - 1 + 1) := by rw [← pow_succ]
          _ = n * 2 ^ n := by rw [hn1])
    have hn_lt := nat_mul_pow2_lt_pow16 n hn
    have hcmp : (n : ℚ) * (2 ^ (n - 1) : ℚ) * 2 < (16 ^ n : ℚ) := by
      have hnat : 2 * (n * 2 ^ (n - 1)) < 16 ^ n := lt_of_le_of_lt hpow2_mul hn_lt
      have : (2 : ℚ) * ((n : ℚ) * (2 ^ (n - 1) : ℚ)) < (16 ^ n : ℚ) := by exact_mod_cast hnat
      linarith
    have h3 : (1 / ((16 ^ n : ℚ) * (D ^ n : ℚ) * (D ^ n : ℚ))) *
          ((n : ℚ) * (D : ℚ) * ((2 * D : ℚ) ^ (n - 1))) <
        1 / (2 * (D ^ n : ℚ)) := by
      rw [mul_assoc (n : ℚ) (D : ℚ) _, hpow2D]
      have hDn_ne : (D ^ n : ℚ) ≠ 0 := by positivity
      have h16_ne : (16 ^ n : ℚ) ≠ 0 := by positivity
      rw [show (1 / ((16 ^ n : ℚ) * (D ^ n : ℚ) * (D ^ n : ℚ))) *
            ((n : ℚ) * ((2 ^ (n - 1) : ℚ) * (D ^ n : ℚ))) =
          ((n : ℚ) * (2 ^ (n - 1) : ℚ)) / ((16 ^ n : ℚ) * (D ^ n : ℚ)) by
        field_simp [hDn_ne, h16_ne]]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      calc (n : ℚ) * (2 ^ (n - 1) : ℚ) * (2 * (D ^ n : ℚ))
          = ((n : ℚ) * (2 ^ (n - 1) : ℚ) * 2) * (D ^ n : ℚ) := by ring
        _ < (16 ^ n : ℚ) * (D ^ n : ℚ) := mul_lt_mul_of_pos_right hcmp (by positivity)
        _ = 1 * ((16 ^ n : ℚ) * (D ^ n : ℚ)) := by ring
    linarith
  linarith

/-- Concrete `n = 3, D = 100` `WeightedChanceSSG` counterexample:
a 3-step chain `v₀ → v₁ → v₂` where `v₂` transitions to `sink1` with probability `51 / 100`
and to `sink0` with probability `49 / 100`. -/
def counterexampleN3D100 : WeightedChanceSSG 3 100 where
  hD := by decide
  kind _ := .avg
  succs _ := [.sink0]
  succs_nonempty _ := by simp
  probNum v t :=
    match v.val, t with
    | 0, .node ⟨1, _⟩ => 100
    | 1, .node ⟨2, _⟩ => 100
    | 2, .sink1 => 51
    | 2, .sink0 => 49
    | _, _ => 0
  probSum v _ := by
    fin_cases v <;> decide

/-- Explicit `β`-halting valuation vector on `counterexampleN3D100`:
`val_β(v₂) = (1 - β) * 51 / 100`, `val_β(v₁) = (1 - β)^2 * 51 / 100`,
`val_β(v₀) = (1 - β)^3 * 51 / 100`. -/
def counterexampleValQ (β : ℚ) (v : Fin 3) : ℚ :=
  match v.val with
  | 0 => (1 - β) ^ 3 * (51 / 100)
  | 1 => (1 - β) ^ 2 * (51 / 100)
  | _ => (1 - β) * (51 / 100)

private theorem sum_ssgTarget3 (f : SSGTarget 3 → ℚ) :
    (∑ t : SSGTarget 3, f t) =
      f .sink0 + f .sink1 + f (.node 0) + f (.node 1) + f (.node 2) := by
  have h : (∑ t : SSGTarget 3, f t) =
      (∑ t ∈ ({.sink0, .sink1} : Finset (SSGTarget 3)), f t) +
      (∑ v : Fin 3, f (.node v)) := by
    change (∑ t ∈ ({.sink0, .sink1} ∪
      (Finset.univ.map ⟨SSGTarget.node, fun _ _ h => by cases h; rfl⟩)), f t) = _
    rw [Finset.sum_union (by simp [Finset.disjoint_left]), Finset.sum_map]
    rfl
  rw [h, Finset.sum_pair (by decide), Fin.sum_univ_three]
  ring

private theorem probNum_cex_0 (t : SSGTarget 3) :
    counterexampleN3D100.probNum 0 t = if t = .node 1 then 100 else 0 := by
  cases t with
  | sink0 => rfl
  | sink1 => rfl
  | node v => fin_cases v <;> rfl

private theorem probNum_cex_1 (t : SSGTarget 3) :
    counterexampleN3D100.probNum 1 t = if t = .node 2 then 100 else 0 := by
  cases t with
  | sink0 => rfl
  | sink1 => rfl
  | node v => fin_cases v <;> rfl

private theorem probNum_cex_2 (t : SSGTarget 3) :
    counterexampleN3D100.probNum 2 t =
      if t = .sink1 then 51 else if t = .sink0 then 49 else 0 := by
  cases t with
  | sink0 => rfl
  | sink1 => rfl
  | node v => fin_cases v <;> rfl

/-- `counterexampleValQ β` is an exact fixed point of `weightedBellmanOpQ counterexampleN3D100 β`. -/
theorem counterexampleValQ_is_fixedPoint (β : ℚ) :
    weightedBellmanOpQ counterexampleN3D100 β (counterexampleValQ β) = counterexampleValQ β := by
  funext v
  fin_cases v
  · change (1 - β) * weightedStepQ counterexampleN3D100 (counterexampleValQ β) 0 =
        counterexampleValQ β 0
    unfold weightedStepQ
    have hk : counterexampleN3D100.kind 0 = .avg := rfl
    rw [hk]
    dsimp only
    rw [sum_ssgTarget3]
    simp_rw [probNum_cex_0]
    simp [evalTargetQ, counterexampleValQ]
    ring
  · change (1 - β) * weightedStepQ counterexampleN3D100 (counterexampleValQ β) 1 =
        counterexampleValQ β 1
    unfold weightedStepQ
    have hk : counterexampleN3D100.kind 1 = .avg := rfl
    rw [hk]
    dsimp only
    rw [sum_ssgTarget3]
    simp_rw [probNum_cex_1]
    simp [evalTargetQ, counterexampleValQ]
    ring
  · change (1 - β) * weightedStepQ counterexampleN3D100 (counterexampleValQ β) 2 =
        counterexampleValQ β 2
    unfold weightedStepQ
    have hk : counterexampleN3D100.kind 2 = .avg := rfl
    rw [hk]
    dsimp only
    rw [sum_ssgTarget3]
    simp_rw [probNum_cex_2]
    simp [evalTargetQ, counterexampleValQ]

/-- **Concrete `n = 3, D = 100` Threshold-Flip Counterexample (`counterexample_n3_d100_flips_at_inv128`):**
Verified in kernel `decide` / exact rational arithmetic:
1. At `β = 0`, `counterexampleValQ 0 0 = 51 / 100 > 1 / 2`.
2. At `β = 1 / 128 < 4 ^ (-3 : ℤ) = 1 / 64`, `counterexampleValQ (1 / 128) 0 = 104467533 / 209715200 < 1 / 2`,
   flipping the threshold decision across `1 / 2`!
3. This demonstrates why `0 < β < 1 / (n * 16^n)` applies strictly to binary `1/2`-chance arenas
   while general denominator `D` requires `0 < β < (4 * D) ^ (-(2 * n : ℤ))`. -/
theorem counterexample_n3_d100_flips_at_inv128 :
    weightedBellmanOpQ counterexampleN3D100 0 (counterexampleValQ 0) = counterexampleValQ 0 ∧
    weightedBellmanOpQ counterexampleN3D100 (1 / 128) (counterexampleValQ (1 / 128)) =
      counterexampleValQ (1 / 128) ∧
    (1 : ℚ) / 2 < counterexampleValQ 0 0 ∧
    counterexampleValQ 0 0 = 51 / 100 ∧
    ((1 : ℚ) / 128 < (4 : ℚ) ^ (-3 : ℤ)) ∧
    counterexampleValQ (1 / 128) 0 = 104467533 / 209715200 ∧
    counterexampleValQ (1 / 128) 0 < 1 / 2 := by
  refine ⟨counterexampleValQ_is_fixedPoint 0, counterexampleValQ_is_fixedPoint (1 / 128), ?_⟩
  norm_num [counterexampleValQ]

end PNP.CondonSSGStoppingContractionCore
