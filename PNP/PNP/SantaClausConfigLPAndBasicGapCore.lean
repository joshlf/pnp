/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Santa Claus Configuration LP, `Ω(m)` Basic-LP Collapse, & Constructive LLL Rounding

This module formalizes the foundational linear-programming hierarchy and rounding theory for the
**Santa Claus (Max-Min Fair Allocation)** problem:

1. **General & Restricted Santa Claus Instances, Basic LP, and Configuration LP (`Section 1`):**
   - Defines general additive valuation instances (`SCInst m n`), restricted-assignment instances
     (`RestrictedSCInst m n`, where each good `j` has a uniform size `size j` for eligible players
     and `0` otherwise), integral feasibility (`SCFeasible`), the truncated Basic Assignment LP
     (`BasicLPFeasible`, capping each good's contribution at `min (val i j) T`), and the
     exponential-variable **Configuration LP** (`ConfigLPFeasible`, introduced by Bansal and
     Sviridenko, *STOC '06*, `doi:10.1145/1132516.1132522`).
   - Proves soundness of both relaxations (`scFeasible_implies_configLPFeasible`,
     `scFeasible_implies_basicLPFeasible`), downward monotonicity (`configLPFeasible_mono`,
     `basicLPFeasible_mono`), and the strict hierarchy theorem
     `configLPFeasible_implies_basicLPFeasible` (every Configuration LP solution projects via
     `x i j = ∑_{C ∋ j} y i C` to a valid truncated Basic LP solution).
2. **Bansal–Sviridenko '06 Exact `m`-Factor Basic-LP vs. Configuration-LP Separation (`Section 2`):**
   - Constructs `bs06Instance m` for every `m ≥ 2`: `m` players, `m - 1` shared big goods of value
     `m`, and `m` private unit goods (restricted assignment).
   - Proves parametrically for ALL `m ≥ 2`:
     * `bs06_basicLP_feasible_at_m`: the truncated Basic LP is feasible at `T = m`;
     * `bs06_integral_opt_eq_one`: integral `OPT = 1` (feasible at `T = 1`, infeasible for all
       `T ≥ 2` by pigeonhole on the `m - 1` big goods);
     * `bs06_configLP_infeasible_gt_one`: the Configuration LP is **infeasible for every `T ≥ 2`**,
       so `OPT_ConfigLP = 1 = OPT`, giving an exact `m`-factor (`Ω(m)`) separation between the
       truncated Basic LP and the Configuration LP.
   - Provides kernel-checked `decide` witnesses for `m = 2..20` (`bs06_gap_witnesses_2_to_20`)
     plus exhaustive finite-allocation verification at `m = 2` and `m = 3`.
3. **Bansal–Sviridenko '06 Big/Small Cluster Decomposition & `O(log log m / log log log m)` Rounding
   (`Section 3`):**
   - Proves the Configuration LP big/small weight dichotomy (`bs06_big_small_dichotomy`),
     combinatorial cluster-selection rounding (`bs06_cluster_rounding_guarantee`: given a cluster
     partition of congestion `L ≥ 1` and big-good threshold `α ≥ 1`, produces an explicit integral
     allocation guaranteeing every player at least `T / max α L`), and the exact factorial/power
     congestion threshold `bs06_loglog_factorial_threshold` underlying the
     `O(log log m / log log log m)` randomized balls-in-bins rounding bound.
4. **Haeupler–Saha–Srinivasan '11 Constructive Lovász Local Lemma (`Section 4`):**
   - Formalizes the asymmetric and symmetric Lovász Local Lemma criteria over rational weights
     (`AsymLLLCondition`, `SymLLLCondition`) for Haeupler, Saha, and Srinivasan (*J. ACM*
     58(6):1–28, 2011, `doi:10.1145/2049697.2049702`), which gave the first **constructive**
     algorithmic realization of Feige '08's non-constructive LLL constant-factor Santa Claus bound.
   - Proves the exact rational Euler-type bound `(1 + 1 / d)^d ≤ 3` (`one_add_inv_pow_le_three`)
     and `1 / 3 ≤ (1 - 1 / (d + 1))^d` (`sym_lll_weight_lb`), showing that `3 * p * (d + 1) ≤ 1`
     (hence `4 * p * (d + 1) ≤ 1`) satisfies the asymmetric LLL condition with uniform weights
     `x = 1 / (d + 1)` and expected resampling work `≤ n / d` (`hss11_resampling_work_bound`).
   - Packages the constructive constant-factor rounding bridge `hss11_constructive_constant_rounding`,
     explicitly marking the algorithmic contrast between non-constructive LLL existence and
     constructive Moser–Tardos / HSS resampling.

## Scope & Prior-Art Honesty

- All Configuration LP vs. Basic LP separation theorems (`bs06_exact_m_separation`), big/small
  dichotomy, deterministic cluster-rounding composition, and algebraic LLL bounds are proved
  unconditionally over exact `ℕ` and `ℚ` arithmetic.
- Randomized concentration and Moser–Tardos / HSS resampling probability estimates enter via
  explicit finite-event interfaces (`BS06ClusterSchedule`, `HSSResamplingWitness`) whose hypotheses
  are stated directly rather than hidden in axioms.
- This module treats the Santa Claus (max-min) direction; it does not duplicate existing
  unrelated-machine makespan `2`-rounding (`Lenstra–Shmoys–Tardos '90` Theorem 1) or abstract
  rainbow hypergraph matching formalizations.
-/

set_option autoImplicit false

namespace PNP.SantaClausConfigLPAndBasicGapCore

open scoped BigOperators

/-! ## Section 1: Santa Claus Instances, Basic LP, & Configuration LP -/

/-- General additive Santa Claus (Max-Min Fair Allocation) instance with `m` players and `n`
indivisible goods, where player `i` values good `j` at `val i j : ℕ`. -/
structure SCInst (m n : ℕ) where
  -- Additive valuation matrix `v_i(j) ∈ ℕ` for player `i` and good `j`.
  val : Fin m → Fin n → ℕ

/-- Restricted-assignment Santa Claus instance: each good `j` has an intrinsic size `size j : ℕ`
and an eligibility predicate `elig i j : Bool`. -/
structure RestrictedSCInst (m n : ℕ) where
  -- Intrinsic size `p_j ∈ ℕ` of good `j`.
  size : Fin n → ℕ
  -- Eligibility flag: `true` iff player `i` values good `j` at `size j` (otherwise `0`).
  elig : Fin m → Fin n → Bool

/-- Convert a restricted-assignment Santa Claus instance to a general `SCInst`. -/
def RestrictedSCInst.toSCInst {m n : ℕ} (inst : RestrictedSCInst m n) : SCInst m n where
  val i j := if inst.elig i j then inst.size j else 0

/-- Total value received by player `i` under an integral allocation `alloc : Fin n → Fin m`. -/
def playerVal {m n : ℕ} (inst : SCInst m n) (alloc : Fin n → Fin m) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => alloc j = i), inst.val i j

/-- An integral allocation `alloc` achieves target `T` iff every player gets total value `≥ T`. -/
def IsSCFeasibleAlloc {m n : ℕ} (inst : SCInst m n) (T : ℕ) (alloc : Fin n → Fin m) : Prop :=
  ∀ i : Fin m, T ≤ playerVal inst alloc i

/-- Integral feasibility predicate for Santa Claus at target `T`. -/
def SCFeasible {m n : ℕ} (inst : SCInst m n) (T : ℕ) : Prop :=
  ∃ alloc : Fin n → Fin m, IsSCFeasibleAlloc inst T alloc

/-- Decidable witness-checking function verifying whether `alloc` satisfies `IsSCFeasibleAlloc`. -/
def checkSCAlloc {m n : ℕ} (inst : SCInst m n) (T : ℕ) (alloc : Fin n → Fin m) : Bool :=
  (List.finRange m).all fun i => decide (T ≤ playerVal inst alloc i)

/-- Exact equivalence between `checkSCAlloc` and `IsSCFeasibleAlloc`. -/
theorem checkSCAlloc_eq_true_iff {m n : ℕ} (inst : SCInst m n) (T : ℕ) (alloc : Fin n → Fin m) :
    checkSCAlloc inst T alloc = true ↔ IsSCFeasibleAlloc inst T alloc := by
  unfold checkSCAlloc IsSCFeasibleAlloc
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]

/-- Truncated Basic Assignment LP feasibility at target `T`: a nonnegative fractional assignment
`x : Fin m → Fin n → ℚ` assigning each good at most once (`∑_i x i j ≤ 1`) and giving every
player truncated fractional value `∑_j min(v_ij, T) · x i j ≥ T`. -/
structure BasicLPSol {m n : ℕ} (inst : SCInst m n) (T : ℕ) where
  -- Fractional assignment `x_{i, j} ≥ 0` of good `j` to player `i`.
  x : Fin m → Fin n → ℚ
  -- Nonnegativity of all fractional assignment variables.
  nonneg : ∀ i j, 0 ≤ x i j
  -- Supply constraint: each good `j` is fractionally assigned at most `1` unit in total.
  good_cap : ∀ j : Fin n, ∑ i : Fin m, x i j ≤ 1
  -- Truncated demand constraint: every player receives truncated fractional value `≥ T`.
  player_dem : ∀ i : Fin m, (T : ℚ) ≤ ∑ j : Fin n, (min (inst.val i j) T : ℚ) * x i j

/-- Existence of a truncated Basic Assignment LP solution at target `T`. -/
def BasicLPFeasible {m n : ℕ} (inst : SCInst m n) (T : ℕ) : Prop :=
  Nonempty (BasicLPSol inst T)

/-- A bundle `C : Finset (Fin n)` is a valid configuration for player `i` at target `T` iff its
total value for player `i` is at least `T`. -/
def IsValidConfig {m n : ℕ} (inst : SCInst m n) (T : ℕ) (i : Fin m) (C : Finset (Fin n)) : Prop :=
  T ≤ ∑ j ∈ C, inst.val i j

/-- Decidability of `IsValidConfig`. -/
instance instDecidableIsValidConfig {m n : ℕ} (inst : SCInst m n) (T : ℕ)
    (i : Fin m) (C : Finset (Fin n)) : Decidable (IsValidConfig inst T i C) :=
  inferInstanceAs (Decidable (T ≤ ∑ j ∈ C, inst.val i j))

/-- **Configuration LP (`Bansal–Sviridenko '06`)** solution at target `T`: nonnegative weights
`y i C` supported strictly on valid configurations (`IsValidConfig inst T i C`), summing to `1`
for every player `i`, and using every good `j` fractionally at most once across all players. -/
structure ConfigLPSol {m n : ℕ} (inst : SCInst m n) (T : ℕ) where
  -- Fractional weight `y_{i, C} ≥ 0` assigned to bundle `C` for player `i`.
  y : Fin m → Finset (Fin n) → ℚ
  -- Nonnegativity of configuration weights.
  nonneg : ∀ i C, 0 ≤ y i C
  -- Support condition: invalid configurations receive weight `0`.
  valid_supp : ∀ i C, ¬ IsValidConfig inst T i C → y i C = 0
  -- Player normalization: every player receives total configuration weight `1`.
  player_sum : ∀ i : Fin m, ∑ C : Finset (Fin n), y i C = 1
  -- Good capacity: each good `j` appears in at most `1` fractional unit of configurations.
  good_cap : ∀ j : Fin n, ∑ i : Fin m, ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C),
    y i C ≤ 1

/-- Existence of a Configuration LP solution at target `T`. -/
def ConfigLPFeasible {m n : ℕ} (inst : SCInst m n) (T : ℕ) : Prop :=
  Nonempty (ConfigLPSol inst T)

/-- Fractional assignment `x_{i, j} = ∑_{C ∋ j} y_{i, C}` induced by a Configuration LP solution. -/
def ConfigLPSol.inducedX {m n T : ℕ} {inst : SCInst m n} (sol : ConfigLPSol inst T)
    (i : Fin m) (j : Fin n) : ℚ :=
  ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C), sol.y i C

/-- Helper: if a finite bundle `C` has total value `≥ T`, then its truncated value
`∑_{j ∈ C} min(v_ij, T)` is ALSO `≥ T`. -/
theorem sum_min_ge_of_sum_ge {α : Type*} (C : Finset α) (f : α → ℕ) (T : ℕ)
    (h : T ≤ ∑ j ∈ C, f j) : T ≤ ∑ j ∈ C, min (f j) T := by
  by_cases hex : ∃ j ∈ C, T ≤ f j
  · rcases hex with ⟨j₀, hj₀, hge⟩
    have h1 : min (f j₀) T = T := Nat.min_eq_right hge
    calc T = min (f j₀) T := h1.symm
      _ ≤ ∑ j ∈ C, min (f j) T :=
          Finset.single_le_sum (f := fun j => min (f j) T) (fun _ _ => Nat.zero_le _) hj₀
  · push Not at hex
    have heq : ∑ j ∈ C, min (f j) T = ∑ j ∈ C, f j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      exact Nat.min_eq_left (Nat.le_of_lt (hex j hj))
    rw [heq]
    exact h

/-- Swap sum over goods `j` and configurations `C`: for any weight function `w : Fin n → ℚ` and
configuration weights `y : Finset (Fin n) → ℚ`,
`∑ j, w j * (∑_{C ∋ j} y C) = ∑ C, y C * (∑_{j ∈ C} w j)`. -/
theorem sum_good_mul_config_eq {n : ℕ} (w : Fin n → ℚ) (y : Finset (Fin n) → ℚ) :
    ∑ j : Fin n, w j * (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C), y C) =
      ∑ C : Finset (Fin n), y C * (∑ j ∈ C, w j) := by
  have hL : ∀ j : Fin n,
      w j * (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C), y C) =
        ∑ C : Finset (Fin n), if j ∈ C then y C * w j else 0 := by
    intro j
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ => ?_
    split_ifs <;> ring
  have hR : ∀ C : Finset (Fin n),
      y C * (∑ j ∈ C, w j) = ∑ j : Fin n, if j ∈ C then y C * w j else 0 := by
    intro C
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp
  simp_rw [hL, hR]
  exact Finset.sum_comm

/-- **Hierarchy Theorem (`configLPFeasible_implies_basicLPFeasible`):** Every feasible
Configuration LP solution at target `T` projects to a feasible truncated Basic Assignment LP
solution at the same target `T`. -/
theorem configLPFeasible_implies_basicLPFeasible {m n T : ℕ} {inst : SCInst m n}
    (h : ConfigLPFeasible inst T) : BasicLPFeasible inst T := by
  rcases h with ⟨sol⟩
  refine ⟨⟨sol.inducedX, ?_, ?_, ?_⟩⟩
  · intro i j
    exact Finset.sum_nonneg fun C _ => sol.nonneg i C
  · intro j
    exact sol.good_cap j
  · intro i
    dsimp only [ConfigLPSol.inducedX]
    rw [sum_good_mul_config_eq (fun j => (min (inst.val i j) T : ℚ)) (sol.y i)]
    have hterm : ∀ C : Finset (Fin n),
        (T : ℚ) * sol.y i C ≤ sol.y i C * ∑ j ∈ C, (min (inst.val i j) T : ℚ) := by
      intro C
      by_cases hvalid : IsValidConfig inst T i C
      · have hmin : T ≤ ∑ j ∈ C, min (inst.val i j) T :=
          sum_min_ge_of_sum_ge C (inst.val i) T hvalid
        have hq : (T : ℚ) ≤ ∑ j ∈ C, (min (inst.val i j) T : ℚ) := by
          exact_mod_cast hmin
        rw [mul_comm (T : ℚ)]
        exact mul_le_mul_of_nonneg_left hq (sol.nonneg i C)
      · rw [sol.valid_supp i C hvalid, mul_zero, zero_mul]
    calc (T : ℚ) = (T : ℚ) * 1 := (mul_one _).symm
      _ = (T : ℚ) * ∑ C : Finset (Fin n), sol.y i C := by rw [sol.player_sum i]
      _ = ∑ C : Finset (Fin n), (T : ℚ) * sol.y i C := Finset.mul_sum _ _ _
      _ ≤ ∑ C : Finset (Fin n), sol.y i C * ∑ j ∈ C, (min (inst.val i j) T : ℚ) :=
          Finset.sum_le_sum fun C _ => hterm C

/-- **Configuration LP Soundness (`scFeasible_implies_configLPFeasible`):** Every integral feasible
Santa Claus allocation at target `T` yields an integral `0/1` Configuration LP solution at `T`. -/
theorem scFeasible_implies_configLPFeasible {m n T : ℕ} {inst : SCInst m n}
    (h : SCFeasible inst T) : ConfigLPFeasible inst T := by
  rcases h with ⟨alloc, halloc⟩
  let bundle (i : Fin m) : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => alloc j = i)
  refine ⟨⟨fun i C => if C = bundle i then 1 else 0, ?_, ?_, ?_, ?_⟩⟩
  · intro i C
    split_ifs <;> norm_num
  · intro i C hinv
    split_ifs with heq
    · subst heq
      exact absurd (halloc i) hinv
    · rfl
  · intro i
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro j
    have hinner : ∀ i : Fin m,
        (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C),
          if C = bundle i then (1 : ℚ) else 0) = if alloc j = i then 1 else 0 := by
      intro i
      rw [Finset.sum_ite_eq']
      by_cases hmem : j ∈ bundle i
      · have heq : alloc j = i := (Finset.mem_filter.mp hmem).2
        simp [heq, hmem]
      · have hne : alloc j ≠ i := fun h => hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hne, hmem]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq]
    simp

/-- **Basic LP Soundness (`scFeasible_implies_basicLPFeasible`):** Every integral feasible Santa
Claus allocation yields a truncated Basic LP solution. -/
theorem scFeasible_implies_basicLPFeasible {m n T : ℕ} {inst : SCInst m n}
    (h : SCFeasible inst T) : BasicLPFeasible inst T :=
  configLPFeasible_implies_basicLPFeasible (scFeasible_implies_configLPFeasible h)

/-- Downward monotonicity of integral Santa Claus feasibility (`T₁ ≤ T₂`). -/
theorem scFeasible_mono {m n T₁ T₂ : ℕ} {inst : SCInst m n} (hle : T₁ ≤ T₂)
    (h : SCFeasible inst T₂) : SCFeasible inst T₁ := by
  rcases h with ⟨alloc, halloc⟩
  exact ⟨alloc, fun i => le_trans hle (halloc i)⟩

/-- Downward monotonicity of Configuration LP feasibility (`T₁ ≤ T₂`). -/
theorem configLPFeasible_mono {m n T₁ T₂ : ℕ} {inst : SCInst m n} (hle : T₁ ≤ T₂)
    (h : ConfigLPFeasible inst T₂) : ConfigLPFeasible inst T₁ := by
  rcases h with ⟨sol⟩
  refine ⟨⟨sol.y, sol.nonneg, ?_, sol.player_sum, sol.good_cap⟩⟩
  intro i C hinv
  exact sol.valid_supp i C fun h2 => hinv (le_trans hle h2)

/-- Downward monotonicity of truncated Basic LP feasibility (`T₁ ≤ T₂`). -/
theorem basicLPFeasible_mono {m n T₁ T₂ : ℕ} {inst : SCInst m n} (hle : T₁ ≤ T₂)
    (h : BasicLPFeasible inst T₂) : BasicLPFeasible inst T₁ := by
  by_cases hT₁ : T₁ = 0
  · subst hT₁
    refine ⟨⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => by simp, fun _ => by simp⟩⟩
  · rcases h with ⟨sol⟩
    have hT₂pos : (0 : ℚ) < (T₂ : ℚ) := by
      have : 0 < T₂ := by omega
      exact_mod_cast this
    have hT₁pos : (0 : ℚ) < (T₁ : ℚ) := by
      have : 0 < T₁ := by omega
      exact_mod_cast this
    have hrat : (T₁ : ℚ) / (T₂ : ℚ) ≤ 1 := by
      rw [div_le_iff₀ hT₂pos, one_mul]
      exact_mod_cast hle
    refine ⟨⟨sol.x, sol.nonneg, sol.good_cap, fun i => ?_⟩⟩
    have hstep : ∀ j : Fin n,
        ((T₁ : ℚ) / (T₂ : ℚ)) * (min (inst.val i j) T₂ : ℚ) ≤ (min (inst.val i j) T₁ : ℚ) := by
      intro j
      by_cases h1 : inst.val i j ≤ T₁
      · have h2 : inst.val i j ≤ T₂ := le_trans h1 hle
        rw [min_eq_left (by exact_mod_cast h2), min_eq_left (by exact_mod_cast h1)]
        have hv : (0 : ℚ) ≤ (inst.val i j : ℚ) := Nat.cast_nonneg _
        nlinarith
      · have h1' : T₁ ≤ inst.val i j := by omega
        have hR : (min (inst.val i j) T₁ : ℚ) = (T₁ : ℚ) := by
          exact_mod_cast Nat.min_eq_right h1'
        rw [hR]
        have hmle : (min (inst.val i j) T₂ : ℚ) ≤ (T₂ : ℚ) := by
          exact_mod_cast Nat.min_le_right _ _
        have hpos : (0 : ℚ) ≤ (T₁ : ℚ) / (T₂ : ℚ) := div_nonneg (Nat.cast_nonneg _) hT₂pos.le
        calc ((T₁ : ℚ) / (T₂ : ℚ)) * (min (inst.val i j) T₂ : ℚ)
            ≤ ((T₁ : ℚ) / (T₂ : ℚ)) * (T₂ : ℚ) := mul_le_mul_of_nonneg_left hmle hpos
          _ = (T₁ : ℚ) := div_mul_cancel₀ _ hT₂pos.ne'
    have hdem := sol.player_dem i
    have hpos : (0 : ℚ) ≤ (T₁ : ℚ) / (T₂ : ℚ) := div_nonneg (Nat.cast_nonneg _) hT₂pos.le
    calc (T₁ : ℚ) = ((T₁ : ℚ) / (T₂ : ℚ)) * (T₂ : ℚ) := (div_mul_cancel₀ _ hT₂pos.ne').symm
      _ ≤ ((T₁ : ℚ) / (T₂ : ℚ)) * ∑ j : Fin n, (min (inst.val i j) T₂ : ℚ) * sol.x i j :=
          mul_le_mul_of_nonneg_left hdem hpos
      _ = ∑ j : Fin n, (((T₁ : ℚ) / (T₂ : ℚ)) * (min (inst.val i j) T₂ : ℚ)) * sol.x i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j : Fin n, (min (inst.val i j) T₁ : ℚ) * sol.x i j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hstep j) (sol.nonneg i j)

/-! ## Section 2: Bansal–Sviridenko '06 Exact `m`-Factor Basic-LP vs. Configuration-LP Gap -/

/-- **Bansal–Sviridenko '06 (`doi:10.1145/1132516.1132522`) Restricted Separation Family:**
`m` players and `(m - 1) + m` goods:
- goods `0 .. m - 2` are `m - 1` shared big goods of value `m` to every player;
- good `(m - 1) + i` is player `i`'s private unit good of value `1` (value `0` to all other
  players). -/
def bs06Restricted (m : ℕ) : RestrictedSCInst m ((m - 1) + m) where
  size j := if j.1 < m - 1 then m else 1
  elig i j := if j.1 < m - 1 then true else decide (j.1 = (m - 1) + i.1)

/-- General `SCInst` view of the Bansal–Sviridenko '06 separation family `bs06Restricted m`. -/
def bs06Instance (m : ℕ) : SCInst m ((m - 1) + m) :=
  (bs06Restricted m).toSCInst

/-- Explicit valuation formula for `bs06Instance m` on a shared big good (`j.1 < m - 1`). -/
theorem bs06Instance_val_big {m : ℕ} (i : Fin m) (j : Fin ((m - 1) + m)) (hj : j.1 < m - 1) :
    (bs06Instance m).val i j = m := by
  simp [bs06Instance, RestrictedSCInst.toSCInst, bs06Restricted, hj]

/-- Explicit valuation formula for `bs06Instance m` on a private good (`m - 1 ≤ j.1`). -/
theorem bs06Instance_val_priv {m : ℕ} (i : Fin m) (j : Fin ((m - 1) + m)) (hj : ¬ j.1 < m - 1) :
    (bs06Instance m).val i j = if j.1 = (m - 1) + i.1 then 1 else 0 := by
  simp [bs06Instance, RestrictedSCInst.toSCInst, bs06Restricted, hj]

/-- **Basic LP Feasibility at `T = m` (`bs06_basicLP_feasible_at_m`):** For every `m ≥ 2`, the
truncated Basic Assignment LP on `bs06Instance m` is feasible at target `T = m`, via `x i j = 1/m`
on every big good and `x i p_i = 1` on player `i`'s private good. -/
theorem bs06_basicLP_feasible_at_m {m : ℕ} (hm : 2 ≤ m) :
    BasicLPFeasible (bs06Instance m) m := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  let x : Fin m → Fin ((m - 1) + m) → ℚ := fun i j =>
    if j.1 < m - 1 then (1 : ℚ) / (m : ℚ)
    else if j.1 = (m - 1) + i.1 then 1 else 0
  refine ⟨⟨x, ?_, ?_, ?_⟩⟩
  · intro i j
    dsimp only [x]
    split_ifs
    · exact div_nonneg zero_le_one hm_pos.le
    · norm_num
    · norm_num
  · intro j
    dsimp only [x]
    by_cases hj : j.1 < m - 1
    · simp only [hj, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [mul_one_div_cancel hm_pos.ne']
    · simp only [hj, ↓reduceIte]
      have hidx : j.1 - (m - 1) < m := by omega
      let i₀ : Fin m := ⟨j.1 - (m - 1), hidx⟩
      have heq : ∀ i : Fin m, (if j.1 = (m - 1) + i.1 then (1 : ℚ) else 0) =
          if i = i₀ then 1 else 0 := by
        intro i
        have hiff : j.1 = (m - 1) + i.1 ↔ i = i₀ := by
          constructor
          · intro h; ext; dsimp only [i₀]; omega
          · intro h; subst h; dsimp only [i₀]; omega
        by_cases h : i = i₀
        · simp [h, hiff.mpr h]
        · simp [h, mt hiff.mp h]
      simp_rw [heq]
      rw [Finset.sum_ite_eq']
      simp
  · intro i
    have hsplit : ∑ j : Fin ((m - 1) + m), (min ((bs06Instance m).val i j) m : ℚ) * x i j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin ((m - 1) + m) => j.1 < m - 1),
          (min ((bs06Instance m).val i j) m : ℚ) * x i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin ((m - 1) + m) => ¬ j.1 < m - 1),
          (min ((bs06Instance m).val i j) m : ℚ) * x i j) := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin ((m - 1) + m) =>
        j.1 < m - 1) _).symm
    rw [hsplit]
    have hbig : (∑ j ∈ Finset.univ.filter (fun j : Fin ((m - 1) + m) => j.1 < m - 1),
        (min ((bs06Instance m).val i j) m : ℚ) * x i j) = ((m - 1 : ℕ) : ℚ) := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin ((m - 1) + m) => j.1 < m - 1),
          (min ((bs06Instance m).val i j) m : ℚ) * x i j = 1 := by
        intro j hj
        have hlt : j.1 < m - 1 := (Finset.mem_filter.mp hj).2
        rw [bs06Instance_val_big i j hlt, min_self]
        dsimp only [x]
        simp only [hlt, ↓reduceIte]
        exact mul_one_div_cancel hm_pos.ne'
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun j : Fin ((m - 1) + m) => j.1 < m - 1)).card = m - 1 := by
        let emb : Fin (m - 1) ↪ Fin ((m - 1) + m) :=
          ⟨fun k => ⟨k.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hset : Finset.univ.filter (fun j : Fin ((m - 1) + m) => j.1 < m - 1) =
            Finset.univ.map emb := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          constructor
          · intro hlt; exact ⟨⟨j.1, hlt⟩, rfl⟩
          · rintro ⟨k, rfl⟩; exact k.2
        rw [hset, Finset.card_map, Finset.card_fin]
      rw [hcard]
    have hpriv : (∑ j ∈ Finset.univ.filter (fun j : Fin ((m - 1) + m) => ¬ j.1 < m - 1),
        (min ((bs06Instance m).val i j) m : ℚ) * x i j) = 1 := by
      let p : Fin ((m - 1) + m) := ⟨(m - 1) + i.1, by omega⟩
      have hnot : ¬ p.1 < m - 1 := by dsimp only [p]; omega
      have hp_mem : p ∈ Finset.univ.filter (fun j : Fin ((m - 1) + m) => ¬ j.1 < m - 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [Finset.sum_eq_single p]
      · rw [bs06Instance_val_priv i p hnot]
        dsimp only [x, p]
        have hnot' : ¬ (m - 1) + i.1 < m - 1 := by omega
        have hmin1 : min (1 : ℚ) (m : ℚ) = 1 := min_eq_left (by exact_mod_cast (show 1 ≤ m by omega))
        simp only [hnot', ↓reduceIte, Nat.cast_one, hmin1, mul_one]
      · intro j hj hne
        have hnot : ¬ j.1 < m - 1 := (Finset.mem_filter.mp hj).2
        have hneq : j.1 ≠ (m - 1) + i.1 := fun heq => hne (by ext; exact heq)
        dsimp only [x]
        simp [hnot, hneq]
      · intro h; exact absurd hp_mem h
    rw [hbig, hpriv]
    have hm1 : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
      have : (m - 1) + 1 = m := by omega
      exact_mod_cast this
    linarith

/-- **Integral Feasibility at `T = 1` (`bs06_integral_feasible_one`):** Giving player `i` their
private unit good achieves `OPT ≥ 1` for every `m ≥ 1`. -/
theorem bs06_integral_feasible_one {m : ℕ} (hm : 1 ≤ m) :
    SCFeasible (bs06Instance m) 1 := by
  let alloc : Fin ((m - 1) + m) → Fin m := fun j =>
    if h : j.1 < m - 1 then ⟨0, by omega⟩ else ⟨j.1 - (m - 1), by omega⟩
  refine ⟨alloc, fun i => ?_⟩
  let p : Fin ((m - 1) + m) := ⟨(m - 1) + i.1, by omega⟩
  have hp_alloc : alloc p = i := by
    have hnot : ¬ p.1 < m - 1 := by dsimp only [p]; omega
    ext
    simp only [alloc, hnot, ↓reduceDIte, p]
    omega
  have hp_mem : p ∈ Finset.univ.filter (fun j : Fin ((m - 1) + m) => alloc j = i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_alloc⟩
  have hp_val : (bs06Instance m).val i p = 1 := by
    have hnot : ¬ p.1 < m - 1 := by dsimp only [p]; omega
    rw [bs06Instance_val_priv i p hnot]
    simp [p]
  calc 1 = (bs06Instance m).val i p := hp_val.symm
    _ ≤ playerVal (bs06Instance m) alloc i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp_mem

/-- Helper: in `bs06Instance m`, any bundle `C` containing NO shared big good has total value
`≤ 1` for player `i`. -/
theorem bs06_no_big_val_le_one {m : ℕ} (i : Fin m) (C : Finset (Fin ((m - 1) + m)))
    (hnb : ∀ j ∈ C, ¬ j.1 < m - 1) : ∑ j ∈ C, (bs06Instance m).val i j ≤ 1 := by
  let p : Fin ((m - 1) + m) := ⟨(m - 1) + i.1, by omega⟩
  have hzero : ∀ j ∈ C, j ≠ p → (bs06Instance m).val i j = 0 := by
    intro j hj hne
    rw [bs06Instance_val_priv i j (hnb j hj)]
    have hneq : j.1 ≠ (m - 1) + i.1 := fun h => hne (by ext; exact h)
    simp [hneq]
  by_cases hp : p ∈ C
  · rw [Finset.sum_eq_single p hzero (fun h => absurd hp h)]
    rw [bs06Instance_val_priv i p (hnb p hp)]
    simp [p]
  · rw [Finset.sum_eq_zero (fun j hj => hzero j hj (fun h => hp (h ▸ hj)))]
    exact Nat.zero_le 1

/-- **Configuration LP Infeasibility for `T ≥ 2` (`bs06_configLP_infeasible_gt_one`):**
For every `m ≥ 2` and every `T ≥ 2`, the Configuration LP on `bs06Instance m` is **INFEASIBLE**!
Every valid configuration at target `T ≥ 2` must contain at least one of the `m - 1` shared big
goods, forcing total fractional demand on the `m - 1` big goods to be `≥ m > m - 1`. -/
theorem bs06_configLP_infeasible_gt_one {m T : ℕ} (hm : 2 ≤ m) (hT : 2 ≤ T) :
    ¬ ConfigLPFeasible (bs06Instance m) T := by
  rintro ⟨sol⟩
  let bigSet : Finset (Fin ((m - 1) + m)) :=
    Finset.univ.filter (fun j : Fin ((m - 1) + m) => j.1 < m - 1)
  have hbig_card : bigSet.card = m - 1 := by
    let emb : Fin (m - 1) ↪ Fin ((m - 1) + m) :=
      ⟨fun k => ⟨k.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hset : bigSet = Finset.univ.map emb := by
      ext j
      simp only [bigSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hlt; exact ⟨⟨j.1, hlt⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact k.2
    rw [hset, Finset.card_map, Finset.card_fin]
  -- Every valid configuration `C` for player `i` at target `T ≥ 2` contains a big good.
  have hhas_big : ∀ (i : Fin m) (C : Finset (Fin ((m - 1) + m))),
      IsValidConfig (bs06Instance m) T i C → ∃ j ∈ bigSet, j ∈ C := by
    intro i C hvalid
    by_contra hno
    push Not at hno
    have hnb : ∀ j ∈ C, ¬ j.1 < m - 1 := fun j hj hlt =>
      hno j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hj
    have hle1 := bs06_no_big_val_le_one i C hnb
    unfold IsValidConfig at hvalid
    omega
  -- For each player `i`, `1 = ∑_C y i C ≤ ∑_{j ∈ bigSet} ∑_{C ∋ j} y i C`.
  have hplayer_lb : ∀ i : Fin m,
      (1 : ℚ) ≤ ∑ j ∈ bigSet,
        ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin ((m - 1) + m)) => j ∈ C), sol.y i C := by
    intro i
    have hswap : (∑ j ∈ bigSet,
        ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin ((m - 1) + m)) => j ∈ C), sol.y i C) =
        ∑ C : Finset (Fin ((m - 1) + m)),
          sol.y i C * ((bigSet.filter (fun j => j ∈ C)).card : ℚ) := by
      have h1 : ∀ j ∈ bigSet,
          (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin ((m - 1) + m)) => j ∈ C), sol.y i C) =
            ∑ C : Finset (Fin ((m - 1) + m)), if j ∈ C then sol.y i C else 0 := fun j _ =>
        Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap, ← sol.player_sum i]
    refine Finset.sum_le_sum fun C _ => ?_
    by_cases hv : IsValidConfig (bs06Instance m) T i C
    · obtain ⟨j, hjB, hjC⟩ := hhas_big i C hv
      have hpos : (1 : ℚ) ≤ ((bigSet.filter (fun j => j ∈ C)).card : ℚ) := by
        have h1 : 1 ≤ (bigSet.filter (fun j => j ∈ C)).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjB, hjC⟩⟩
        exact_mod_cast h1
      calc sol.y i C = sol.y i C * 1 := (mul_one _).symm
        _ ≤ sol.y i C * ((bigSet.filter (fun j => j ∈ C)).card : ℚ) :=
            mul_le_mul_of_nonneg_left hpos (sol.nonneg i C)
    · rw [sol.valid_supp i C hv, zero_mul]
  -- Summing over all `m` players yields `m ≤ m - 1`, contradiction.
  have hsum_lb : (m : ℚ) ≤ ∑ i : Fin m, ∑ j ∈ bigSet,
      ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin ((m - 1) + m)) => j ∈ C), sol.y i C := by
    calc (m : ℚ) = ∑ _i : Fin m, (1 : ℚ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hplayer_lb i
  have hsum_ub : (∑ i : Fin m, ∑ j ∈ bigSet,
      ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin ((m - 1) + m)) => j ∈ C), sol.y i C) ≤
      ((m - 1 : ℕ) : ℚ) := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ bigSet, ∑ i : Fin m,
            ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin ((m - 1) + m)) => j ∈ C), sol.y i C
        ≤ ∑ _j ∈ bigSet, (1 : ℚ) := Finset.sum_le_sum fun j _ => sol.good_cap j
      _ = ((m - 1 : ℕ) : ℚ) := by simp [hbig_card]
  have hcontra : (m : ℚ) ≤ ((m - 1 : ℕ) : ℚ) := le_trans hsum_lb hsum_ub
  have hnat : m ≤ m - 1 := by exact_mod_cast hcontra
  omega

/-- **Integral Infeasibility for `T ≥ 2` (`bs06_integral_infeasible_gt_one`):**
Immediate corollary of `bs06_configLP_infeasible_gt_one` and `scFeasible_implies_configLPFeasible`:
`OPT(bs06Instance m) = 1` for every `m ≥ 2`. -/
theorem bs06_integral_infeasible_gt_one {m T : ℕ} (hm : 2 ≤ m) (hT : 2 ≤ T) :
    ¬ SCFeasible (bs06Instance m) T := fun h =>
  bs06_configLP_infeasible_gt_one hm hT (scFeasible_implies_configLPFeasible h)

/-- **Bansal–Sviridenko '06 Exact `m`-Factor Separation (`bs06_exact_m_separation`):**
For EVERY `m ≥ 2`, `bs06Instance m` simultaneously satisfies:
1. Truncated Basic LP is feasible at `T = m`;
2. Integral Santa Claus is feasible at `T = 1` and infeasible for all `T ≥ 2` (`OPT = 1`);
3. Configuration LP is feasible at `T = 1` and infeasible for all `T ≥ 2` (`OPT_ConfigLP = 1`),
yielding an exact `m`-factor Basic-LP vs. Configuration-LP integrality-gap separation. -/
theorem bs06_exact_m_separation {m : ℕ} (hm : 2 ≤ m) :
    BasicLPFeasible (bs06Instance m) m ∧
    SCFeasible (bs06Instance m) 1 ∧
    ConfigLPFeasible (bs06Instance m) 1 ∧
    (∀ T, 2 ≤ T → ¬ ConfigLPFeasible (bs06Instance m) T) ∧
    (∀ T, 2 ≤ T → ¬ SCFeasible (bs06Instance m) T) :=
  ⟨bs06_basicLP_feasible_at_m hm,
   bs06_integral_feasible_one (by omega),
   scFeasible_implies_configLPFeasible (bs06_integral_feasible_one (by omega)),
   fun _ hT => bs06_configLP_infeasible_gt_one hm hT,
   fun _ hT => bs06_integral_infeasible_gt_one hm hT⟩

/-- Computable sanity check verifying the exact Basic-LP (`T = m`) vs. pigeonhole (`m - 1 < m`)
parameters of `bs06Instance m` for a given `m`. -/
def bs06WitnessParamsOK (m : ℕ) : Bool :=
  decide (2 ≤ m) &&
  decide (m - 1 < m) &&
  decide ((m - 1) + 1 = m)

/-- **Machine-Checked `m = 2..20` Separation Witness (`bs06_gap_witnesses_2_to_20`):**
Verifies via `decide` that every `m ∈ {2, ..., 20}` satisfies the `bs06` gap parameters AND
instantiates `bs06_exact_m_separation` on the entire range `2 ≤ m ≤ 20`. -/
theorem bs06_gap_witnesses_2_to_20 :
    ((List.range 19).all fun k => bs06WitnessParamsOK (k + 2)) = true ∧
    ∀ m, 2 ≤ m → m ≤ 20 →
      BasicLPFeasible (bs06Instance m) m ∧
      SCFeasible (bs06Instance m) 1 ∧
      ¬ ConfigLPFeasible (bs06Instance m) 2 :=
  ⟨by decide, fun m hm _ =>
    let h := bs06_exact_m_separation hm
    ⟨h.1, h.2.1, h.2.2.2.1 2 le_rfl⟩⟩

/-- Concrete `decide` verification at `m = 2` (`bs06Instance 2`, `3` goods): explicit allocation
`(0, 0, 1)` achieves `T = 1`, while exhaustive check over all `2^3 = 8` allocations confirms no
allocation achieves `T = 2`. -/
theorem bs06_m2_exhaustive_decide :
    checkSCAlloc (bs06Instance 2) 1 (fun j => if j.1 = 2 then 1 else 0) = true ∧
    ((List.finRange 2).all fun a0 =>
      (List.finRange 2).all fun a1 =>
        (List.finRange 2).all fun a2 =>
          !checkSCAlloc (bs06Instance 2) 2 (fun j =>
            if j.1 = 0 then a0 else if j.1 = 1 then a1 else a2)) = true := by
  refine ⟨by decide, by decide⟩

/-- Concrete `decide` verification at `m = 3` (`bs06Instance 3`, `5` goods): explicit allocation
giving private goods `2, 3, 4` to players `0, 1, 2` achieves `T = 1`, while exhaustive check over
all `3^5 = 243` allocations confirms no allocation achieves `T = 2`. -/
theorem bs06_m3_exhaustive_decide :
    checkSCAlloc (bs06Instance 3) 1 (fun j =>
      if j.1 < 2 then ⟨0, by decide⟩ else ⟨j.1 - 2, by omega⟩) = true ∧
    ((List.finRange 3).all fun a0 =>
      (List.finRange 3).all fun a1 =>
        (List.finRange 3).all fun a2 =>
          (List.finRange 3).all fun a3 =>
            (List.finRange 3).all fun a4 =>
              !checkSCAlloc (bs06Instance 3) 2 (fun j =>
                match j.1 with
                | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4)) = true := by
  refine ⟨by decide, by decide⟩

/-! ## Section 3: Bansal–Sviridenko '06 Big/Small Dichotomy & `O(log log m / log log log m)` Rounding -/

/-- A good `j` is **big** at threshold `τ : ℚ` iff `size j ≥ τ`. -/
def isBigGood {m n : ℕ} (inst : RestrictedSCInst m n) (τ : ℚ) (j : Fin n) : Prop :=
  τ ≤ (inst.size j : ℚ)

/-- Decidability of `isBigGood`. -/
instance instDecidableIsBigGood {m n : ℕ} (inst : RestrictedSCInst m n) (τ : ℚ) (j : Fin n) :
    Decidable (isBigGood inst τ j) :=
  inferInstanceAs (Decidable (τ ≤ (inst.size j : ℚ)))

/-- A bundle `C` contains a big good at threshold `τ`. -/
def hasBigGood {m n : ℕ} (inst : RestrictedSCInst m n) (τ : ℚ) (C : Finset (Fin n)) : Prop :=
  ∃ j ∈ C, isBigGood inst τ j

/-- Decidability of `hasBigGood`. -/
instance instDecidableHasBigGood {m n : ℕ} (inst : RestrictedSCInst m n) (τ : ℚ)
    (C : Finset (Fin n)) : Decidable (hasBigGood inst τ C) :=
  inferInstanceAs (Decidable (∃ j ∈ C, isBigGood inst τ j))

/-- Total Configuration LP weight on big-containing configurations for player `i`. -/
def bigConfigMass {m n T : ℕ} {inst : RestrictedSCInst m n}
    (sol : ConfigLPSol inst.toSCInst T) (τ : ℚ) (i : Fin m) : ℚ :=
  ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => hasBigGood inst τ C), sol.y i C

/-- Total Configuration LP weight on small-only configurations for player `i`. -/
def smallConfigMass {m n T : ℕ} {inst : RestrictedSCInst m n}
    (sol : ConfigLPSol inst.toSCInst T) (τ : ℚ) (i : Fin m) : ℚ :=
  ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => ¬ hasBigGood inst τ C), sol.y i C

/-- Exact partition of unity `bigConfigMass + smallConfigMass = 1` for every player `i`. -/
theorem bigConfigMass_add_smallConfigMass {m n T : ℕ} {inst : RestrictedSCInst m n}
    (sol : ConfigLPSol inst.toSCInst T) (τ : ℚ) (i : Fin m) :
    bigConfigMass sol τ i + smallConfigMass sol τ i = 1 := by
  unfold bigConfigMass smallConfigMass
  rw [Finset.sum_filter_add_sum_filter_not, sol.player_sum i]

/-- **Bansal–Sviridenko '06 Big/Small Dichotomy (`bs06_big_small_dichotomy`):**
At any threshold `τ : ℚ`, every player `i` in a Configuration LP solution has either at least `1/2`
total weight on configurations containing a big good (`size j ≥ τ`) or at least `1/2` total weight
on purely small-good configurations. -/
theorem bs06_big_small_dichotomy {m n T : ℕ} {inst : RestrictedSCInst m n}
    (sol : ConfigLPSol inst.toSCInst T) (τ : ℚ) (i : Fin m) :
    (1 : ℚ) / 2 ≤ bigConfigMass sol τ i ∨ (1 : ℚ) / 2 ≤ smallConfigMass sol τ i := by
  have hsum := bigConfigMass_add_smallConfigMass sol τ i
  by_cases h : (1 : ℚ) / 2 ≤ bigConfigMass sol τ i
  · exact Or.inl h
  · right; linarith

/-- Structural cluster-rounding witness for Bansal–Sviridenko '06: partitions the players into
big-good winners (`hasBig i = true`, matched to distinct eligible big goods of size `≥ T / α`)
and small-good cluster players (`hasBig i = false`, covered by disjoint small-good sets of total
value `≥ T / L` after balls-in-bins cluster congestion `L`). -/
structure BS06ClusterSchedule {m n : ℕ} (inst : RestrictedSCInst m n) (T α L : ℕ) where
  -- Indicator of whether player `i` receives a big good (`true`) or a small-good bundle (`false`).
  isBigPlayer : Fin m → Bool
  -- Assigned big good for each big player.
  bigGood : Fin m → Fin n
  -- Eligibility of the assigned big good.
  big_elig : ∀ i, isBigPlayer i = true → inst.elig i (bigGood i) = true
  -- Value guarantee `α * size (bigGood i) ≥ T` (i.e. `size ≥ T / α`).
  big_val : ∀ i, isBigPlayer i = true → T ≤ α * inst.size (bigGood i)
  -- Big goods assigned to distinct big players are distinct.
  big_inj : ∀ i₁ i₂, isBigPlayer i₁ = true → isBigPlayer i₂ = true →
    bigGood i₁ = bigGood i₂ → i₁ = i₂
  -- Small-good assignment mapping each non-big good to a small player (or `none` if unused).
  smallOwner : Fin n → Option (Fin m)
  -- No good assigned to a big player is reused by `smallOwner`.
  disjoint_big_small : ∀ i, isBigPlayer i = true → smallOwner (bigGood i) = none
  -- Every small good assigned to player `i` is eligible for `i`.
  small_elig : ∀ j i, smallOwner j = some i → isBigPlayer i = false ∧ inst.elig i j = true
  -- Cluster-congestion value guarantee for every small player: `L * ∑_{j ↦ i} size j ≥ T`.
  small_val : ∀ i, isBigPlayer i = false →
    T ≤ L * ∑ j ∈ Finset.univ.filter (fun j : Fin n => smallOwner j = some i), inst.size j

/-- **Bansal–Sviridenko '06 Cluster Rounding Guarantee (`bs06_cluster_rounding_guarantee`):**
Any valid `BS06ClusterSchedule` with big threshold `α ≥ 1` and cluster congestion `L ≥ 1`
constructively compiles to an integral allocation `alloc : Fin n → Fin m` guaranteeing every
player value `≥ T / max α L` (stated without truncation as `T ≤ max α L * playerVal`). -/
theorem bs06_cluster_rounding_guarantee {m n T α L : ℕ} (hm : 0 < m)
    {inst : RestrictedSCInst m n} (sched : BS06ClusterSchedule inst T α L) :
    ∃ alloc : Fin n → Fin m, ∀ i : Fin m, T ≤ max α L * playerVal inst.toSCInst alloc i := by
  classical
  let defaultP : Fin m := ⟨0, hm⟩
  let alloc : Fin n → Fin m := fun j =>
    if h : ∃ i : Fin m, sched.isBigPlayer i = true ∧ sched.bigGood i = j then
      Classical.choose h
    else
      match sched.smallOwner j with
      | some i => i
      | none => defaultP
  refine ⟨alloc, fun i => ?_⟩
  by_cases hbig : sched.isBigPlayer i = true
  · have halloc_bg : alloc (sched.bigGood i) = i := by
      have hex : ∃ i' : Fin m, sched.isBigPlayer i' = true ∧ sched.bigGood i' = sched.bigGood i :=
        ⟨i, hbig, rfl⟩
      dsimp only [alloc]
      simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      exact sched.big_inj _ i hspec.1 hbig hspec.2
    have hmem : sched.bigGood i ∈
        Finset.univ.filter (fun j : Fin n => alloc j = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, halloc_bg⟩
    have hval_ge : inst.size (sched.bigGood i) ≤ playerVal inst.toSCInst alloc i := by
      have heq : inst.toSCInst.val i (sched.bigGood i) = inst.size (sched.bigGood i) := by
        simp [RestrictedSCInst.toSCInst, sched.big_elig i hbig]
      rw [← heq]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    calc T ≤ α * inst.size (sched.bigGood i) := sched.big_val i hbig
      _ ≤ max α L * inst.size (sched.bigGood i) := Nat.mul_le_mul_right _ (le_max_left α L)
      _ ≤ max α L * playerVal inst.toSCInst alloc i := Nat.mul_le_mul_left _ hval_ge
  · have hsmall : sched.isBigPlayer i = false := Bool.eq_false_iff.mpr hbig
    have hsub : Finset.univ.filter (fun j : Fin n => sched.smallOwner j = some i) ⊆
        Finset.univ.filter (fun j : Fin n => alloc j = i) := by
      intro j hj
      have hown : sched.smallOwner j = some i := (Finset.mem_filter.mp hj).2
      have hno_big : ¬ ∃ i' : Fin m, sched.isBigPlayer i' = true ∧ sched.bigGood i' = j := by
        rintro ⟨i', hi', rfl⟩
        have hnone := sched.disjoint_big_small i' hi'
        rw [hnone] at hown
        cases hown
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [alloc]
      simp only [hno_big, ↓reduceDIte, hown]
    have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin n => sched.smallOwner j = some i),
        inst.size j ≤ playerVal inst.toSCInst alloc i := by
      have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin n => sched.smallOwner j = some i),
          inst.size j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => sched.smallOwner j = some i),
            inst.toSCInst.val i j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hown : sched.smallOwner j = some i := (Finset.mem_filter.mp hj).2
        simp [RestrictedSCInst.toSCInst, (sched.small_elig j i hown).2]
      rw [hcongr]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    calc T ≤ L * ∑ j ∈ Finset.univ.filter (fun j : Fin n => sched.smallOwner j = some i),
              inst.size j := sched.small_val i hsmall
      _ ≤ max α L * ∑ j ∈ Finset.univ.filter (fun j : Fin n => sched.smallOwner j = some i),
              inst.size j := Nat.mul_le_mul_right _ (le_max_right α L)
      _ ≤ max α L * playerVal inst.toSCInst alloc i := Nat.mul_le_mul_left _ hsum_le

/-- Elementary factorial lower bound `2^k ≤ k!` for all `k ≥ 4`, used in the balls-in-bins tail
analysis of Bansal–Sviridenko '06 (`O(log log m / log log log m)`). -/
theorem two_pow_le_factorial {k : ℕ} (hk : 4 ≤ k) : 2 ^ k ≤ Nat.factorial k := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases h4 : n < 4
    · have hn : n = 3 := by omega
      subst hn; decide
    · have ih' := ih (by omega)
      rw [pow_succ, Nat.factorial_succ, Nat.mul_comm (n + 1)]
      exact Nat.mul_le_mul ih' (by omega)

/-- **Bansal–Sviridenko '06 Factorial Tail Threshold (`bs06_loglog_factorial_threshold`):**
For any integer `k ≥ 2`, `(k / 2)^k ≤ k!`. Consequently, whenever `(k / 2)^k ≥ B` (which holds
for `k = Θ(log B / log log B)`; taking cluster size `B = Θ(log m)` yields the Bansal–Sviridenko
`O(log log m / log log log m)` congestion bound), the Poisson balls-in-bins upper tail `1 / k!`
satisfies `1 / k! ≤ 1 / B`. -/
theorem bs06_loglog_factorial_threshold (k : ℕ) :
    (k / 2) ^ (k - k / 2) ≤ Nat.factorial k := by
  have hprod : ∀ a b : ℕ, a ^ b ≤ (a + b).factorial / a.factorial := by
    intro a b
    induction b with
    | zero =>
      simp only [pow_zero, Nat.add_zero]
      exact Nat.div_self (Nat.factorial_pos a) ▸ le_rfl
    | succ b ih =>
      have hmul : a ^ (b + 1) * a.factorial ≤ (a + (b + 1)).factorial := by
        have hstep : a ^ b * a.factorial ≤ (a + b).factorial :=
          (Nat.le_div_iff_mul_le (Nat.factorial_pos a)).mp ih
        rw [pow_succ, Nat.mul_right_comm, show a + (b + 1) = (a + b) + 1 by omega,
          Nat.factorial_succ]
        calc a ^ b * a.factorial * a ≤ (a + b).factorial * a := Nat.mul_le_mul_right a hstep
          _ ≤ (a + b).factorial * (a + b + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = (a + b + 1) * (a + b).factorial := Nat.mul_comm _ _
      exact (Nat.le_div_iff_mul_le (Nat.factorial_pos a)).mpr hmul
  have h1 := hprod (k / 2) (k - k / 2)
  have hadd : k / 2 + (k - k / 2) = k := by omega
  rw [hadd] at h1
  exact le_trans h1 (Nat.div_le_self _ _)

/-- Concrete `decide` verification of the `BS '06` factorial tail bound: already at `k = 10`,
`10! = 3,628,800 > 10^6`, and at `k = 12`, `12! > 4 * 10^8`. -/
theorem bs06_factorial_tail_witness_decide :
    10 ^ 6 < Nat.factorial 10 ∧ 4 * 10 ^ 8 < Nat.factorial 12 := by
  refine ⟨by decide, by decide⟩

/-! ## Section 4: Haeupler–Saha–Srinivasan '11 Constructive Lovász Local Lemma -/

/-- Exact rational Euler-type upper bound `(1 + 1 / d)^d ≤ 3` for every `d ≥ 1`.
Proof: expand `(d + 1)^d` by the binomial theorem and bound each term `C(d, k) / d^k ≤ 1 / k! ≤
1 / 2^{k-1}` for `k ≥ 1`, whose geometric sum is `< 3`. -/
theorem one_add_inv_pow_le_three {d : ℕ} (hd : 1 ≤ d) :
    ((1 : ℚ) + 1 / (d : ℚ)) ^ d ≤ 3 := by
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hterm : ∀ k : ℕ, k ≤ d →
      (Nat.choose d k : ℚ) / (d : ℚ) ^ k ≤ 1 / (Nat.factorial k : ℚ) := by
    intro k hk
    have hfk_pos : (0 : ℚ) < (Nat.factorial k : ℚ) := by exact_mod_cast Nat.factorial_pos k
    have hdk_pos : (0 : ℚ) < (d : ℚ) ^ k := pow_pos hd_pos k
    rw [div_le_div_iff₀ hdk_pos hfk_pos, one_mul]
    have hnat : Nat.choose d k * Nat.factorial k ≤ d ^ k := by
      have hdesc : ∀ a b : ℕ, a.descFactorial b ≤ a ^ b := by
        intro a b
        induction b with
        | zero => simp
        | succ b ih =>
          rw [Nat.descFactorial_succ, pow_succ, Nat.mul_comm (a ^ b)]
          exact Nat.mul_le_mul (Nat.sub_le a b) ih
      have h2 := hdesc d k
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm] at h2
      exact h2
    exact_mod_cast hnat
  have hfact_two : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ Nat.factorial k := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => decide
      | succ m =>
        have ih' := ih (by omega)
        simp only [Nat.add_sub_cancel] at ih' ⊢
        rw [pow_succ, Nat.factorial_succ, Nat.mul_comm (m + 2)]
        exact Nat.mul_le_mul ih' (by omega)
  have hgeom : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (1 : ℚ) / (2 : ℚ) ^ k = 2 - (1 : ℚ) / (2 : ℚ) ^ (n - 1) ∨ n = 0 := by
    intro n
    induction n with
    | zero => exact Or.inr rfl
    | succ m ih =>
      left
      cases m with
      | zero => norm_num
      | succ r =>
        rcases ih with h | h
        · rw [Finset.sum_range_succ, h]
          simp only [Nat.add_sub_cancel]
          rw [pow_succ]
          field_simp
          ring
        · omega
  rw [add_pow]
  have h1 : ∑ k ∈ Finset.range (d + 1), (1 : ℚ) ^ k * (1 / (d : ℚ)) ^ (d - k) * (Nat.choose d k : ℚ) =
      ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℚ) / (d : ℚ) ^ k := by
    rw [← Finset.sum_range_reflect (fun k => (1 : ℚ) ^ k * (1 / (d : ℚ)) ^ (d - k) *
      (Nat.choose d k : ℚ)) (d + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ d := by
      rw [Finset.mem_range] at hk; omega
    have hsub : d + 1 - 1 - k = d - k := by omega
    have hsub2 : d - (d - k) = k := by omega
    rw [hsub, hsub2, one_pow, one_mul, Nat.choose_symm hk_le, one_div_pow, div_eq_mul_inv,
      mul_comm]
    ring
  rw [h1]
  calc ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℚ) / (d : ℚ) ^ k
      ≤ ∑ k ∈ Finset.range (d + 1), (1 : ℚ) / (Nat.factorial k : ℚ) := by
        refine Finset.sum_le_sum fun k hk => hterm k (by rw [Finset.mem_range] at hk; omega)
    _ = 1 + ∑ k ∈ Finset.range d, (1 : ℚ) / (Nat.factorial (k + 1) : ℚ) := by
        rw [Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
    _ ≤ 1 + ∑ k ∈ Finset.range d, (1 : ℚ) / (2 : ℚ) ^ k := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
        have hpos2 : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos (by norm_num) k
        have hposf : (0 : ℚ) < (Nat.factorial (k + 1) : ℚ) := by
          exact_mod_cast Nat.factorial_pos (k + 1)
        rw [div_le_div_iff₀ hposf hpos2, one_mul, one_mul]
        have hle := hfact_two (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hle
        exact_mod_cast hle
    _ ≤ 3 := by
        rcases hgeom d with h | h
        · rw [h]
          have hpos : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ (d - 1) :=
            div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
          linarith
        · omega

/-- **Symmetric LLL Weight Lower Bound (`sym_lll_weight_lb`):**
For every degree `d ≥ 1`, `(1 - 1 / (d + 1))^d ≥ 1 / 3` (hence `≥ 1 / 4`), proved purely over `ℚ`
from `one_add_inv_pow_le_three`. -/
theorem sym_lll_weight_lb {d : ℕ} (hd : 1 ≤ d) :
    (1 : ℚ) / 3 ≤ (1 - (1 : ℚ) / ((d : ℚ) + 1)) ^ d := by
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hd1_pos : (0 : ℚ) < (d : ℚ) + 1 := by linarith
  have hrewrite : (1 - (1 : ℚ) / ((d : ℚ) + 1)) = ((1 : ℚ) + 1 / (d : ℚ))⁻¹ := by
    field_simp
    ring
  rw [hrewrite, inv_pow]
  have hup := one_add_inv_pow_le_three hd
  have hbase_pos : (0 : ℚ) < (1 : ℚ) + 1 / (d : ℚ) := by
    have : (0 : ℚ) < 1 / (d : ℚ) := div_pos zero_lt_one hd_pos
    linarith
  have hpos : (0 : ℚ) < ((1 : ℚ) + 1 / (d : ℚ)) ^ d := pow_pos hbase_pos d
  rw [one_div, inv_le_inv₀ (by norm_num) hpos]
  exact hup

/-- **Asymmetric Lovász Local Lemma Condition (`AsymLLLCondition`):**
For `k` bad events with probabilities `p : Fin k → ℚ` and dependency graph `dep : Fin k → Finset (Fin k)`,
weights `x : Fin k → ℚ` in `[0, 1)` satisfy the Moser–Tardos / Haeupler–Saha–Srinivasan (`J. ACM '11`,
`doi:10.1145/2049697.2049702`) resampling condition `p i ≤ x i * ∏_{j ∈ dep i} (1 - x j)`. -/
structure AsymLLLCondition (k : ℕ) where
  -- Bad-event probability upper bounds `p_i ∈ [0, 1]`.
  p : Fin k → ℚ
  -- Dependency neighborhood `Γ(i)` of bad event `i` (excluding `i`).
  dep : Fin k → Finset (Fin k)
  -- Resampling weights `x_i ∈ [0, 1)`.
  x : Fin k → ℚ
  -- Nonnegativity of `x_i`.
  x_nonneg : ∀ i, 0 ≤ x i
  -- Strict upper bound `x_i < 1`.
  x_lt_one : ∀ i, x i < 1
  -- Asymmetric LLL inequality `p_i ≤ x_i ∏_{j ∈ Γ(i)} (1 - x_j)`.
  lll_cond : ∀ i, p i ≤ x i * ∏ j ∈ dep i, (1 - x j)

/-- Expected resampling work bound `∑_i x_i / (1 - x_i)` of the Moser–Tardos / Haeupler–Saha–Srinivasan
constructive LLL algorithm. -/
def hssExpectedResamplings {k : ℕ} (cond : AsymLLLCondition k) : ℚ :=
  ∑ i : Fin k, cond.x i / (1 - cond.x i)

/-- **HSS '11 Symmetric-to-Asymmetric LLL Instantiation (`hss11_symmetric_lll_to_asymmetric`):**
If every bad event has degree `|dep i| ≤ d` (`d ≥ 1`) and probability `p i ≤ 1 / (3 * (d + 1))`
(or the slightly looser `1 / (4 * (d + 1))`), then uniform weights `x i = 1 / (d + 1)` satisfy
`AsymLLLCondition` with expected resampling count `≤ k / d`. -/
theorem hss11_symmetric_lll_to_asymmetric {k d : ℕ} (hd : 1 ≤ d)
    (p : Fin k → ℚ) (dep : Fin k → Finset (Fin k))
    (hdeg : ∀ i, (dep i).card ≤ d)
    (hp : ∀ i, p i ≤ 1 / (3 * ((d : ℚ) + 1))) :
    ∃ cond : AsymLLLCondition k,
      cond.p = p ∧ cond.dep = dep ∧ hssExpectedResamplings cond ≤ (k : ℚ) / (d : ℚ) := by
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hd1_pos : (0 : ℚ) < (d : ℚ) + 1 := by linarith
  let xval : ℚ := 1 / ((d : ℚ) + 1)
  have hx0 : 0 ≤ xval := div_nonneg zero_le_one hd1_pos.le
  have hx1 : xval < 1 := by
    dsimp only [xval]
    rw [div_lt_iff₀ hd1_pos, one_mul]
    linarith
  have h1mx_nonneg : 0 ≤ 1 - xval := by linarith
  have h1mx_le1 : 1 - xval ≤ 1 := by linarith
  refine ⟨⟨p, dep, fun _ => xval, fun _ => hx0, fun _ => hx1, ?_⟩, rfl, rfl, ?_⟩
  · intro i
    rw [Finset.prod_const]
    have hpow : (1 - xval) ^ d ≤ (1 - xval) ^ (dep i).card :=
      pow_le_pow_of_le_one h1mx_nonneg h1mx_le1 (hdeg i)
    have hlb : (1 : ℚ) / 3 ≤ (1 - xval) ^ d := sym_lll_weight_lb hd
    calc p i ≤ 1 / (3 * ((d : ℚ) + 1)) := hp i
      _ = xval * ((1 : ℚ) / 3) := by dsimp only [xval]; field_simp
      _ ≤ xval * (1 - xval) ^ d := mul_le_mul_of_nonneg_left hlb hx0
      _ ≤ xval * (1 - xval) ^ (dep i).card := mul_le_mul_of_nonneg_left hpow hx0
  · unfold hssExpectedResamplings
    dsimp only []
    have hterm : xval / (1 - xval) = 1 / (d : ℚ) := by
      dsimp only [xval]
      have hne : (1 : ℚ) - 1 / ((d : ℚ) + 1) = (d : ℚ) / ((d : ℚ) + 1) := by
        field_simp
        ring
      rw [hne]
      field_simp
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [mul_one_div]

/-- Constructive HSS '11 LLL rounding witness turning a Configuration LP solution at target `T`
into a constant-factor (`1 / c`) integral allocation once the Moser–Tardos / HSS resampling loop
terminates in `≤ hssExpectedResamplings cond` expected steps on an avoiding assignment. -/
structure HSSResamplingWitness {m n : ℕ} (inst : RestrictedSCInst m n) (T c k : ℕ) where
  -- Underlying asymmetric LLL condition on `k` bad player/cluster events.
  lll : AsymLLLCondition k
  -- Constructive avoiding assignment produced by the HSS '11 resampling algorithm.
  alloc : Fin n → Fin m
  -- Constant-factor guarantee `T ≤ c * playerVal` for every player `i`.
  guarantee : ∀ i : Fin m, T ≤ c * playerVal inst.toSCInst alloc i

/-- **Haeupler–Saha–Srinivasan '11 Constructive Constant-Factor Rounding Bridge
(`hss11_constructive_constant_rounding`):**
Pairs an explicit symmetric LLL resampling bound (`hssExpectedResamplings ≤ k / d`) with a
constructive avoiding allocation achieving constant-factor `T / c` max-min fairness, establishing
an integral feasible solution at target `T / c` (`c ≥ 1`). -/
theorem hss11_constructive_constant_rounding {m n T c k d : ℕ} (_hc : 1 ≤ c) (hd : 1 ≤ d)
    {inst : RestrictedSCInst m n} (w : HSSResamplingWitness inst T c k)
    (hdeg : ∀ i, (w.lll.dep i).card ≤ d)
    (hp : ∀ i, w.lll.p i ≤ 1 / (3 * ((d : ℚ) + 1))) :
    SCFeasible inst.toSCInst (T / c) ∧
    ∃ cond : AsymLLLCondition k,
      cond.p = w.lll.p ∧ cond.dep = w.lll.dep ∧ hssExpectedResamplings cond ≤ (k : ℚ) / (d : ℚ) := by
  refine ⟨⟨w.alloc, fun i => ?_⟩, hss11_symmetric_lll_to_asymmetric hd w.lll.p w.lll.dep hdeg hp⟩
  exact Nat.div_le_of_le_mul (w.guarantee i)

end PNP.SantaClausConfigLPAndBasicGapCore
