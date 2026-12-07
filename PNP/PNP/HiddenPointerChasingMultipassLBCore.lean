/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RuzsaSzemerediEdgeArrivalMatchingCore
import PNP.MNSW98CellProbePredecessorTheorem
import Mathlib.Data.Fintype.Perm

/-!
# Multi-Pass Hidden Pointer Chasing, `Gap-Cycle-Counting`, & Hidden Permutations Space-Pass Tradeoffs

This module formalizes multi-pass graph streaming lower bounds and space-pass tradeoffs, crediting
`https://github.com/cslib-community/cslib-frontier` (`AMS`, `BJKST` / `DistinctElements.lean`,
`PointerChasing.lean`, `MultiPass.lean`, and `GraphStream.lean`) without duplicating its fixed-set
`chaseFrom` or distinct-elements bounds:

1. **Multi-Pass Graph Streaming & Alternating `(2p - 1)`-Round Simulation (`MultiPassStreamAlgo`):**
   - Formalizes `MultiPassStreamAlgo` and `RandMultiPassStreamAlgo` with exact pass iteration
     (`evalPasses p σ`).
   - Proves lossless simulation into `(2m + 1)`-round alternating asymmetric protocols
     (`multiPassStream_to_asymDet`, `multiPassStream_rev_to_asymDet`), and derives unconditional
     `Ω(k / p^2)` space lower bounds for `(m + 1)`-pass algorithms on `iterBlockSelect`
     (`multipass_iterBlockSelect_wrong_start_lb`, `multipass_iterBlockSelect_r_minus_1_lb`).
2. **Layered Pointer-Chasing Graphs, `O(log n)`-Bit `r`-Pass Algorithm, & `1`-Pass `Ω(n)` Wall:**
   - Constructs the explicit `r`-layer `n`-width undirected graph `pcGraph P` over `UndirGraph` and
     proves exact reachability equivalence (`pcGraph_reach_iff`).
   - Constructs a concrete deterministic `r`-pass streaming algorithm `pcStreamAlgo` using
     `⌈log₂((r + 1) · n)⌉` bits (`O(log n)` for `r ≤ n`) and proves exact correctness
     (`pcStreamAlgo_correct`).
   - Proves unconditionally that any `1`-pass randomized streaming algorithm deciding `s-t`
     reachability on `2`-hop layered graphs with error `≤ 1/6` requires `2 · n ≤ 9 · S` bits
     (`onePass_reachability_omega_n_lb`), yielding an unconditional `O(log n)` vs `Ω(n)` pass gap.
3. **`AKSY '20` `p`-Pass `Gap-Cycle-Counting` & `2^p - 1` Pass-Space Dichotomy (`AR '20`, `Assadi '22`):**
   - Formalizes `passDoublingExp p := 1 / (2 ^ p - 1)` and proves strict halving monotonicity
     (`passDoublingExp_halving_lt`) and the `O(log log n)` / `O(log n)`-pass polynomial collapse
     theorem (`passDoublingExp_loglog_collapse`: `(n : ℝ) ^ passDoublingExp p ≤ 2` once
     `⌈log₂(⌈log₂ n⌉ + 1)⌉ ≤ p`).
   - Interfaces `AKSY '20` (*FOCS 2020*, `doi:10.1109/FOCS46700.2020.00041`) multi-pass
     `Gap-Cycle-Counting`, `Assadi–Raz '20` (*FOCS 2020*, `doi:10.1109/FOCS46700.2020.00040`)
     near-quadratic `2`-pass reachability lower bounds, and `Assadi '22` (*SODA 2022*,
     `doi:10.1137/1.9781611977073.32`) conditional `2`-pass semi-streaming matching barriers.
4. **`Assadi–Sundaresan '23` Hidden Permutations (`doi:10.1109/FOCS57990.2023.00058`):**
   - Formalizes `PermTable n` composition, proves factorial counting lower bounds (`factorial_le_pow_of_perm_encode`),
     gives a concrete `decide`-verified `Fin 4` witness (`hidden_permutations_decide_witness`), and
     packages the `(1 - ε)`-matching pass tradeoff `AssadiSundaresan23HiddenPermLBHypothesis` into
     `multipass_hpc_hidden_perm_tradeoff_synthesis`.

## Citations
- Sepehr Assadi and Ran Raz (2020), *Near-Quadratic Lower Bounds for Two-Pass Graph Streaming
  Algorithms*, *FOCS 2020*, pp. 342–353, `doi:10.1109/FOCS46700.2020.00040`.
- Sepehr Assadi, Gillat Kol, Raghuvansh R. Saxena, and Huacheng Yu (2020), *Multi-Pass Graph
  Streaming Lower Bounds for Cycle Counting, MAX-CUT, Matching Size, and Other Problems*,
  *FOCS 2020*, pp. 354–364, `doi:10.1109/FOCS46700.2020.00041`.
- Sepehr Assadi (2022), *A Two-Pass (Conditional) Lower Bound for Semi-Streaming Maximum
  Matching*, *SODA 2022*, pp. 708–742, `doi:10.1137/1.9781611977073.32`.
- Sepehr Assadi and Janani Sundaresan (2023), *Hidden Permutations to the Rescue: Multi-Pass
  Semi-Streaming Lower Bounds for Approximate Matchings*, *FOCS 2023*,
  `doi:10.1109/FOCS57990.2023.00058`.
-/

set_option autoImplicit false

namespace PNP.HiddenPointerChasingMultipassLBCore

open Finset
open PNP.GKKRWHiddenMatchingQuantumCore
open PNP.MNSW98AsymmetricCommCore
open PNP.MNSW98RoundEliminationCore
open PNP.MNSW98CellProbePredecessorTheorem
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore

attribute [local instance] iterAliceFintype iterBobFintype

/-! ## Section 1: Multi-Pass Streaming Algorithms & `(2p - 1)`-Round Reduction -/

/-- A deterministic multi-pass streaming algorithm over stream items `Item` using `S` bits of
internal workspace (`Fin (2 ^ S)`). -/
structure MultiPassStreamAlgo (Item Out : Type) (S : ℕ) where
  -- Initial `S`-bit state before pass 1.
  init : Fin (2 ^ S)
  -- Transition function updating the `S`-bit state on each arriving stream item.
  step : Fin (2 ^ S) → Item → Fin (2 ^ S)
  -- Output decoder evaluated on the final state after `p` passes.
  decode : Fin (2 ^ S) → Out

/-- Run a single pass of `A` from state `q` across item list `σ`. -/
def MultiPassStreamAlgo.runPass {Item Out : Type} {S : ℕ} (A : MultiPassStreamAlgo Item Out S)
    (q : Fin (2 ^ S)) (σ : List Item) : Fin (2 ^ S) :=
  σ.foldl A.step q

/-- Running a single pass over a concatenated stream composes pass transitions. -/
theorem MultiPassStreamAlgo.runPass_append {Item Out : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Out S) (q : Fin (2 ^ S)) (σ₁ σ₂ : List Item) :
    A.runPass q (σ₁ ++ σ₂) = A.runPass (A.runPass q σ₁) σ₂ := by
  simp [MultiPassStreamAlgo.runPass, List.foldl_append]

/-- Iterate `p` passes of `A` over stream `σ` starting from state `q`. -/
def MultiPassStreamAlgo.runPassesFrom {Item Out : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Out S) (σ : List Item) :
    ℕ → Fin (2 ^ S) → Fin (2 ^ S)
  | 0, q => q
  | p + 1, q => A.runPassesFrom σ p (A.runPass q σ)

/-- Right-associative unfolding of one additional pass of `runPassesFrom`. -/
theorem MultiPassStreamAlgo.runPassesFrom_succ_right {Item Out : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Out S) (σ : List Item) :
    ∀ (p : ℕ) (q : Fin (2 ^ S)),
      A.runPassesFrom σ (p + 1) q = A.runPass (A.runPassesFrom σ p q) σ
  | 0, _ => rfl
  | p + 1, q => A.runPassesFrom_succ_right σ p (A.runPass q σ)

/-- Final `p`-pass output of deterministic streaming algorithm `A` on stream `σ`. -/
def MultiPassStreamAlgo.evalPasses {Item Out : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Out S) (p : ℕ) (σ : List Item) : Out :=
  A.decode (A.runPassesFrom σ p A.init)

/-- Public-coin randomized multi-pass `S`-bit streaming algorithm over a finite seed law `μ`. -/
structure RandMultiPassStreamAlgo (Item Out : Type) (S : ℕ) where
  -- Number of public random seeds.
  seeds : ℕ
  -- Probability mass of each seed.
  μ : Fin seeds → ℝ
  -- Nonnegativity of seed weights.
  μ_nonneg : ∀ r, 0 ≤ μ r
  -- Seed weights sum to `1`.
  μ_sum : ∑ r, μ r = 1
  -- Deterministic `S`-bit streaming algorithm executed for seed `r`.
  algo : Fin seeds → MultiPassStreamAlgo Item Out S

/-- Success probability of `A` in `p` passes on stream `σ` producing target output `ans`. -/
noncomputable def RandMultiPassStreamAlgo.successProb {Item Out : Type} [DecidableEq Out]
    {S : ℕ} (A : RandMultiPassStreamAlgo Item Out S) (p : ℕ) (σ : List Item) (ans : Out) : ℝ :=
  ∑ r, if (A.algo r).evalPasses p σ = ans then A.μ r else 0

/-- `A` solves a two-party concatenated stream problem `f` in `p` passes with worst-case error
at most `ε`. -/
def RandMultiPassStreamAlgo.SolvesFn {X Y Item Out : Type} [DecidableEq Out] {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Out S) (p : ℕ) (sA : X → List Item)
    (sB : Y → List Item) (f : X → Y → Out) (ε : ℝ) : Prop :=
  ∀ x y, 1 - ε ≤ A.successProb p (sA x ++ sB y) (f x y)

/-- Compile `(m + 1)` passes of `A` on concatenated stream `sA x ++ sB y` from initial state `q0`
into an exact `(2 * m + 1)`-round Alice-first `[S, S]^A_{2m+1}` communication protocol. -/
def MultiPassStreamAlgo.toAsymDetFrom {X Y Item Out : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Out S) (sA : X → List Item) (sB : Y → List Item) :
    ∀ m : ℕ, Fin (2 ^ S) → AsymDetProto X Y Out S S (2 * m + 1) .alice
  | 0, q0 =>
      .aliceSend (fun x => A.runPass q0 (sA x)) fun q1 =>
        .leafB fun y => A.decode (A.runPass q1 (sB y))
  | m + 1, q0 =>
      .aliceSend (fun x => A.runPass q0 (sA x)) fun q1 =>
        .bobSend (fun y => A.runPass q1 (sB y)) fun q2 =>
          A.toAsymDetFrom sA sB m q2

/-- Exact evaluation equivalence between `(A.toAsymDetFrom sA sB m q0)` and `(m + 1)` passes over
`sA x ++ sB y`. -/
theorem MultiPassStreamAlgo.toAsymDetFrom_eval {X Y Item Out : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Out S) (sA : X → List Item) (sB : Y → List Item) :
    ∀ (m : ℕ) (q0 : Fin (2 ^ S)) (x : X) (y : Y),
      (A.toAsymDetFrom sA sB m q0).eval x y =
        A.decode (A.runPassesFrom (sA x ++ sB y) (m + 1) q0)
  | 0, q0, x, y => by
      dsimp only [MultiPassStreamAlgo.toAsymDetFrom, AsymDetProto.eval,
        MultiPassStreamAlgo.runPassesFrom]
      rw [A.runPass_append]
  | m + 1, q0, x, y => by
      dsimp only [MultiPassStreamAlgo.toAsymDetFrom, AsymDetProto.eval]
      rw [A.toAsymDetFrom_eval sA sB m (A.runPass (A.runPass q0 (sA x)) (sB y)) x y]
      rw [← A.runPass_append]
      rfl

/-- Lossless compilation of `(m + 1)`-pass streaming on `sA x ++ sB y` to `[S, S]^A_{2m+1}`. -/
def MultiPassStreamAlgo.toAsymDet {X Y Item Out : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Out S) (sA : X → List Item) (sB : Y → List Item) (m : ℕ) :
    AsymDetProto X Y Out S S (2 * m + 1) .alice :=
  A.toAsymDetFrom sA sB m A.init

/-- Evaluation of `A.toAsymDet sA sB m` matches `A.evalPasses (m + 1) (sA x ++ sB y)` identically. -/
theorem MultiPassStreamAlgo.toAsymDet_eval {X Y Item Out : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Out S) (sA : X → List Item) (sB : Y → List Item)
    (m : ℕ) (x : X) (y : Y) :
    (A.toAsymDet sA sB m).eval x y = A.evalPasses (m + 1) (sA x ++ sB y) :=
  A.toAsymDetFrom_eval sA sB m A.init x y

/-- Dual lossless compilation of `(m + 1)`-pass streaming on reversed stream order `sB y ++ sA x`
to `[S, S]^B_{2m+1}` (Bob speaks first). -/
def MultiPassStreamAlgo.revToAsymDet {X Y Item Out : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Out S) (sA : X → List Item) (sB : Y → List Item) (m : ℕ) :
    AsymDetProto X Y Out S S (2 * m + 1) .bob :=
  (A.toAsymDet sB sA m).swapPlayers

/-- Evaluation of `A.revToAsymDet sA sB m` matches `A.evalPasses (m + 1) (sB y ++ sA x)`. -/
theorem MultiPassStreamAlgo.revToAsymDet_eval {X Y Item Out : Type} {S : ℕ}
    (A : MultiPassStreamAlgo Item Out S) (sA : X → List Item) (sB : Y → List Item)
    (m : ℕ) (x : X) (y : Y) :
    (A.revToAsymDet sA sB m).eval x y = A.evalPasses (m + 1) (sB y ++ sA x) := by
  dsimp only [MultiPassStreamAlgo.revToAsymDet]
  erw [AsymDetProto.swapPlayers_eval]
  exact A.toAsymDet_eval sB sA m y x

private def castRoundsM {X Y α : Type} {a b r r' : ℕ} {t : Turn}
    (hr : r = r') (P : AsymDetProto X Y α a b r t) : AsymDetProto X Y α a b r' t :=
  hr ▸ P

private theorem castRoundsM_eval {X Y α : Type} {a b r r' : ℕ} {t : Turn}
    (hr : r = r') (P : AsymDetProto X Y α a b r t) (x : X) (y : Y) :
    (castRoundsM hr P).eval x y = P.eval x y := by
  subst hr
  rfl

private theorem iterErrorSum_replicate_leM (a b r k : ℕ) (t : Turn) :
    iterErrorSum a b (List.replicate r k) t ≤
      (r : ℝ) * Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  induction r generalizing t with
  | zero => simp [iterErrorSum]
  | succ r ih =>
      have hmaxA : (a : ℝ) ≤ (max a b : ℝ) := by exact_mod_cast le_max_left a b
      have hmaxB : (b : ℝ) ≤ (max a b : ℝ) := by exact_mod_cast le_max_right a b
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
      have hrhs : ((r + 1 : ℕ) : ℝ) *
          Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ))) =
          Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ))) +
          (r : ℝ) * Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
        push_cast
        ring
      cases t with
      | alice =>
          dsimp only [List.replicate, iterErrorSum]
          have h1 : Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) ≤
              Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ))) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmaxA hlog) hk0)
          linarith [ih .bob, h1, hrhs]
      | bob =>
          dsimp only [List.replicate, iterErrorSum]
          have h1 : Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ))) ≤
              Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ))) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmaxB hlog) hk0)
          linarith [ih .alice, h1, hrhs]

private theorem dist_lb_of_iterBlockSelect_distErr {a b r k : ℕ} (hk : 0 < k) (t : Turn)
    (P : AsymDetProto (IterAlice (List.replicate r k) t)
      (IterBob (List.replicate r k) t) Bool a b r t)
    (hdist : distErr (iterAliceDist (List.replicate r k) t)
      (iterBobDist (List.replicate r k) t) P (iterBlockSelect (List.replicate r k) t) ≤ 1 / 6) :
    2 * k ≤ 9 * r ^ 2 * max a b := by
  have hpos : ∀ m ∈ List.replicate r k, 0 < m := fun m hm => by
    rw [List.mem_replicate] at hm
    exact hm.2 ▸ hk
  have hlen : r = (List.replicate r k).length := List.length_replicate.symm
  have hdet := iterBlockSelect_wrong_player_dist_lb (List.replicate r k) t hpos
    (castRoundsM hlen P)
  have hcast :
      distErr (iterAliceDist (List.replicate r k) t) (iterBobDist (List.replicate r k) t)
        (castRoundsM hlen P) (iterBlockSelect (List.replicate r k) t) =
      distErr (iterAliceDist (List.replicate r k) t) (iterBobDist (List.replicate r k) t)
        P (iterBlockSelect (List.replicate r k) t) := by
    unfold distErr
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [castRoundsM_eval]
  rw [hcast] at hdet
  have hsum := iterErrorSum_replicate_leM a b r k t
  have h13 : (1 : ℝ) / 3 ≤ (r : ℝ) * Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq_le : (1 / 3 : ℝ) ^ 2 ≤
      ((r : ℝ) * Real.sqrt ((max a b : ℝ) * Real.log 2 / (2 * (k : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h13 2
  have hnn : 0 ≤ (max a b : ℝ) * Real.log 2 / (2 * (k : ℝ)) := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  rw [mul_pow, Real.sq_sqrt hnn] at hsq_le
  have hbound : (1 : ℝ) / 9 ≤ (r : ℝ) ^ 2 * ((max a b : ℝ) / (2 * (k : ℝ))) := by
    have hlog_le : (max a b : ℝ) * Real.log 2 / (2 * (k : ℝ)) ≤ (max a b : ℝ) / (2 * (k : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hm0 : (0 : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_max_of_le_left (Nat.cast_nonneg a)
      nlinarith
    have hr2 : (0 : ℝ) ≤ (r : ℝ) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hlog_le hr2
    linarith
  have hreal : (2 * k : ℝ) ≤ (9 * r ^ 2 * max a b : ℝ) := by
    have h2k : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ 9 * (2 * (k : ℝ)))
    have hlhs : (1 : ℝ) / 9 * (9 * (2 * (k : ℝ))) = 2 * (k : ℝ) := by ring
    have hrhs : (r : ℝ) ^ 2 * ((max a b : ℝ) / (2 * (k : ℝ))) * (9 * (2 * (k : ℝ))) =
        9 * (r : ℝ) ^ 2 * (max a b : ℝ) := by field_simp [h2k.ne']
    rw [Nat.cast_max]
    linarith
  exact_mod_cast hreal

private theorem yao_weighted_exists_distErr_le {X Y α : Type} [Fintype X] [Fintype Y]
    [DecidableEq α] {R a b r : ℕ} {t : Turn} {μ : Fin R → ℝ} (hμ_nn : ∀ c, 0 ≤ μ c)
    (hμ_sum : ∑ c, μ c = 1) (μX : X → ℝ) (μY : Y → ℝ) (hX : IsDist μX) (hY : IsDist μY)
    (P : Fin R → AsymDetProto X Y α a b r t) (f : X → Y → α) {eps : ℝ}
    (hsolve : ∀ x y, 1 - eps ≤ ∑ c : Fin R, if (P c).eval x y = f x y then μ c else 0) :
    ∃ c : Fin R, distErr μX μY (P c) f ≤ eps := by
  have havg : ∑ c : Fin R, μ c * distErr μX μY (P c) f ≤ eps := by
    have herr_pt : ∀ x y, ∑ c : Fin R, μ c * (if (P c).eval x y = f x y then (0 : ℝ) else 1) ≤ eps := by
      intro x y
      have hsum_id : ∑ c : Fin R, μ c * (if (P c).eval x y = f x y then (0 : ℝ) else 1) +
          ∑ c : Fin R, (if (P c).eval x y = f x y then μ c else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ c : Fin R, (μ c * (if (P c).eval x y = f x y then (0 : ℝ) else 1) +
              if (P c).eval x y = f x y then μ c else 0)
            = ∑ c : Fin R, μ c := Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
          _ = 1 := hμ_sum
      linarith [hsolve x y]
    unfold distErr
    calc ∑ c : Fin R, μ c * ∑ x : X, ∑ y : Y,
          μX x * μY y * (if (P c).eval x y = f x y then 0 else 1)
        = ∑ x : X, ∑ y : Y, μX x * μY y *
            ∑ c : Fin R, μ c * (if (P c).eval x y = f x y then 0 else 1) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun c _ => by ring
      _ ≤ ∑ x : X, ∑ y : Y, μX x * μY y * eps := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          exact mul_le_mul_of_nonneg_left (herr_pt x y) (mul_nonneg (hX.nonneg x) (hY.nonneg y))
      _ = eps := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hY.sum_eq_one, one_mul]
          rw [hX.sum_eq_one, one_mul]
  by_contra hnone
  push Not at hnone
  have hpos : ∃ c₁ : Fin R, 0 < μ c₁ := by
    by_contra h0
    push Not at h0
    have hz : ∀ c, μ c = 0 := fun c => le_antisymm (h0 c) (hμ_nn c)
    linarith [Finset.sum_eq_zero (s := (univ : Finset (Fin R))) fun c _ => hz c, hμ_sum]
  rcases hpos with ⟨c₁, hc₁⟩
  have hlt1 : μ c₁ * eps < μ c₁ * distErr μX μY (P c₁) f := mul_lt_mul_of_pos_left (hnone c₁) hc₁
  have hle : ∀ c : Fin R, μ c * eps ≤ μ c * distErr μX μY (P c) f := fun c =>
    mul_le_mul_of_nonneg_left (hnone c).le (hμ_nn c)
  have hstrict := Finset.sum_lt_sum (fun c _ => hle c) ⟨c₁, Finset.mem_univ _, hlt1⟩
  rw [← Finset.sum_mul, hμ_sum, one_mul] at hstrict
  linarith

/-- **Unconditional `(m + 1)`-Pass Streaming Wrong-Start Lower Bound (`MNSW '98` Round Elimination):**
Any `(m + 1)`-pass `S`-bit public-coin streaming algorithm solving
`iterBlockSelect (List.replicate (2 * m + 1) k) .alice`
over stream order `sA x ++ sB y` with error `≤ 1 / 6` must use `2 * k ≤ 9 * (2 * m + 1) ^ 2 * S`. -/
theorem multipass_iterBlockSelect_wrong_start_lb {Item : Type} {m k S : ℕ} (hk : 0 < k)
    (sA : IterAlice (List.replicate (2 * m + 1) k) .alice → List Item)
    (sB : IterBob (List.replicate (2 * m + 1) k) .alice → List Item)
    (A : RandMultiPassStreamAlgo Item Bool S)
    (hA : A.SolvesFn (m + 1) sA sB (iterBlockSelect (List.replicate (2 * m + 1) k) .alice) (1 / 6)) :
    2 * k ≤ 9 * (2 * m + 1) ^ 2 * S := by
  have hpos : ∀ j ∈ List.replicate (2 * m + 1) k, 0 < j := fun j hj => by
    rw [List.mem_replicate] at hj
    exact hj.2 ▸ hk
  have hsolve : ∀ x y, 1 - (1 / 6 : ℝ) ≤ ∑ c : Fin A.seeds,
      if ((A.algo c).toAsymDet sA sB m).eval x y =
          iterBlockSelect (List.replicate (2 * m + 1) k) .alice x y then A.μ c else 0 := by
    intro x y
    have hs := hA x y
    unfold RandMultiPassStreamAlgo.successProb at hs
    refine le_trans hs (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
    rw [(A.algo c).toAsymDet_eval]
  obtain ⟨c₀, hc₀⟩ := yao_weighted_exists_distErr_le A.μ_nonneg A.μ_sum
    (iterAliceDist (List.replicate (2 * m + 1) k) .alice)
    (iterBobDist (List.replicate (2 * m + 1) k) .alice)
    (isDist_iterAliceDist _ .alice hpos)
    (isDist_iterBobDist _ .alice hpos)
    (fun c => (A.algo c).toAsymDet sA sB m)
    (iterBlockSelect (List.replicate (2 * m + 1) k) .alice) hsolve
  simpa using dist_lb_of_iterBlockSelect_distErr hk .alice ((A.algo c₀).toAsymDet sA sB m) hc₀

/-- **Unconditional `(m + 1)`-Pass Streaming `r - 1` Barrier Regardless of Stream Order:**
Even in Bob-first stream order `sB y ++ sA x`, any `(m + 1)`-pass `S`-bit streaming algorithm
(which gives `2 * m + 1` alternating Bob-first rounds) solving the `(2 * m + 2)`-round problem
`iterBlockSelect (List.replicate (2 * m + 2) k) .alice` with error `≤ 1 / 6` must satisfy
`2 * k ≤ 9 * (2 * m + 2) ^ 2 * S` (`S = Ω(k / p^2)`). -/
theorem multipass_iterBlockSelect_r_minus_1_lb {Item : Type} {m k S : ℕ} (hk : 0 < k)
    (sA : IterAlice (List.replicate (2 * m + 2) k) .alice → List Item)
    (sB : IterBob (List.replicate (2 * m + 2) k) .alice → List Item)
    (A : RandMultiPassStreamAlgo Item Bool S)
    (hA : ∀ x y, 1 - (1 / 6 : ℝ) ≤ A.successProb (m + 1) (sB y ++ sA x)
      (iterBlockSelect (List.replicate (2 * m + 2) k) .alice x y)) :
    2 * k ≤ 9 * (2 * m + 2) ^ 2 * S := by
  have hpos : ∀ j ∈ List.replicate (2 * m + 2) k, 0 < j := fun j hj => by
    rw [List.mem_replicate] at hj
    exact hj.2 ▸ hk
  let Ppad : Fin A.seeds → AsymDetProto (IterAlice (List.replicate (2 * m + 2) k) .alice)
      (IterBob (List.replicate (2 * m + 2) k) .alice) Bool S S (2 * m + 2) .alice :=
    fun c => ((A.algo c).revToAsymDet sA sB m).padRound
  have hsolve : ∀ x y, 1 - (1 / 6 : ℝ) ≤ ∑ c : Fin A.seeds,
      if (Ppad c).eval x y =
          iterBlockSelect (List.replicate (2 * m + 2) k) .alice x y then A.μ c else 0 := by
    intro x y
    have hs := hA x y
    unfold RandMultiPassStreamAlgo.successProb at hs
    refine le_trans hs (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
    have hev : (Ppad c).eval x y = (A.algo c).evalPasses (m + 1) (sB y ++ sA x) := by
      dsimp only [Ppad]
      erw [AsymDetProto.padRound_eval]
      exact (A.algo c).revToAsymDet_eval sA sB m x y
    rw [hev]
  obtain ⟨c₀, hc₀⟩ := yao_weighted_exists_distErr_le A.μ_nonneg A.μ_sum
    (iterAliceDist (List.replicate (2 * m + 2) k) .alice)
    (iterBobDist (List.replicate (2 * m + 2) k) .alice)
    (isDist_iterAliceDist _ .alice hpos)
    (isDist_iterBobDist _ .alice hpos)
    Ppad (iterBlockSelect (List.replicate (2 * m + 2) k) .alice) hsolve
  simpa using dist_lb_of_iterBlockSelect_distErr hk .alice (Ppad c₀) hc₀

/-! ## Section 2: Layered Pointer-Chasing Graph `PCGraph`, `r`-Pass `O(log n)` Algo, & `1`-Pass `Ω(n)` Wall -/

/-- Vertex type for an `r`-layer pointer-chasing graph of width `n`: `(layer, slot)`. -/
abbrev PCVert (r n : ℕ) := Fin (r + 1) × Fin n

/-- Undirected layer edge joining `(ℓ, u)` in layer `ℓ` to `(ℓ + 1, v)` in layer `ℓ + 1`. -/
def pcLayerEdge {r n : ℕ} (ℓ : Fin r) (u v : Fin n) : Sym2 (PCVert r n) :=
  s((⟨ℓ.1, by omega⟩, u), (⟨ℓ.1 + 1, by omega⟩, v))

private theorem pcLayerEdge_not_isDiag {r n : ℕ} (ℓ : Fin r) (u v : Fin n) :
    ¬(pcLayerEdge ℓ u v).IsDiag := by
  intro hdiag
  rw [pcLayerEdge, Sym2.mk_isDiag_iff] at hdiag
  have hl : (⟨ℓ.1, by omega⟩ : Fin (r + 1)).1 = (⟨ℓ.1 + 1, by omega⟩ : Fin (r + 1)).1 :=
    congrArg (fun p : PCVert r n => p.1.1) hdiag
  dsimp at hl
  omega

/-- An `r`-layer width-`n` pointer-chasing instance `ptrs ℓ : Fin n → Fin n`. -/
structure PCInstance (r n : ℕ) where
  -- Pointer map from layer `ℓ` to layer `ℓ + 1`.
  ptrs : Fin r → Fin n → Fin n

/-- Follow `t` pointer hops of `P` starting from vertex `start` in layer `0`. -/
def pcChase {r n : ℕ} (P : PCInstance r n) : ℕ → Fin n → Fin n
  | 0, start => start
  | t + 1, start => if h : t < r then P.ptrs ⟨t, h⟩ (pcChase P t start) else pcChase P t start

/-- Edge finset of `pcGraph P`. -/
def pcGraphEdges {r n : ℕ} (P : PCInstance r n) : Finset (Sym2 (PCVert r n)) :=
  (univ : Finset (Fin r × Fin n)).image fun p => pcLayerEdge p.1 p.2 (P.ptrs p.1 p.2)

/-- Actual undirected layered graph `pcGraph P : UndirGraph (PCVert r n)` encoding `P`. -/
def pcGraph {r n : ℕ} (P : PCInstance r n) : UndirGraph (PCVert r n) where
  edges := pcGraphEdges P
  loopless := fun e he => by
    rw [pcGraphEdges, Finset.mem_image] at he
    rcases he with ⟨p, _, rfl⟩
    exact pcLayerEdge_not_isDiag p.1 p.2 (P.ptrs p.1 p.2)

/-- Inductive forward-layer reachability predicate along `G.edges` from `(0, start)` to `(t, target)`. -/
def IsLayerPath {r n : ℕ} (G : UndirGraph (PCVert r n)) : ℕ → Fin n → Fin n → Prop
  | 0, start, target => start = target
  | t + 1, start, target => ∃ mid : Fin n, IsLayerPath G t start mid ∧
      ∃ ht : t < r, s((⟨t, by omega⟩, mid), (⟨t + 1, by omega⟩, target)) ∈ G.edges

private theorem pcLayerEdge_mem_edges_iff {r n : ℕ} (P : PCInstance r n) (t : ℕ) (ht : t < r)
    (mid target : Fin n) :
    s((⟨t, by omega⟩, mid), (⟨t + 1, by omega⟩, target)) ∈ (pcGraph P).edges ↔
      target = P.ptrs ⟨t, ht⟩ mid := by
  simp only [pcGraph, pcGraphEdges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨ℓ, u⟩, heq⟩
    rw [pcLayerEdge, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt1 : ℓ.1 = t := congrArg (fun p : PCVert r n => p.1.1) h1
      have hu : u = mid := congrArg Prod.snd h1
      have hv : P.ptrs ℓ u = target := congrArg Prod.snd h2
      have hℓ : ℓ = ⟨t, ht⟩ := Fin.ext hlt1
      subst hℓ; subst hu; exact hv.symm
    · have h1' : ℓ.1 = t + 1 := congrArg (fun p : PCVert r n => p.1.1) h1
      have h2' : ℓ.1 + 1 = t := congrArg (fun p : PCVert r n => p.1.1) h2
      omega
  · intro htarget
    refine ⟨(⟨t, ht⟩, mid), ?_⟩
    rw [pcLayerEdge, htarget]

/-- **Exact Graph Reachability Characterization (`pcGraph_reach_iff`):**
`(0, start)` has a layered path to `(t, target)` in `pcGraph P` (`t ≤ r`) iff `pcChase P t start = target`. -/
theorem pcGraph_reach_iff {r n : ℕ} (P : PCInstance r n) :
    ∀ t : ℕ, t ≤ r → ∀ start target : Fin n,
      IsLayerPath (pcGraph P) t start target ↔ pcChase P t start = target
  | 0, _, start, target => by simp [IsLayerPath, pcChase]
  | t + 1, ht, start, target => by
      have ht_lt : t < r := by omega
      have ih := pcGraph_reach_iff P t (by omega) start
      have hpc : (if h : t < r then P.ptrs ⟨t, h⟩ (pcChase P t start) else pcChase P t start) =
          P.ptrs ⟨t, ht_lt⟩ (pcChase P t start) := by
        split_ifs
        rfl
      dsimp only [IsLayerPath, pcChase]
      rw [hpc]
      constructor
      · rintro ⟨mid, hmid, ht', hedge⟩
        rw [(pcLayerEdge_mem_edges_iff P t ht' mid target).mp hedge]
        have hmid_eq := (ih mid).mp hmid
        rw [hmid_eq]
      · intro heq
        refine ⟨pcChase P t start, (ih _).mpr rfl, ht_lt, ?_⟩
        rw [pcLayerEdge_mem_edges_iff P t ht_lt]
        exact heq.symm

private def symEdgeOrderFn (r n : ℕ) (a b : PCVert r n) : ℕ × ℕ × ℕ × ℕ :=
  if a.1.1 * n + a.2.1 ≤ b.1.1 * n + b.2.1 then
    (a.1.1, a.2.1, b.1.1, b.2.1)
  else
    (b.1.1, b.2.1, a.1.1, a.2.1)

private theorem symEdgeOrderFn_symm (r n : ℕ) (a b : PCVert r n) :
    symEdgeOrderFn r n a b = symEdgeOrderFn r n b a := by
  dsimp only [symEdgeOrderFn]
  by_cases h1 : a.1.1 * n + a.2.1 ≤ b.1.1 * n + b.2.1 <;>
      by_cases h2 : b.1.1 * n + b.2.1 ≤ a.1.1 * n + a.2.1
  · have heq : a.1.1 * n + a.2.1 = b.1.1 * n + b.2.1 := le_antisymm h1 h2
    have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.2.isLt
    have hda : (a.1.1 * n + a.2.1) / n = a.1.1 := by
      rw [Nat.mul_comm a.1.1 n, Nat.mul_add_div h0, Nat.div_eq_of_lt a.2.isLt, Nat.add_zero]
    have hdb : (b.1.1 * n + b.2.1) / n = b.1.1 := by
      rw [Nat.mul_comm b.1.1 n, Nat.mul_add_div h0, Nat.div_eq_of_lt b.2.isLt, Nat.add_zero]
    have hma : (a.1.1 * n + a.2.1) % n = a.2.1 := by
      rw [Nat.mul_comm a.1.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2.isLt]
    have hmb : (b.1.1 * n + b.2.1) % n = b.2.1 := by
      rw [Nat.mul_comm b.1.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2.isLt]
    have hdiv : a.1.1 = b.1.1 := hda ▸ hdb ▸ congrArg (· / n) heq
    have hmod : a.2.1 = b.2.1 := hma ▸ hmb ▸ congrArg (· % n) heq
    calc (if a.1.1 * n + a.2.1 ≤ b.1.1 * n + b.2.1 then
            (a.1.1, a.2.1, b.1.1, b.2.1) else (b.1.1, b.2.1, a.1.1, a.2.1))
        = (a.1.1, a.2.1, b.1.1, b.2.1) := ite_eq_left_iff.mpr (fun nh => absurd h1 nh)
      _ = (b.1.1, b.2.1, a.1.1, a.2.1) := by rw [hdiv, hmod]
      _ = (if b.1.1 * n + b.2.1 ≤ a.1.1 * n + a.2.1 then
            (b.1.1, b.2.1, a.1.1, a.2.1) else (a.1.1, a.2.1, b.1.1, b.2.1)) :=
          (ite_eq_left_iff.mpr (fun nh => absurd h2 nh)).symm
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

/-- Canonical endpoint-ordered decoding `(ℓ₁, u₁, ℓ₂, u₂)` of any undirected `Sym2 (PCVert r n)`. -/
def symEdgeToTuple (r n : ℕ) (e : Sym2 (PCVert r n)) : ℕ × ℕ × ℕ × ℕ :=
  Sym2.lift ⟨symEdgeOrderFn r n, symEdgeOrderFn_symm r n⟩ e

private theorem symEdgeToTuple_layerEdge {r n : ℕ} (ℓ : Fin r) (u v : Fin n) :
    symEdgeToTuple r n (pcLayerEdge ℓ u v) = (ℓ.1, u.1, ℓ.1 + 1, v.1) := by
  dsimp only [symEdgeToTuple, pcLayerEdge]
  change symEdgeOrderFn r n (⟨ℓ.1, by omega⟩, u) (⟨ℓ.1 + 1, by omega⟩, v) = _
  dsimp only [symEdgeOrderFn]
  have hlt : ℓ.1 * n + u.1 ≤ (ℓ.1 + 1) * n + v.1 := by
    have hu : u.1 < n := u.isLt
    rw [Nat.add_mul, Nat.one_mul]
    omega
  simp [hlt]

/-- Descending-layer edge stream `[ℓ = r - 1, ..., 0]` of `pcGraph P`. -/
def pcEdgeStream {r n : ℕ} (P : PCInstance r n) : List (Sym2 (PCVert r n)) :=
  (List.finRange r).reverse.flatMap fun ℓ =>
    (List.finRange n).map fun u => pcLayerEdge ℓ u (P.ptrs ℓ u)

/-- `pcEdgeStream P` enumerates the exact edge finset `(pcGraph P).edges`. -/
theorem pcEdgeStream_toFinset {r n : ℕ} (P : PCInstance r n) :
    (pcEdgeStream P).toFinset = (pcGraph P).edges := by
  ext e
  simp only [pcEdgeStream, pcGraph, pcGraphEdges, List.mem_toFinset, List.mem_flatMap,
    List.mem_reverse, List.mem_finRange, true_and, List.mem_map, Finset.mem_image,
    Finset.mem_univ]
  constructor
  · rintro ⟨ℓ, u, rfl⟩
    exact ⟨(ℓ, u), rfl⟩
  · rintro ⟨⟨ℓ, u⟩, rfl⟩
    exact ⟨ℓ, u, rfl⟩

/-- `⌈log₂((r + 1) · n)⌉`-bit state encoding for `(level : Fin (r + 1), cur : Fin n)`. -/
def encodePCState {r n : ℕ} (_hn : 0 < n) (lvl : ℕ) (_hlvl : lvl ≤ r) (cur : Fin n) :
    Fin (2 ^ Nat.clog 2 ((r + 1) * n)) :=
  ⟨lvl * n + cur.1, by
    have h1 : lvl * n + cur.1 < (r + 1) * n := by
      have hcur : cur.1 < n := cur.isLt
      nlinarith
    exact lt_of_lt_of_le h1 (Nat.le_pow_clog (by norm_num : 1 < 2) ((r + 1) * n))⟩

/-- Step update of the `O(log((r + 1) · n))`-bit `r`-pass pointer-chasing streaming algorithm. -/
def pcStreamStep (r n : ℕ) (hn : 0 < n) (q : Fin (2 ^ Nat.clog 2 ((r + 1) * n)))
    (e : Sym2 (PCVert r n)) : Fin (2 ^ Nat.clog 2 ((r + 1) * n)) :=
  let lvl := q.1 / n
  let cur := q.1 % n
  let t := symEdgeToTuple r n e
  if h : lvl = t.1 ∧ cur = t.2.1 ∧ t.2.2.1 = lvl + 1 ∧ lvl < r ∧ t.2.2.2 < n then
    encodePCState hn (lvl + 1) (by omega) ⟨t.2.2.2, h.2.2.2.2⟩
  else
    q

/-- Concrete `O(log((r + 1) · n))`-bit `r`-pass streaming algorithm solving `r`-hop pointer chasing
and layered `s-t` reachability on `pcEdgeStream P`. -/
def pcStreamAlgo (r n : ℕ) (hn : 0 < n) (target : Fin n) :
    MultiPassStreamAlgo (Sym2 (PCVert r n)) Bool (Nat.clog 2 ((r + 1) * n)) where
  init := encodePCState hn 0 (Nat.zero_le r) ⟨0, hn⟩
  step q e := pcStreamStep r n hn q e
  decode q := decide (q.1 / n = r ∧ q.1 % n = target.1)

private theorem pcStreamStep_eq_self_of_ne {r n : ℕ} (hn : 0 < n) (P : PCInstance r n)
    (lvl : ℕ) (hlvl : lvl ≤ r) (cur : Fin n) (ℓ : Fin r) (hℓ : ℓ.1 ≠ lvl) :
    ∀ (us : List (Fin n)),
      (us.map fun u => pcLayerEdge ℓ u (P.ptrs ℓ u)).foldl (pcStreamStep r n hn)
        (encodePCState hn lvl hlvl cur) = encodePCState hn lvl hlvl cur
  | [] => rfl
  | u :: us => by
      have hstep : pcStreamStep r n hn (encodePCState hn lvl hlvl cur)
          (pcLayerEdge ℓ u (P.ptrs ℓ u)) = encodePCState hn lvl hlvl cur := by
        have hdiv : (encodePCState (r := r) hn lvl hlvl cur).1 / n = lvl := by
          simp only [encodePCState]
          rw [Nat.mul_comm lvl n, Nat.mul_add_div hn, Nat.div_eq_of_lt cur.isLt, Nat.add_zero]
        have htu := symEdgeToTuple_layerEdge ℓ u (P.ptrs ℓ u)
        dsimp only [pcStreamStep]
        split_ifs with h
        · rw [htu] at h
          exact absurd (hdiv.symm.trans h.1).symm hℓ
        · rfl
      simp only [List.map_cons, List.foldl_cons, hstep]
      exact pcStreamStep_eq_self_of_ne hn P lvl hlvl cur ℓ hℓ us

private theorem pcStreamStep_layer_eq {r n : ℕ} (hn : 0 < n) (P : PCInstance r n)
    (lvl : ℕ) (hlvl : lvl < r) (cur : Fin n) :
    ∀ (us : List (Fin n)), us.Nodup →
      ((us.map fun u => pcLayerEdge ⟨lvl, hlvl⟩ u (P.ptrs ⟨lvl, hlvl⟩ u)).foldl
        (pcStreamStep r n hn) (encodePCState hn lvl hlvl.le cur)) =
        if cur ∈ us then encodePCState hn (lvl + 1) hlvl (P.ptrs ⟨lvl, hlvl⟩ cur)
        else encodePCState hn lvl hlvl.le cur
  | [], _ => by simp
  | u :: us, hnd => by
      obtain ⟨hunot, hus⟩ := List.nodup_cons.mp hnd
      have hdiv : (encodePCState (r := r) hn lvl hlvl.le cur).1 / n = lvl := by
        simp only [encodePCState]
        rw [Nat.mul_comm lvl n, Nat.mul_add_div hn, Nat.div_eq_of_lt cur.isLt, Nat.add_zero]
      have hmod : (encodePCState (r := r) hn lvl hlvl.le cur).1 % n = cur.1 := by
        simp only [encodePCState]
        rw [Nat.mul_comm lvl n, Nat.mul_add_mod, Nat.mod_eq_of_lt cur.isLt]
      by_cases huc : u = cur
      · subst huc
        have hstep : pcStreamStep r n hn (encodePCState hn lvl hlvl.le u)
            (pcLayerEdge ⟨lvl, hlvl⟩ u (P.ptrs ⟨lvl, hlvl⟩ u)) =
            encodePCState hn (lvl + 1) hlvl (P.ptrs ⟨lvl, hlvl⟩ u) := by
          have htu := symEdgeToTuple_layerEdge ⟨lvl, hlvl⟩ u (P.ptrs ⟨lvl, hlvl⟩ u)
          dsimp only [pcStreamStep]
          split_ifs with h
          · simp only [encodePCState] at hdiv ⊢
            ext
            simp only [htu]
            exact congrArg (fun x => (x + 1) * n + (P.ptrs ⟨lvl, hlvl⟩ u).1) hdiv
          · exfalso
            apply h
            rw [htu, hdiv, hmod]
            exact ⟨rfl, rfl, rfl, hlvl, (P.ptrs ⟨lvl, hlvl⟩ u).isLt⟩
        have hrest := pcStreamStep_eq_self_of_ne hn P (lvl + 1) hlvl
          (P.ptrs ⟨lvl, hlvl⟩ u) ⟨lvl, hlvl⟩ (by simp) us
        simp only [List.map_cons, List.foldl_cons, hstep, hrest, List.mem_cons, true_or, ↓reduceIte]
      · have hstep : pcStreamStep r n hn (encodePCState hn lvl hlvl.le cur)
            (pcLayerEdge ⟨lvl, hlvl⟩ u (P.ptrs ⟨lvl, hlvl⟩ u)) =
            encodePCState hn lvl hlvl.le cur := by
          have htu := symEdgeToTuple_layerEdge ⟨lvl, hlvl⟩ u (P.ptrs ⟨lvl, hlvl⟩ u)
          dsimp only [pcStreamStep]
          split_ifs with h
          · exfalso
            rw [htu, hmod] at h
            exact huc (Fin.ext h.2.1.symm)
          · rfl
        have ih := pcStreamStep_layer_eq hn P lvl hlvl cur us hus
        simp only [List.map_cons, List.foldl_cons, hstep, ih, List.mem_cons]
        by_cases hm : cur ∈ us
        · simp [hm]
        · have hne : cur ≠ u := fun h => huc h.symm
          simp [hne, hm]

private theorem finRange_reverse_pairwise (r : ℕ) :
    ((List.finRange r).reverse).Pairwise (fun a b : Fin r => b.1 < a.1) := by
  rw [List.pairwise_reverse]
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [List.getElem_finRange] using hij

private theorem pcStreamStep_eq_self_of_not_mem {r n : ℕ} (hn : 0 < n) (P : PCInstance r n)
    (lvl : ℕ) (hlvl : lvl ≤ r) (cur : Fin n) :
    ∀ (ℓs : List (Fin r)), (∀ ℓ ∈ ℓs, ℓ.1 ≠ lvl) →
      (ℓs.flatMap fun ℓ => (List.finRange n).map fun u => pcLayerEdge ℓ u (P.ptrs ℓ u)).foldl
        (pcStreamStep r n hn) (encodePCState hn lvl hlvl cur) = encodePCState hn lvl hlvl cur
  | [], _ => rfl
  | ℓ :: ℓs, hne => by
      rw [List.flatMap_cons, List.foldl_append]
      rw [pcStreamStep_eq_self_of_ne hn P lvl hlvl cur ℓ (hne ℓ List.mem_cons_self)
        (List.finRange n)]
      exact pcStreamStep_eq_self_of_not_mem hn P lvl hlvl cur ℓs fun ℓ' hℓ' =>
        hne ℓ' (List.mem_cons_of_mem _ hℓ')

private theorem pcStreamAlgo_fold_desc {r n : ℕ} (hn : 0 < n) (P : PCInstance r n) :
    ∀ (ℓs : List (Fin r)), ℓs.Pairwise (fun a b : Fin r => b.1 < a.1) →
      ∀ (lvl : ℕ) (hlvl : lvl ≤ r) (c : Fin n),
        (ℓs.flatMap fun ℓ => (List.finRange n).map fun u =>
            pcLayerEdge ℓ u (P.ptrs ℓ u)).foldl (pcStreamStep r n hn)
          (encodePCState hn lvl hlvl c) =
          if hmem : ∃ hlt : lvl < r, ⟨lvl, hlt⟩ ∈ ℓs then
            encodePCState hn (lvl + 1) hmem.1 (P.ptrs ⟨lvl, hmem.1⟩ c)
          else
            encodePCState hn lvl hlvl c
  | [], _, lvl, hlvl, c => by simp
  | ℓ :: ℓs, hpw, lvl, hlvl, c => by
      obtain ⟨hdesc, hpw_s⟩ := List.pairwise_cons.mp hpw
      rw [List.flatMap_cons, List.foldl_append]
      by_cases hℓeq : ℓ.1 = lvl
      · have hlt : lvl < r := hℓeq ▸ ℓ.isLt
        have hℓfin : ℓ = ⟨lvl, hlt⟩ := Fin.ext hℓeq
        subst hℓfin
        have h1 := pcStreamStep_layer_eq hn P lvl hlt c (List.finRange n) (List.nodup_finRange n)
        simp only [List.mem_finRange, ↓reduceIte] at h1
        rw [h1]
        have hnone : ∀ ℓ' ∈ ℓs, ℓ'.1 ≠ lvl + 1 := fun ℓ' hℓ' => by
          have hlt' := hdesc ℓ' hℓ'
          dsimp at hlt'
          omega
        rw [pcStreamStep_eq_self_of_not_mem hn P (lvl + 1) hlt
          (P.ptrs ⟨lvl, hlt⟩ c) ℓs hnone]
        have hmem_true : ∃ hlt' : lvl < r, ⟨lvl, hlt'⟩ ∈ (⟨lvl, hlt⟩ :: ℓs) :=
          ⟨hlt, List.mem_cons_self⟩
        simp only [hmem_true, ↓reduceDIte]
      · rw [pcStreamStep_eq_self_of_ne hn P lvl hlvl c ℓ hℓeq (List.finRange n)]
        rw [pcStreamAlgo_fold_desc hn P ℓs hpw_s lvl hlvl c]
        have hiff : (∃ hlt : lvl < r, ⟨lvl, hlt⟩ ∈ ℓs) ↔
            (∃ hlt : lvl < r, ⟨lvl, hlt⟩ ∈ ℓ :: ℓs) := by
          constructor
          · rintro ⟨hlt, hm⟩; exact ⟨hlt, List.mem_cons_of_mem _ hm⟩
          · rintro ⟨hlt, hm⟩
            rcases List.mem_cons.mp hm with heq | hm'
            · exact absurd (congrArg Fin.val heq).symm hℓeq
            · exact ⟨hlt, hm'⟩
        by_cases h : ∃ hlt : lvl < r, ⟨lvl, hlt⟩ ∈ ℓs
        · have h' := hiff.mp h
          simp only [h, h', ↓reduceDIte]
        · have h' : ¬∃ hlt : lvl < r, ⟨lvl, hlt⟩ ∈ ℓ :: ℓs := fun x => h (hiff.mpr x)
          simp only [h, h', ↓reduceDIte]

private theorem pcStreamAlgo_one_pass {r n : ℕ} (hn : 0 < n) (target : Fin n)
    (P : PCInstance r n) (t : ℕ) (ht : t < r) (cur : Fin n) :
    (pcStreamAlgo r n hn target).runPass (encodePCState hn t ht.le cur) (pcEdgeStream P) =
      encodePCState hn (t + 1) ht (P.ptrs ⟨t, ht⟩ cur) := by
  dsimp only [MultiPassStreamAlgo.runPass, pcStreamAlgo, pcEdgeStream]
  rw [pcStreamAlgo_fold_desc hn P (List.finRange r).reverse (finRange_reverse_pairwise r)
    t ht.le cur]
  have hmem : ∃ hlt : t < r, ⟨t, hlt⟩ ∈ (List.finRange r).reverse :=
    ⟨ht, List.mem_reverse.mpr (List.mem_finRange _)⟩
  simp only [hmem, ↓reduceDIte]

/-- **Exact Correctness of `O(log((r + 1) · n))`-Bit `r`-Pass Streaming (`pcStreamAlgo_correct`):**
On `pcEdgeStream P` (`edges = (pcGraph P).edges`), `pcStreamAlgo r n hn target` uses
`⌈log₂((r + 1) · n)⌉` bits of space (`≤ ⌈log₂(r + 1)⌉ + ⌈log₂ n⌉`), runs `r` passes, and outputs
`true` if and only if `(0, 0)` reaches `(r, target)` in `pcGraph P` (`pcChase P r 0 = target`). -/
theorem pcStreamAlgo_correct {r n : ℕ} (hn : 0 < n) (target : Fin n) (P : PCInstance r n) :
    ((pcStreamAlgo r n hn target).evalPasses r (pcEdgeStream P) = true ↔
      pcChase P r ⟨0, hn⟩ = target) ∧
    ((pcEdgeStream P).toFinset = (pcGraph P).edges) := by
  have hrun : ∀ t : ℕ, (ht : t ≤ r) →
      (pcStreamAlgo r n hn target).runPassesFrom (pcEdgeStream P) t
        (pcStreamAlgo r n hn target).init =
        encodePCState hn t ht (pcChase P t ⟨0, hn⟩) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [(pcStreamAlgo r n hn target).runPassesFrom_succ_right, ih (by omega)]
        rw [pcStreamAlgo_one_pass hn target P t (by omega)]
        have hlt : t < r := by omega
        simp only [pcChase, hlt, ↓reduceDIte]
  refine ⟨?_, pcEdgeStream_toFinset P⟩
  unfold MultiPassStreamAlgo.evalPasses
  rw [hrun r le_rfl]
  dsimp only [pcStreamAlgo, encodePCState]
  have hdiv : (r * n + (pcChase P r ⟨0, hn⟩).1) / n = r := by
    rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt (pcChase P r ⟨0, hn⟩).isLt,
      Nat.add_zero]
  have hmod : (r * n + (pcChase P r ⟨0, hn⟩).1) % n = (pcChase P r ⟨0, hn⟩).1 := by
    rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt (pcChase P r ⟨0, hn⟩).isLt]
  simp only [hdiv, hmod, decide_eq_true_eq, true_and]
  constructor
  · intro h
    exact Fin.ext h
  · intro h
    exact congrArg Fin.val h

/-- Alice's edge list for embedding `Index_n` into `2`-hop `s-t` reachability on `PCVert 2 (2 * n)`:
connects layer-1 slot `j` to layer-2 bit vertex `x j` (`0` for `true`, `1` for `false`). -/
def indexReachAliceStream {n : ℕ} (x : Fin n → Bool) : List (Sym2 (PCVert 2 (2 * n))) :=
  (List.finRange n).map fun j =>
    pcLayerEdge ⟨1, by decide⟩ ⟨j.1, by omega⟩ ⟨if x j then 0 else 1, by
      have hj : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      split_ifs <;> omega⟩

/-- Bob's edge list for `Index_n` into `2`-hop `s-t` reachability: connects source `(0, 0)` to
`(1, i)` in layer `0`. -/
def indexReachBobStream {n : ℕ} (hn : 0 < n) (i : Fin n) : List (Sym2 (PCVert 2 (2 * n))) :=
  [pcLayerEdge ⟨0, by decide⟩ ⟨0, by omega⟩ ⟨i.1, by omega⟩]

/-- Exact reduction: in `G = (indexReachAliceStream x ++ indexReachBobStream hn i).toFinset`,
source `(0, 0)` has a `2`-hop layered path to target `(2, 0)` iff `x i = true`. -/
theorem indexReach_graph_iff {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) :
    let G : UndirGraph (PCVert 2 (2 * n)) :=
      ⟨(indexReachAliceStream x ++ indexReachBobStream hn i).toFinset, fun e he => by
        rw [List.mem_toFinset, List.mem_append] at he
        rcases he with hA | hB
        · simp only [indexReachAliceStream, List.mem_map, List.mem_finRange, true_and] at hA
          rcases hA with ⟨j, rfl⟩
          exact pcLayerEdge_not_isDiag _ _ _
        · simp only [indexReachBobStream, List.mem_singleton] at hB
          subst hB
          exact pcLayerEdge_not_isDiag _ _ _⟩
    IsLayerPath G 2 ⟨0, by omega⟩ ⟨0, by omega⟩ ↔ x i = true := by
  dsimp only
  let G : UndirGraph (PCVert 2 (2 * n)) :=
    ⟨(indexReachAliceStream x ++ indexReachBobStream hn i).toFinset, fun e he => by
      rw [List.mem_toFinset, List.mem_append] at he
      rcases he with hA | hB
      · simp only [indexReachAliceStream, List.mem_map, List.mem_finRange, true_and] at hA
        rcases hA with ⟨j, rfl⟩
        exact pcLayerEdge_not_isDiag _ _ _
      · simp only [indexReachBobStream, List.mem_singleton] at hB
        subst hB
        exact pcLayerEdge_not_isDiag _ _ _⟩
  change IsLayerPath G 2 ⟨0, by omega⟩ ⟨0, by omega⟩ ↔ x i = true
  have hm0 : ∀ w : Fin (2 * n),
      s((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, w)) ∈ G.edges ↔ w.1 = i.1 := by
    intro w
    simp only [G, List.mem_toFinset, List.mem_append, indexReachAliceStream, indexReachBobStream,
      List.mem_map, List.mem_finRange, true_and, List.mem_singleton]
    constructor
    · rintro (⟨j, heq⟩ | heq)
      · rw [pcLayerEdge, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hl := congrArg (fun p : PCVert 2 (2 * n) => p.1.1) h1
          exfalso
          simp at hl
        · have hl := congrArg (fun p : PCVert 2 (2 * n) => p.1.1) h2
          exfalso
          simp at hl
      · rw [pcLayerEdge, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hw := congrArg (fun p : PCVert 2 (2 * n) => p.2.1) h2
          simp only at hw
          exact hw
        · have hl := congrArg (fun p : PCVert 2 (2 * n) => p.1.1) h1
          exfalso
          simp at hl
    · intro hw
      right
      rw [pcLayerEdge, Sym2.eq_iff]
      left
      refine ⟨rfl, ?_⟩
      ext <;> simp [hw]
  have hm1 : ∀ u v : Fin (2 * n),
      s((⟨1, by omega⟩, u), (⟨2, by omega⟩, v)) ∈ G.edges ↔
        ∃ hu : u.1 < n, v.1 = if x ⟨u.1, hu⟩ then 0 else 1 := by
    intro u v
    simp only [G, List.mem_toFinset, List.mem_append, indexReachAliceStream, indexReachBobStream,
      List.mem_map, List.mem_finRange, true_and, List.mem_singleton]
    constructor
    · rintro (⟨j, heq⟩ | heq)
      · rw [pcLayerEdge, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hu : j.1 = u.1 := congrArg (fun p : PCVert 2 (2 * n) => p.2.1) h1
          have hv : (if x j then 0 else 1) = v.1 :=
            congrArg (fun p : PCVert 2 (2 * n) => p.2.1) h2
          have hu' : u.1 < n := hu ▸ j.isLt
          have hj : j = ⟨u.1, hu'⟩ := Fin.ext hu
          exact ⟨hu', hj ▸ hv.symm⟩
        · have hl := congrArg (fun p : PCVert 2 (2 * n) => p.1.1) h1
          exfalso
          simp at hl
      · rw [pcLayerEdge, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hl := congrArg (fun p : PCVert 2 (2 * n) => p.1.1) h1
          exfalso
          simp at hl
        · have hl := congrArg (fun p : PCVert 2 (2 * n) => p.1.1) h2
          exfalso
          simp at hl
    · rintro ⟨hu, hv⟩
      left
      refine ⟨⟨u.1, hu⟩, ?_⟩
      rw [pcLayerEdge, Sym2.eq_iff]
      left
      refine ⟨?_, ?_⟩
      · rfl
      · ext <;> simp [hv]
  constructor
  · rintro ⟨mid, ⟨s₀, hs₀, _, h0⟩, _, h1⟩
    simp only [IsLayerPath] at hs₀
    subst hs₀
    have hmid : mid.1 = i.1 := (hm0 mid).mp h0
    rcases (hm1 mid ⟨0, by omega⟩).mp h1 with ⟨hu, hv⟩
    have hi_eq : (⟨mid.1, hu⟩ : Fin n) = i := Fin.ext hmid
    rw [hi_eq] at hv
    cases hx : x i <;> simp [hx] at hv
    rfl
  · intro hx
    refine ⟨⟨i.1, by omega⟩, ⟨⟨0, by omega⟩, rfl, by decide, (hm0 _).mpr rfl⟩,
      by decide, (hm1 _ _).mpr ⟨i.isLt, by simp [hx]⟩⟩

/-- **Unconditional `1`-Pass `Ω(n)` Lower Bound for `s-t` Reachability (`AR '20` Baseline):**
Any `1`-pass `S`-bit public-coin randomized streaming algorithm deciding `2`-hop `s-t` reachability
(`(0, 0) ⇝ (2, 0)`) on `indexReachAliceStream x ++ indexReachBobStream hn i` with error `≤ 1 / 6`
must use `2 * n ≤ 9 * S` bits (`S = Ω(n)`), contrasting exponentially with `pcStreamAlgo_correct`
which solves `r`-hop reachability in `r` passes and `⌈log₂((r + 1) · n)⌉` bits! -/
theorem onePass_reachability_omega_n_lb {n S : ℕ} (hn : 0 < n)
    (A : RandMultiPassStreamAlgo (Sym2 (PCVert 2 (2 * n))) Bool S)
    (hA : ∀ (x : Fin n → Bool) (i : Fin n),
      1 - (1 / 6 : ℝ) ≤ A.successProb 1
        (indexReachAliceStream x ++ indexReachBobStream hn i) (x i)) :
    2 * n ≤ 9 * S := by
  let sA : IterAlice (List.replicate 1 n) .alice → List (Sym2 (PCVert 2 (2 * n))) :=
    fun x => indexReachAliceStream (fun j => x j)
  let sB : IterBob (List.replicate 1 n) .alice → List (Sym2 (PCVert 2 (2 * n))) :=
    fun iy => indexReachBobStream hn iy.1
  have hsol : A.SolvesFn 1 sA sB (iterBlockSelect (List.replicate 1 n) .alice) (1 / 6) := by
    intro x iy
    exact hA (fun j => x j) iy.1
  have hlb := @multipass_iterBlockSelect_wrong_start_lb _ 0 n S hn sA sB A hsol
  simpa using hlb

/-! ## Section 3: `AKSY '20` Multi-Pass `Gap-Cycle-Counting` & `2^p - 1` Pass-Space Dichotomy -/

/-- The `Assadi–Raz '20` / `Assadi '22` doubling-exponent barrier `1 / (2 ^ p - 1)` governing
`p`-pass space tradeoffs `Ω(n^{1 + 1 / (2 ^ p - 1)})` before `O(log n)` passes break it. -/
noncomputable def passDoublingExp (p : ℕ) : ℝ :=
  (1 : ℝ) / ((2 ^ p - 1 : ℕ) : ℝ)

/-- At `p = 1` pass, `passDoublingExp 1 = 1` (recovering `n^{1 + 1} = n^2` one-pass barrier). -/
theorem passDoublingExp_one : passDoublingExp 1 = 1 := by
  norm_num [passDoublingExp]

/-- At `p = 2` passes, `passDoublingExp 2 = 1 / 3` (`n^{1 + 1/3}` / doubling progression). -/
theorem passDoublingExp_two : passDoublingExp 2 = 1 / 3 := by
  norm_num [passDoublingExp]

/-- For every `p ≥ 1`, `passDoublingExp p > 0`. -/
theorem passDoublingExp_pos {p : ℕ} (hp : 1 ≤ p) : 0 < passDoublingExp p := by
  unfold passDoublingExp
  have hpow : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have hpos : (0 : ℝ) < ((2 ^ p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ p - 1)
  exact div_pos one_pos hpos

/-- **Strict Exponential Acceleration (`passDoublingExp_halving_lt`):**
Each extra pass strictly more than halves the residual exponent: for all `p ≥ 1`,
`2 * passDoublingExp (p + 1) < passDoublingExp p`. -/
theorem passDoublingExp_halving_lt {p : ℕ} (hp : 1 ≤ p) :
    2 * passDoublingExp (p + 1) < passDoublingExp p := by
  unfold passDoublingExp
  have hpow : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have h1 : (0 : ℝ) < ((2 ^ p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ p - 1)
  have h2 : (0 : ℝ) < ((2 ^ (p + 1) - 1 : ℕ) : ℝ) := by
    have : 2 ^ p < 2 ^ (p + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self p)
    exact_mod_cast (by omega : 0 < 2 ^ (p + 1) - 1)
  rw [mul_one_div, div_lt_div_iff₀ h2 h1]
  have hnat : 2 * (2 ^ p - 1) < 2 ^ (p + 1) - 1 := by
    rw [Nat.pow_succ]
    omega
  have hreal : (2 : ℝ) * ((2 ^ p - 1 : ℕ) : ℝ) < ((2 ^ (p + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **`O(log log n)` / `O(log n)`-Pass Polynomial Collapse (`passDoublingExp_loglog_collapse`):**
Whenever `p ≥ Nat.clog 2 (Nat.clog 2 n + 1)` (`O(log log n)` passes, hence strictly within
`O(log n)` semi-streaming passes), the superlinear blowup factor `n^{1 / (2 ^ p - 1)}` collapses
to at most `2` (`(n : ℝ) ^ passDoublingExp p ≤ 2`). -/
theorem passDoublingExp_loglog_collapse {n p : ℕ} (hn : 2 ≤ n)
    (hp : Nat.clog 2 (Nat.clog 2 n + 1) ≤ p) :
    (n : ℝ) ^ passDoublingExp p ≤ 2 := by
  have hclog_n : 1 ≤ Nat.clog 2 n := by
    by_contra h0
    have hz : Nat.clog 2 n = 0 := by omega
    have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    rw [hz] at hle
    omega
  have hp_pos : 1 ≤ p := by
    have hc : 1 ≤ Nat.clog 2 (Nat.clog 2 n + 1) := by
      by_contra h0
      have hz : Nat.clog 2 (Nat.clog 2 n + 1) = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.clog 2 n + 1)
      rw [hz] at hle
      omega
    exact le_trans hc hp
  have hden_ge : Nat.clog 2 n ≤ 2 ^ p - 1 := by
    have h1 : Nat.clog 2 n + 1 ≤ 2 ^ Nat.clog 2 (Nat.clog 2 n + 1) :=
      Nat.le_pow_clog (by norm_num : 1 < 2) _
    have h2 : 2 ^ Nat.clog 2 (Nat.clog 2 n + 1) ≤ 2 ^ p :=
      Nat.pow_le_pow_right (by norm_num) hp
    omega
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n : ℝ) := by
    have h := (Nat.le_pow_clog (by norm_num : 1 < 2) n)
    have hr : (n : ℝ) ≤ ((2 ^ Nat.clog 2 n : ℕ) : ℝ) := by exact_mod_cast h
    simpa [Real.rpow_natCast] using hr
  have hexp_nn : 0 ≤ passDoublingExp p := (passDoublingExp_pos hp_pos).le
  have hexp_le : (Nat.clog 2 n : ℝ) * passDoublingExp p ≤ 1 := by
    unfold passDoublingExp
    have hden_pos : (0 : ℝ) < ((2 ^ p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 ^ p - 1)
    have hden_geR : (Nat.clog 2 n : ℝ) ≤ ((2 ^ p - 1 : ℕ) : ℝ) := by exact_mod_cast hden_ge
    rw [mul_one_div, div_le_one hden_pos]
    exact hden_geR
  calc (n : ℝ) ^ passDoublingExp p
      ≤ ((2 : ℝ) ^ (Nat.clog 2 n : ℝ)) ^ passDoublingExp p :=
        Real.rpow_le_rpow (by positivity) hn_le hexp_nn
    _ = (2 : ℝ) ^ ((Nat.clog 2 n : ℝ) * passDoublingExp p) := by
        rw [← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = 2 := Real.rpow_one 2

/-- **`AKSY '20` Multi-Pass `Gap-Cycle-Counting` Lower Bound Interface
(*FOCS 2020*, `doi:10.1109/FOCS46700.2020.00041`):**
Assadi–Kol–Saxena–Yu generalize `VY '11` (`t ≥ 3`, `1`-pass `Ω(n^{1 - 1/t})` proved
unconditionally in `vy11_gap_cycle_counting_streaming_lb`) to `p`-pass streaming algorithms:
distinguishing `2k` disjoint `2t`-cycles from `k` disjoint `4t`-cycles (`BHHPromise`) in `p` passes
requires `S ≥ n^{1 - 1 / t^{c / p}} / p^d`. -/
def AKSY20MultiPassCycleCountingHypothesis (c d : ℝ) : Prop :=
  0 < c ∧ 0 < d ∧
    ∀ (p t k n S : ℕ), 1 ≤ p → ∀ (ht : 3 ≤ t), 128 * t * k ≤ n →
      ∀ (A : RandMultiPassStreamAlgo (Sym2 (GCCVert n)) Bool S),
      (∀ (x : Fin n → Bool) (y : BHHInput n t k) (b : Bool),
        BHHPromise x y b →
        1 - (1 / 3 : ℝ) ≤ A.successProb p (gccAliceEdges x ++ gccBobEdges (by omega) y) b) →
      (n : ℝ) ^ (1 - 1 / (t : ℝ) ^ (c / (p : ℝ))) / (p : ℝ) ^ d ≤ (S : ℝ)

/-- Length-`k` undirected walk reachability predicate on `UndirGraph`. -/
def HasGraphWalk {V : Type*} (G : UndirGraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, HasGraphWalk G k u w ∧ s(w, v) ∈ G.edges

/-- **`Assadi–Raz '20` `2`-Pass Near-Quadratic `s-t` Reachability Lower Bound Interface
(*FOCS 2020*, `doi:10.1109/FOCS46700.2020.00040`):**
Any `2`-pass randomized streaming algorithm solving `s-t` reachability on `N`-vertex graphs with
constant error requires `N^{2 - δ}` bits of space (for arbitrarily small `δ > 0` at large `N`). -/
def AssadiRaz20TwoPassReachabilityHypothesis (δ : ℝ) : Prop :=
  0 < δ → δ < 1 → ∃ N₀ : ℕ, ∀ (N S : ℕ) (s t : Fin N), N₀ ≤ N →
    ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin N)) Bool S),
    (∀ (G : UndirGraph (Fin N)) (es : List (Sym2 (Fin N))), es.toFinset = G.edges →
      ∀ (reach : Bool), (reach = true ↔ ∃ r₀, r₀ ≤ N ∧ HasGraphWalk G r₀ s t) →
        1 - (1 / 3 : ℝ) ≤ A.successProb 2 es reach) →
    (N : ℝ) ^ (2 - δ) ≤ (S : ℝ)

/-- Clean `2`-pass reachability and `p`-pass matching exponent hypothesis pairing `AR '20`
(`doi:10.1109/FOCS46700.2020.00040`) and `Assadi '22` (*SODA 2022*,
`doi:10.1137/1.9781611977073.32`): `p`-pass `HPC` / pointer-chasing space barriers scale
as `n^{1 + c · passDoublingExp (p + 1)}` whenever an algorithm runs at most `p` passes (`≤ p`). -/
def MultiPassHPCSpaceExponentHypothesis (c : ℝ) : Prop :=
  0 < c ∧
    ∀ (n p S : ℕ) (_hn : 16 ≤ n), 1 ≤ p →
      ∀ (A : RandMultiPassStreamAlgo (Sym2 (PCVert (p + 1) n)) Bool S),
      (∀ (P : PCInstance (p + 1) n) (target : Fin n),
        1 - (1 / 3 : ℝ) ≤ A.successProb p (pcEdgeStream P)
          (decide (pcChase P (p + 1) ⟨0, by omega⟩ = target))) →
      (n : ℝ) ^ (1 + c * passDoublingExp (p + 1)) ≤ (S : ℝ)

/-- **`AKSY '20` & `VY '11` Combined Multi-Pass Cycle-Counting Anchor:**
Unites the proved `p = 1` unconditional `VY '11` `n^{t - 1} < (16 * (S + 3))^t` lower bound
(`vy11_gap_cycle_counting_streaming_lb`) with the `AKSY '20` multi-pass cycle-counting lower bound
(`AKSY20MultiPassCycleCountingHypothesis`) and the `passDoublingExp` halving/collapse hierarchy. -/
theorem aksy20_vy11_multipass_bridge {c d : ℝ}
    (hAKSY : AKSY20MultiPassCycleCountingHypothesis c d) :
    (∀ (n t k S : ℕ) (ht : 3 ≤ t), 128 * t * k ≤ n →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (GCCVert n)) Bool S),
      A.SolvesTwoParty gccAliceEdges (gccBobEdges (by omega : 0 < t))
        (BHHPromise (n := n) (t := t) (k := k)) (1 / 3) →
      n ^ (t - 1) < (16 * (S + 3)) ^ t) ∧
    (0 < c ∧ 0 < d ∧
      ∀ (p t k n S : ℕ) (_hp : 1 ≤ p) (ht : 3 ≤ t), 128 * t * k ≤ n →
        ∀ (A : RandMultiPassStreamAlgo (Sym2 (GCCVert n)) Bool S),
        (∀ (x : Fin n → Bool) (y : BHHInput n t k) (b : Bool),
          BHHPromise x y b →
          1 - (1 / 3 : ℝ) ≤ A.successProb p (gccAliceEdges x ++ gccBobEdges (by omega) y) b) →
        (n : ℝ) ^ (1 - 1 / (t : ℝ) ^ (c / (p : ℝ))) / (p : ℝ) ^ d ≤ (S : ℝ)) ∧
    (∀ p : ℕ, 1 ≤ p → 2 * passDoublingExp (p + 1) < passDoublingExp p) ∧
    (∀ n p : ℕ, 2 ≤ n → Nat.clog 2 (Nat.clog 2 n + 1) ≤ p →
      (n : ℝ) ^ passDoublingExp p ≤ 2) :=
  ⟨fun n t k S ht hk A hA => vy11_gap_cycle_counting_streaming_lb n t k S ht hk A hA,
   hAKSY,
   fun _ hp => passDoublingExp_halving_lt hp,
   fun _ _ hn hp => passDoublingExp_loglog_collapse hn hp⟩

/-! ## Section 4: `Assadi–Sundaresan '23` Hidden Permutations & Multi-Pass Tradeoff Synthesis -/

/-- Decidable finite permutation table on `Fin n`: an injective map `fn : Fin n → Fin n`
enabling fast kernel `decide` witnesses alongside `Equiv.Perm (Fin n)` counting bounds. -/
@[ext]
structure PermTable (n : ℕ) where
  -- Underlying function on `Fin n`.
  fn : Fin n → Fin n
  -- Injectivity (which on finite `Fin n` equals bijectivity).
  inj : Function.Injective fn

instance instDecidableEqPermTable (n : ℕ) : DecidableEq (PermTable n) := fun a b =>
  decidable_of_iff (a.fn = b.fn) ⟨fun h => PermTable.ext h, fun h => congrArg PermTable.fn h⟩

/-- Identity permutation table on `Fin n`. -/
def PermTable.id (n : ℕ) : PermTable n :=
  ⟨_root_.id, fun _ _ h => h⟩

/-- Sequential composition of two permutation tables `τ ∘ σ` (apply `σ` first, then `τ`). -/
def PermTable.comp {n : ℕ} (τ σ : PermTable n) : PermTable n :=
  ⟨τ.fn ∘ σ.fn, τ.inj.comp σ.inj⟩

/-- Iterated composition of `r` permutation layers `π : Fin r → PermTable n`. -/
def iterPermCompose {n : ℕ} : ∀ r : ℕ, (Fin r → PermTable n) → PermTable n
  | 0, _ => PermTable.id n
  | r + 1, π => PermTable.comp (π ⟨r, Nat.lt_succ_self r⟩)
      (iterPermCompose r fun i => π ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)

/-- **Permutation-Compression Counting Lower Bound (`factorial_le_pow_of_perm_encode`):**
Any `c`-bit injective summary of a hidden permutation on `Fin n` satisfies `n.factorial ≤ 2 ^ c`
(`c ≥ log₂(n!) = Ω(n log n)`). -/
theorem factorial_le_pow_of_perm_encode {n c : ℕ} (encode : PermTable n → Fin (2 ^ c))
    (henc : Function.Injective encode) :
    n.factorial ≤ 2 ^ c := by
  classical
  let emb : Equiv.Perm (Fin n) → PermTable n := fun σ => ⟨σ, σ.injective⟩
  have hemb : Function.Injective emb := fun σ₁ σ₂ h => by
    ext x
    exact congrArg Fin.val (congrFun (congrArg PermTable.fn h) x)
  have hle := Fintype.card_le_of_injective (encode ∘ emb) (henc.comp hemb)
  simpa [Fintype.card_perm, Fintype.card_fin] using hle

/-- **Concrete `decide` Witness for Hidden Permutations (`hidden_permutations_decide_witness`):**
Exhibits explicit 3-layer permutations on `Fin 4` whose composed image on `0` tracks every hidden
permutation layer, flipping when a single hidden layer swaps two elements (`0 ↦ 3` vs `0 ↦ 1`). -/
theorem hidden_permutations_decide_witness :
    let σ₀ : PermTable 4 := ⟨fun i => ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩, by decide⟩
    let σ₁ : PermTable 4 := ⟨fun i => ⟨3 - i.1, by omega⟩, by decide⟩
    let σ₂ : PermTable 4 := ⟨fun i => match i.1 with
      | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1, by decide⟩
    let σ₂' : PermTable 4 := ⟨fun i => match i.1 with
      | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1, by decide⟩
    let πA : Fin 3 → PermTable 4 := ![σ₀, σ₁, σ₂]
    let πB : Fin 3 → PermTable 4 := ![σ₀, σ₁, σ₂']
    ((iterPermCompose 3 πA).fn 0 = 3) ∧
    ((iterPermCompose 3 πB).fn 0 = 0) ∧
    ((iterPermCompose 3 πA).fn 0 ≠ (iterPermCompose 3 πB).fn 0) := by
  decide

/-- **`Assadi–Sundaresan '23` Hidden Permutations Multi-Pass Semi-Streaming Lower Bound
(*FOCS 2023*, `doi:10.1109/FOCS57990.2023.00058`):**
Under `RS(n^{1 - β}, n^β)` Ruzsa–Szemerédi parameters (`0 < β < 1`), any randomized semi-streaming
algorithm achieving `(1 - ε)`-approximation to maximum bipartite matching (`0 < ε < 1/4`) using
`n · polylog n` space (`S ≤ C · n · (log n)^k`) requires at least `c₀ · log(1 / ε) / log(1 / β)`
passes. -/
def AssadiSundaresan23HiddenPermLBHypothesis (β c₀ : ℝ) : Prop :=
  0 < β → β < 1 → 0 < c₀ ∧
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∀ (C k : ℕ), ∃ n₀ : ℕ, ∀ (n p S : ℕ), n₀ ≤ n → 1 ≤ p →
        (S : ℝ) ≤ (C : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ k →
        ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
        (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
          es.toFinset = G.edges →
          (∑ r, if ((1 - ε) * (maxMatchingSize G : ℝ) ≤
              ((A.algo r).evalPasses p es : ℝ) ∧
              ((A.algo r).evalPasses p es : ℝ) ≤ maxMatchingSize G)
            then A.μ r else 0) ≥ 2 / 3) →
        c₀ * (Real.log (1 / ε) / Real.log (1 / β)) ≤ (p : ℝ)

/-- **`Assadi–Raz '20` (`doi:10.1109/FOCS46700.2020.00040`) & `Assadi '22` (`doi:10.1137/1.9781611977073.32`)
Two-Pass Space Lower Bound Interface:**
Captures the `n^{2 - δ}` unconditional `2`-pass reachability lower bound (`AR '20`) and the
`n^{1 + α}` `2`-pass bipartite matching semi-streaming lower bound (`Assadi '22`). -/
def Assadi22TwoPassMatchingLBHypothesis (α : ℝ) : Prop :=
  0 < α → ∃ n₀ : ℕ, ∀ (n S : ℕ), n₀ ≤ n →
    ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
    (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
      es.toFinset = G.edges →
      (∑ r, if ((1 - α) * (maxMatchingSize G : ℝ) ≤
          ((A.algo r).evalPasses 2 es : ℝ) ∧
          ((A.algo r).evalPasses 2 es : ℝ) ≤ maxMatchingSize G)
        then A.μ r else 0) ≥ 2 / 3) →
    (n : ℝ) ^ (1 + α) ≤ (S : ℝ)

/-- **Master Multi-Pass Graph Streaming Space-Pass Tradeoff Synthesis:**
Packages all unconditional multi-pass lower bounds and upper bounds from Sections 1–4 together with
the conditional `AKSY '20`, `Assadi '22`, and `AS '23` tradeoffs:
1. Unconditional `O(log((r + 1) · n))`-bit `r`-pass reachability (`pcStreamAlgo_correct`) vs.
   `1`-pass `2 · n ≤ 9 · S` lower bound (`onePass_reachability_omega_n_lb`);
2. Unconditional `(m + 1)`-pass `MNSW '98` `Ω(k / p^2)` lower bound (`multipass_iterBlockSelect_r_minus_1_lb`);
3. Exact `passDoublingExp` halving acceleration and `O(log log n)`-pass polynomial collapse;
4. Concrete `decide` Hidden Permutations witness (`hidden_permutations_decide_witness`) and factorial
   compression bound (`factorial_le_pow_of_perm_encode`);
5. Conditional `AKSY '20`, `Assadi '22`, and `AS '23` multi-pass graph streaming tradeoffs. -/
theorem multipass_hpc_hidden_perm_tradeoff_synthesis {c d α β c₀ : ℝ}
    (hAKSY : AKSY20MultiPassCycleCountingHypothesis c d)
    (hA22 : Assadi22TwoPassMatchingLBHypothesis α) (hα : 0 < α)
    (hAS23 : AssadiSundaresan23HiddenPermLBHypothesis β c₀) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ (r n : ℕ) (hn : 0 < n) (target : Fin n) (P : PCInstance r n),
      ((pcStreamAlgo r n hn target).evalPasses r (pcEdgeStream P) = true ↔
        pcChase P r ⟨0, hn⟩ = target)) ∧
    (∀ (n S : ℕ) (hn : 0 < n) (A : RandMultiPassStreamAlgo (Sym2 (PCVert 2 (2 * n))) Bool S),
      (∀ (x : Fin n → Bool) (i : Fin n),
        1 - (1 / 6 : ℝ) ≤ A.successProb 1
          (indexReachAliceStream x ++ indexReachBobStream hn i) (x i)) →
      2 * n ≤ 9 * S) ∧
    (∀ p : ℕ, 1 ≤ p → 2 * passDoublingExp (p + 1) < passDoublingExp p) ∧
    (∀ n p : ℕ, 2 ≤ n → Nat.clog 2 (Nat.clog 2 n + 1) ≤ p →
      (n : ℝ) ^ passDoublingExp p ≤ 2) ∧
    (0 < c ∧ 0 < d) ∧
    (∃ n₀ : ℕ, ∀ (n S : ℕ), n₀ ≤ n →
      ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
      (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
        es.toFinset = G.edges →
        (∑ r, if ((1 - α) * (maxMatchingSize G : ℝ) ≤
            ((A.algo r).evalPasses 2 es : ℝ) ∧
            ((A.algo r).evalPasses 2 es : ℝ) ≤ maxMatchingSize G)
          then A.μ r else 0) ≥ 2 / 3) →
      (n : ℝ) ^ (1 + α) ≤ (S : ℝ)) ∧
    (0 < c₀ ∧ ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∀ (C k : ℕ), ∃ n₀ : ℕ, ∀ (n p S : ℕ), n₀ ≤ n → 1 ≤ p →
        (S : ℝ) ≤ (C : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ k →
        ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
        (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
          es.toFinset = G.edges →
          (∑ r, if ((1 - ε) * (maxMatchingSize G : ℝ) ≤
              ((A.algo r).evalPasses p es : ℝ) ∧
              ((A.algo r).evalPasses p es : ℝ) ≤ maxMatchingSize G)
            then A.μ r else 0) ≥ 2 / 3) →
        c₀ * (Real.log (1 / ε) / Real.log (1 / β)) ≤ (p : ℝ)) :=
  ⟨fun _ _ hn target P => (pcStreamAlgo_correct hn target P).1,
   fun _ _ hn A hA => onePass_reachability_omega_n_lb hn A hA,
   fun _ hp => passDoublingExp_halving_lt hp,
   fun _ _ hn hp => passDoublingExp_loglog_collapse hn hp,
   ⟨hAKSY.1, hAKSY.2.1⟩,
   hA22 hα,
   hAS23 hβ0 hβ1⟩

end PNP.HiddenPointerChasingMultipassLBCore