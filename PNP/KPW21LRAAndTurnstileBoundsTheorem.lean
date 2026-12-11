/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.KPW21StreamingLowerBoundsCore
import PNP.LNW14LinearSketchCollapseCore

/-!
# Row-Arrival Low-Rank Approximation and Bounded-Length Turnstile Bounds (`KPW '21` §6)

This module formalizes Section 6 of Akshay Kamath, Eric Price, and David P. Woodruff,
*A Simple Proof of a New Set Disjointness with Applications to Data Streams*, CCC 2021
(`https://doi.org/10.4230/LIPIcs.CCC.2021.37`) and `arXiv:2105.11338v1`
(`https://doi.org/10.48550/arXiv.2105.11338`), together with explicit falsification witnesses and
repaired proofs:

1. **Repaired 1-Pass 1-Sparse Row-Arrival Low-Rank Approximation (`Theorem 25`, Section 1):**
   - Explicit counterexample refuting the published constant-factor Frobenius claim at `d = 1296`
     (`kpw21_e6_thm25_l1277_frob_counterexample`: `323 / 318 < 1.02` with `v_{i*} = 0`).
   - Both repaired `Ω(√d)` 1-pass deterministic lower bounds via `MostlyDISJ_{d, 4m, 6m}` checking
     `≥ 2` occurrences in the second half: relative Frobenius error `ε = O(1 / √d)`
     (`kpw21_theorem25a_frob_lra_lb`) and constant-factor / `o(d^{1/4})` spectral-norm rank-1 LRA
     (`kpw21_theorem25b_spectral_lra_lb`).
2. **Bounded-Length Turnstile `O((L/ε)^{2/3})` Upper Bound & `Ω(min(n, L))` Non-Strict Separation
   (`Theorem 26` & `Remark 27`, Section 2):**
   - Explicit threshold false-positive counterexample (`kpw21_e6_thm26_threshold_counterexample`).
   - Executable deterministic Misra–Gries (`mgRun`, `mgRun_error_bound`) and exact `ZMod p`
     Vandermonde `2 * S`-word sparse recovery (`vandermondeSketch_injective_on_sparse`), yielding
     unconditional `‖ẑ - x‖_∞ ≤ ε ‖x‖_2` in `6 * S = O((L/ε)^{2/3})` words for both strict and
     non-strict turnstile streams (`kpw21_theorem26_and_remark27_upper_bound`) and repaired
     strict-turnstile heavy-hitter recall (`kpw21_theorem26_strict_turnstile_hh`).
   - Self-contained Gilbert–Varshamov code (`exists_gv_binary_code` via `10^{10} < 32 * 9^9`) and
     Equality reduction proving `Ω(min(n, L))` space for non-strict turnstile heavy hitters across
     all `0 < ε < 1` (`kpw21_remark27_nonstrict_hh_lb`), paired with
     `LNW14LinearSketchCollapseCore.insertionOnly_vs_turnstile_gap`.
-/

set_option autoImplicit false

namespace PNP.KPW21LRAAndTurnstileBoundsTheorem

open scoped BigOperators Matrix
open PNP.IK10MomentMethodChernoffCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.KPW21CleanProtocolDisjointnessCore
open PNP.KPW21MostlyDisjDirectSumCore
open PNP.KPW21StreamingLowerBoundsCore
open PNP.TurnstileFourierSubgroupCore
open PNP.LNW14LinearSketchCollapseCore

/-! ## Section 6: Repaired 1-Pass 1-Sparse Row-Arrival Low-Rank Approximation (`Theorem 25`) -/

section Theorem25LowRankApprox

/-- Squared Frobenius residual `‖A - A v v^T‖_F^2 = ∑_i cnt(i) - ∑_i cnt(i) * v_i^2` for a
1-sparse row-arrival stream `σ : List (Fin d)` (where each item `i` represents row `e_i^T`) and
unit vector `v : Fin d → ℝ`. -/
def rowArrivalFrobErrSq {d : Nat} (σ : List (Fin d)) (v : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, (insertCount σ i : ℝ)) - ∑ i : Fin d, (insertCount σ i : ℝ) * (v i) ^ 2

/-- Optimal rank-1 squared Frobenius residual `‖A - A_1‖_F^2 = ∑_i cnt(i) - max_i cnt(i)` for a
1-sparse row-arrival stream `σ : List (Fin d)` (`NeZero d`, since `A^T A = diag(cnt)`). -/
def optRank1FrobErrSq {d : Nat} [NeZero d] (σ : List (Fin d)) : ℝ :=
  (∑ i : Fin d, (insertCount σ i : ℝ)) -
    ((Finset.univ.image (fun i : Fin d => insertCount σ i)).max'
      (Finset.Nonempty.image ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩ _) : Nat)

/-- Squared spectral residual `‖(A - A v v^T) u‖_2^2` evaluated on a test vector `u : Fin d → ℝ`
for a 1-sparse row-arrival stream `σ` (`A^T A = diag(cnt)`). Since
`(A - A v v^T) u = A (u - ⟨v, u⟩ v)`, we have `‖(A - A v v^T) u‖_2^2 = ∑_i cnt(i) * (u_i - ⟨v, u⟩ v_i)^2`. -/
def rowArrivalSpecEvalSq {d : Nat} (σ : List (Fin d)) (v u : Fin d → ℝ) : ℝ :=
  let ip : ℝ := ∑ j : Fin d, v j * u j
  ∑ i : Fin d, (insertCount σ i : ℝ) * (u i - ip * v i) ^ 2

/-- **`[KPW21-E6]` Frobenius LRA Counterexample (Refuting Published `KPW '21` L1277):**
At `d = 1296` with `c_0 = 6`, `318` singleton rows (`c_1 = ... = c_{318} = 1`), and `977` zero rows,
the optimal rank-1 Frobenius error is `‖A - A_1‖_F^2 = 318`. The unit vector `v = e_1` has
`v_0 = 0` (zero overlap with the heavy coordinate `0`), yet achieves
`‖A - A v v^T‖_F^2 = 323 < (1 + 2 / 100) * 318`! Thus constant-factor `(1 + 0.02)` Frobenius LRA
does NOT force `v_{i*}^2 = Ω(1)`. -/
theorem kpw21_e6_thm25_l1277_frob_counterexample :
    let d : Nat := 1296
    let cnt : Fin d → Nat := fun i => if i.1 = 0 then 6 else if i.1 ≤ 318 then 1 else 0
    let v : Fin d → ℝ := fun i => if i.1 = 1 then 1 else 0
    let total : ℝ := ∑ i : Fin d, (cnt i : ℝ)
    let optErr : ℝ := total - 6
    let vErr : ℝ := total - ∑ i : Fin d, (cnt i : ℝ) * (v i) ^ 2
    (∑ i : Fin d, (v i) ^ 2 = 1) ∧
    (v ⟨0, by omega⟩ = 0) ∧
    (optErr = 318) ∧ (vErr = 323) ∧
    (vErr < (1 + 2 / 100 : ℝ) * optErr) := by
  intro d cnt v total optErr vErr
  have hv_unit : ∑ i : Fin d, (v i) ^ 2 = 1 := by
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin d)]
    · dsimp only [v]; norm_num
    · intro i _ hne
      have h1 : i.1 ≠ 1 := fun h => hne (Fin.ext h)
      dsimp only [v]; simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hv_cnt : ∑ i : Fin d, (cnt i : ℝ) * (v i) ^ 2 = 1 := by
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin d)]
    · dsimp only [cnt, v]; norm_num
    · intro i _ hne
      have h1 : i.1 ≠ 1 := fun h => hne (Fin.ext h)
      dsimp only [v]; simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have htot : total = 324 := by
    dsimp only [total]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
    have h0 : (cnt ⟨0, by omega⟩ : ℝ) = 6 := by dsimp only [cnt]; norm_num
    rw [h0]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), (cnt i : ℝ) = 318 := by
      have hsub : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), (cnt i : ℝ) =
          ∑ i ∈ (Finset.univ : Finset (Fin d)).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ 318), (1 : ℝ) := by
        rw [Finset.sum_filter]
        have h1 : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), (cnt i : ℝ) =
            ∑ i : Fin d, if 1 ≤ i.1 ∧ i.1 ≤ 318 then (1 : ℝ) else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
          have hz : (if 1 ≤ (0 : Nat) ∧ (0 : Nat) ≤ 318 then (1 : ℝ) else 0) = 0 := by norm_num
          dsimp only; rw [hz, zero_add]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          dsimp only [cnt]; simp only [hne, ↓reduceIte]
          by_cases hle : i.1 ≤ 318
          · have hge : 1 ≤ i.1 := by omega
            simp [hge, hle]
          · simp [hle]
        exact h1
      rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.univ : Finset (Fin d)).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ 318)).card = 318 := by
        have himg : (Finset.univ : Finset (Fin d)).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ 318) =
            Finset.univ.image (fun j : Fin 318 => (⟨j.1 + 1, by omega⟩ : Fin d)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨j, rfl⟩; dsimp; omega
        rw [himg, Finset.card_image_of_injective _
          (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
          Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hcard
    linarith
  refine ⟨hv_unit, by dsimp only [v]; norm_num, ?_, ?_, ?_⟩
  · dsimp only [optErr]; linarith
  · dsimp only [vErr]; linarith
  · dsimp only [optErr, vErr]; linarith

-- Helper: shared 2-stage deterministic NIH protocol from any 1-pass `S`-bit unit-vector LRA
-- algorithm `A` that guarantees `1 / 4 ≤ (v iStar) ^ 2` on the first-half YES stream!
-- Total communication: `3 * m * (S + 4)` bits (zero `O(log d)` overhead: every second-half player
-- reads the `S`-bit state `q` directly off the blackboard, extracts the same `≤ 4`-element heavy
-- set `T = {j | 1 / 4 ≤ v_j^2}`, and writes 4 indicator bits for `T`, checking `≥ 2` occurrences!).
private noncomputable def topFourCand {d : Nat} (v : Fin d → ℝ) : Fin 4 → Option (Fin d) :=
  let L : List (Fin d) := (List.finRange d).filter (fun j => decide ((1 / 4 : ℝ) ≤ (v j) ^ 2))
  fun a => L[a.1]?

private theorem mem_topFourCand_of_unit {d : Nat} {v : Fin d → ℝ}
    (hunit : ∑ i : Fin d, (v i) ^ 2 = 1) {j : Fin d} (hj : (1 / 4 : ℝ) ≤ (v j) ^ 2) :
    ∃ a : Fin 4, topFourCand v a = some j := by
  classical
  let L : List (Fin d) := (List.finRange d).filter (fun i => decide ((1 / 4 : ℝ) ≤ (v i) ^ 2))
  have hnd : L.Nodup := (List.nodup_finRange d).filter _
  have hmem : j ∈ L := by
    dsimp only [L]; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact hj
  -- Bound `L.length ≤ 4` using `∑_{i ∈ L} (v i)^2 ≤ 1`.
  have hlen : L.length ≤ 4 := by
    have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
    have hsum_le : (L.toFinset.card : ℝ) * (1 / 4 : ℝ) ≤ 1 := by
      calc (L.toFinset.card : ℝ) * (1 / 4 : ℝ)
          = ∑ _i ∈ L.toFinset, (1 / 4 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ L.toFinset, (v i) ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiL : i ∈ L := List.mem_toFinset.mp hi
              dsimp only [L] at hiL
              exact of_decide_eq_true (List.mem_filter.mp hiL).2
        _ ≤ ∑ i : Fin d, (v i) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        _ = 1 := hunit
    rw [hcard] at hsum_le
    have : (L.length : ℝ) ≤ 4 := by linarith
    exact_mod_cast this
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
  refine ⟨⟨idx, by omega⟩, ?_⟩
  dsimp only [topFourCand, L]
  rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]

-- Shared deterministic `Ω(d / m)` lower bound from any 1-pass `S`-bit algorithm `A` whose decoded
-- unit vector `v` on the first `3 * m` players' stream satisfies `1 / 4 ≤ (v iStar)^2` whenever
-- `iStar` has count `≥ m` and all other coordinates have count `≤ 1`.
private theorem lra_half_stream_lb {d m S : Nat} (hm : 2 ≤ m)
    (A : DetMultiPassStreamAlgo (Fin d) (Fin d → ℝ) S)
    (hunit : ∀ σ : List (Fin d), ∑ i : Fin d, (A.eval 1 σ i) ^ 2 = 1)
    (hheavy : ∀ (σ : List (Fin d)) (iStar : Fin d),
      m ≤ insertCount σ iStar → (∀ j : Fin d, j ≠ iStar → insertCount σ j ≤ 1) →
      (1 / 4 : ℝ) ≤ (A.eval 1 σ iStar) ^ 2) :
    (d : ℝ) / (216 * (m : ℝ)) - 4 ≤ (S : ℝ) := by
  classical
  have : NeZero (6 * m) := ⟨by omega⟩
  -- Build a deterministic `3 * m * S + 3 * m * 4`-bit protocol for `MostlyDISJ_{d, 4 * m, 6 * m}`:
  -- Phase 1 (`0 .. 3*m*S - 1`): players `0 .. 3*m - 1` run `A` sequentially (`S` bits each).
  -- Phase 2 (`3*m*S .. 3*m*S + 12*m - 1`): each player `3*m + q` (`q < 3*m`) reads the final
  -- Phase-1 state `qMid`, computes `T = topFourCand (A.decode qMid)`, and emits 4 bits indicating
  -- whether each `t ∈ T` is in their input vector `x (3*m + q)`.
  -- Output: `true` iff some slot `a : Fin 4` has `≥ 2` `true` bits among the `3*m` Phase-2 players!
  let C1 : Nat := 3 * m * S
  let C2 : Nat := 3 * m * 4
  let ownerFn : Fin (C1 + C2) → Fin (6 * m) := fun t =>
    if h1 : t.1 < C1 then
      if hS : 0 < S then ⟨t.1 / S, by
        have hlt : t.1 / S < 3 * m :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h1 (mul_comm _ _))
        omega⟩
      else ⟨0, by omega⟩
    else
      ⟨3 * m + (t.1 - C1) / 4, by
        have hlt : (t.1 - C1) / 4 < 3 * m :=
          Nat.div_lt_of_lt_mul (by
            have ht := t.isLt; dsimp only [C1, C2] at ht h1 ⊢; omega)
        omega⟩
  let proto : PubCoinProtocol (6 * m) (Fin d → Bool) :=
    { C := C1 + C2
      PubCoin := PUnit
      pubDist := diracProbDist PUnit.unit
      PrivCoin := fun _ => PUnit
      coinDist := fun _ => diracProbDist PUnit.unit
      owner := ownerFn
      step := fun _ t a _ prev =>
        if h1 : t.1 < C1 then
          if hS : 0 < S then
            let slot : Nat := t.1 / S
            let bit : Fin S := ⟨t.1 % S, Nat.mod_lt t.1 hS⟩
            let prevState : Fin S → Bool :=
              if h0 : slot = 0 then A.init
              else fun j : Fin S => prev ⟨(slot - 1) * S + j.1, by
                have hdiv := Nat.div_add_mod t.1 S
                have hs1 : 1 ≤ slot := Nat.pos_of_ne_zero h0
                have hmul : (slot - 1) * S + S = S * (t.1 / S) := by
                  rw [← Nat.add_one_mul, Nat.sub_add_cancel hs1, mul_comm]
                have hj := j.isLt; omega⟩
            A.runPass prevState (activeItems le_rfl a) bit
          else false
        else
          let qMid : Fin S → Bool := fun j : Fin S =>
            prev ⟨(3 * m - 1) * S + j.1, by
              have h3m : 1 ≤ 3 * m := by omega
              have hmul : (3 * m - 1) * S + S = 3 * m * S := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel h3m]
              have hj := j.isLt; dsimp only [C1] at h1 ⊢; omega⟩
          let candIdx : Fin 4 := ⟨(t.1 - C1) % 4, Nat.mod_lt _ (by omega)⟩
          match topFourCand (A.decode qMid) candIdx with
          | none => false
          | some idx => a idx
      out := fun _ τ =>
        diracProbDist (decide (∃ a : Fin 4,
          2 ≤ (Finset.univ.filter fun q : Fin (3 * m) =>
            τ ⟨C1 + q.1 * 4 + a.1, by
              have hq := q.isLt; have ha := a.isLt; dsimp only [C1, C2]; omega⟩ = true).card)) }
  -- Prove `proto` solves `MostlyDISJ_{d, 4 * m, 6 * m}` deterministically (`δ = 0`).
  have hsol : SolvesPromise proto (mostlyDisjValid d (4 * m) (6 * m))
      (mostlyDisjFn d (4 * m) (6 * m)) 0 := by
    intro x hx
    let priv0 : ∀ i : Fin (6 * m), (proto.fixPub PUnit.unit).prot.PrivCoin i :=
      fun _ => PUnit.unit
    let τ0 : Fin (C1 + C2) → Bool := (proto.fixPub PUnit.unit).prot.evalRun x priv0
    -- Define the exact first-half stream `σ₁` from players `0 .. 3*m - 1`.
    let halfState : Nat → (Fin S → Bool) := fun s =>
      Nat.rec A.init (fun p q =>
        if hp : p < 6 * m then A.runPass q (activeItems le_rfl (x ⟨p, hp⟩)) else q) s
    -- Phase 1 invariant: for `t < C1`, `τ0 t = halfState (t / S + 1) (t % S)`.
    have hph1 : ∀ (n : Nat) (hn : n ≤ C1) (t : Fin n),
        (proto.fixPub PUnit.unit).prot.evalPrefix x priv0 n (hn.trans (Nat.le_add_right C1 C2)) t =
          halfState (t.1 / S + 1) ⟨t.1 % S, Nat.mod_lt t.1 (by
            by_contra h0; push Not at h0
            have hS0 : S = 0 := Nat.eq_zero_of_le_zero h0
            have hC0 : C1 = 0 := by dsimp only [C1]; rw [hS0, mul_zero]
            have ht := t.isLt; omega)⟩ := by
      intro n
      induction n with
      | zero => intro _ t; exact Fin.elim0 t
      | succ n ih =>
          intro hn t
          have hS : 0 < S := by
            by_contra h0; push Not at h0
            have hS0 : S = 0 := Nat.eq_zero_of_le_zero h0
            have hC0 : C1 = 0 := by dsimp only [C1]; rw [hS0, mul_zero]
            omega
          induction t using Fin.lastCases with
          | cast t =>
              dsimp only [PrivCoinProtocol.evalPrefix]
              rw [Fin.snoc_castSucc]
              exact ih (Nat.le_of_succ_le hn) t
          | last =>
              dsimp only [PrivCoinProtocol.evalPrefix]
              rw [Fin.snoc_last]
              simp only [Fin.val_last]
              have hn_lt : n < C1 := hn
              dsimp only [proto, PubCoinProtocol.fixPub, ownerFn]
              simp only [hn_lt, hS, ↓reduceDIte]
              have hslot_lt : n / S < 3 * m :=
                Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hn_lt (mul_comm _ _))
              have hslot_6m : n / S < 6 * m := by omega
              have hprev_eq : (if h0 : n / S = 0 then A.init
                  else fun j : Fin S =>
                    (proto.fixPub PUnit.unit).prot.evalPrefix x priv0 n
                      ((Nat.le_of_succ_le hn).trans (Nat.le_add_right C1 C2))
                      ⟨(n / S - 1) * S + j.1, by
                        have hdiv := Nat.div_add_mod n S
                        have hs1 : 1 ≤ n / S := Nat.pos_of_ne_zero h0
                        have hmul : (n / S - 1) * S + S = S * (n / S) := by
                          rw [← Nat.add_one_mul, Nat.sub_add_cancel hs1, mul_comm]
                        have hj := j.isLt; omega⟩) = halfState (n / S) := by
                by_cases h0 : n / S = 0
                · simp only [h0, ↓reduceDIte]; rfl
                · simp only [h0, ↓reduceDIte]
                  funext j
                  have hlt : (n / S - 1) * S + j.1 < n := by
                    have hdiv := Nat.div_add_mod n S
                    have hs1 : 1 ≤ n / S := Nat.pos_of_ne_zero h0
                    have hmul : (n / S - 1) * S + S = S * (n / S) := by
                      rw [← Nat.add_one_mul, Nat.sub_add_cancel hs1, mul_comm]
                    have hj := j.isLt; omega
                  have hih := ih (Nat.le_of_succ_le hn) ⟨(n / S - 1) * S + j.1, hlt⟩
                  rw [hih]
                  have hq : ((n / S - 1) * S + j.1) / S = n / S - 1 := by
                    rw [mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt j.isLt, add_zero]
                  have hr : ((n / S - 1) * S + j.1) % S = j.1 := by
                    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
                  have hs1 : 1 ≤ n / S := Nat.pos_of_ne_zero h0
                  have hslot_eq : ((n / S - 1) * S + j.1) / S + 1 = n / S := by omega
                  have hfin : ∀ (a : Nat) (b : Fin S), a = n / S → b = j →
                      halfState a b = halfState (n / S) j := by rintro _ _ rfl rfl; rfl
                  exact hfin _ _ hslot_eq (Fin.ext hr)
              change A.runPass
                  (if h0 : n / S = 0 then A.init
                   else fun j : Fin S =>
                     (proto.fixPub PUnit.unit).prot.evalPrefix x priv0 n
                       ((Nat.le_of_succ_le hn).trans (Nat.le_add_right C1 C2))
                       ⟨(n / S - 1) * S + j.1, _⟩)
                  (activeItems le_rfl (x ⟨n / S, hslot_6m⟩)) ⟨n % S, Nat.mod_lt n hS⟩ =
                halfState (n / S + 1) ⟨n % S, Nat.mod_lt n hS⟩
              rw [hprev_eq]
              dsimp only [halfState]; simp [hslot_6m]
    -- Identify `halfState (3 * m)` with `A.runPasses 1 σ₁` where `σ₁` is the first-half stream.
    let σ₁ : List (Fin d) :=
      (List.finRange (3 * m)).flatMap (fun p => activeItems le_rfl (x ⟨p.1, by omega⟩))
    have hhalf_eq : halfState (3 * m) = A.runPasses 1 σ₁ := by
      have hrec : ∀ (s : Nat) (hs : s ≤ 3 * m),
          halfState s = A.runPass A.init
            (((List.finRange (3 * m)).take s).flatMap
              (fun p => activeItems le_rfl (x ⟨p.1, by omega⟩))) := by
        intro s; induction s with
        | zero => intro _; simp [halfState, DetMultiPassStreamAlgo.runPass]
        | succ s ih =>
            intro hs
            have hs' : s < 3 * m := Nat.lt_of_succ_le hs
            have h6m : s < 6 * m := by omega
            have hstep : halfState (s + 1) = A.runPass (halfState s) (activeItems le_rfl (x ⟨s, h6m⟩)) := by
              dsimp only [halfState]; simp [h6m]
            rw [hstep, ih (Nat.le_of_succ_le hs)]
            have htk : (List.finRange (3 * m)).take (s + 1) =
                (List.finRange (3 * m)).take s ++ [⟨s, hs'⟩] := by
              rw [List.take_succ_eq_append_getElem (by simp [hs'])]
              simp [List.getElem_finRange]
            rw [htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              A.runPass_append]
      have htk : (List.finRange (3 * m)).take (3 * m) = List.finRange (3 * m) :=
        List.take_of_length_le (by simp)
      have h := hrec (3 * m) le_rfl
      rw [htk] at h
      exact h
    -- Phase 2 bits: for `q : Fin (3 * m)` and `a : Fin 4`, `τ0 (C1 + q * 4 + a)` equals
    -- `match topFourCand (A.eval 1 σ₁) a with | none => false | some idx => x (3*m + q) idx`.
    have hph2 : ∀ (q : Fin (3 * m)) (a : Fin 4),
        τ0 ⟨C1 + q.1 * 4 + a.1, by have := q.isLt; have := a.isLt; dsimp only [C1, C2]; omega⟩ =
          match topFourCand (A.eval 1 σ₁) a with
          | none => false
          | some idx => x ⟨3 * m + q.1, by omega⟩ idx := by
      intro q a
      let pos : Nat := C1 + q.1 * 4 + a.1
      have hpos_lt : pos < C1 + C2 := by have := q.isLt; have := a.isLt; dsimp only [pos, C1, C2]; omega
      have hrun := ((proto.fixPub PUnit.unit).prot.evalRun_eq_iff x priv0 τ0).mp rfl
      have hstep := hrun (ownerFn ⟨pos, hpos_lt⟩) ⟨pos, hpos_lt⟩ rfl
      refine hstep.trans ?_
      dsimp only [proto, PubCoinProtocol.fixPub, ownerFn]
      have hnot1 : ¬(pos < C1) := by dsimp only [pos]; omega
      simp only [hnot1, ↓reduceDIte]
      have hq_div : (pos - C1) / 4 = q.1 := by
        dsimp only [pos]
        have hsub : C1 + q.1 * 4 + a.1 - C1 = q.1 * 4 + a.1 := by omega
        rw [hsub, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, add_zero]
      have ha_mod : (pos - C1) % 4 = a.1 := by
        dsimp only [pos]
        have hsub : C1 + q.1 * 4 + a.1 - C1 = q.1 * 4 + a.1 := by omega
        rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
      have hqMid_eq : (fun j : Fin S =>
          τ0 ⟨(3 * m - 1) * S + j.1, by
            have h3m : 1 ≤ 3 * m := by omega
            have hmul : (3 * m - 1) * S + S = 3 * m * S := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel h3m]
            have hj := j.isLt; dsimp only [C1]; omega⟩) = A.runPasses 1 σ₁ := by
        funext j
        have hS : 0 < S := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        have hidx_lt : (3 * m - 1) * S + j.1 < C1 := by
          have h3m : 1 ≤ 3 * m := by omega
          have hmul : (3 * m - 1) * S + S = 3 * m * S := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel h3m]
          have hj := j.isLt; dsimp only [C1]; omega
        -- `evalRun` agrees with `evalPrefix` at `C1`.
        have hpre_eq : ∀ (M : Nat) (hM : M ≤ C1 + C2) (hCM : C1 ≤ M) (t : Fin C1),
            (proto.fixPub PUnit.unit).prot.evalPrefix x priv0 M hM ⟨t.1, Nat.lt_of_lt_of_le t.isLt hCM⟩ =
              (proto.fixPub PUnit.unit).prot.evalPrefix x priv0 C1 (Nat.le_add_right C1 C2) t := by
          intro M; induction M with
          | zero => intro _ hCM t; omega
          | succ M ih =>
              intro hM hCM t
              by_cases heq : C1 = M + 1
              · have hfn : ∀ (k : Nat) (hk1 : k ≤ C1 + C2) (hk2 : C1 ≤ k), k = C1 →
                    (proto.fixPub PUnit.unit).prot.evalPrefix x priv0 k hk1
                      ⟨t.1, Nat.lt_of_lt_of_le t.isLt hk2⟩ =
                    (proto.fixPub PUnit.unit).prot.evalPrefix x priv0 C1
                      (Nat.le_add_right C1 C2) t := by rintro _ _ _ rfl; rfl
                exact hfn (M + 1) hM hCM heq.symm
              · have hle : C1 ≤ M := by omega
                have hlt : t.1 < M := Nat.lt_of_lt_of_le t.isLt hle
                dsimp only [PrivCoinProtocol.evalPrefix]
                have hcast : (⟨t.1, Nat.lt_of_lt_of_le t.isLt hCM⟩ : Fin (M + 1)) =
                    (⟨t.1, hlt⟩ : Fin M).castSucc := rfl
                rw [hcast, Fin.snoc_castSucc]
                exact ih (Nat.le_of_succ_le hM) hle t
        have h1 := hpre_eq (C1 + C2) le_rfl (Nat.le_add_right C1 C2) ⟨(3 * m - 1) * S + j.1, hidx_lt⟩
        change (proto.fixPub PUnit.unit).prot.evalPrefix x priv0 (C1 + C2) le_rfl
            ⟨(3 * m - 1) * S + j.1, _⟩ = _
        rw [h1, hph1 C1 le_rfl ⟨(3 * m - 1) * S + j.1, hidx_lt⟩, ← hhalf_eq]
        have hq' : ((3 * m - 1) * S + j.1) / S = 3 * m - 1 := by
          rw [mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt j.isLt, add_zero]
        have hr' : ((3 * m - 1) * S + j.1) % S = j.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hu_eq : ((3 * m - 1) * S + j.1) / S + 1 = 3 * m := by omega
        have hfin : ∀ (u : Nat) (b : Fin S), u = 3 * m → b = j →
            halfState u b = halfState (3 * m) j := by rintro _ _ rfl rfl; rfl
        exact hfin _ _ hu_eq (Fin.ext hr')
      have ha_fin : (⟨(pos - C1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = a := Fin.ext ha_mod
      have hq_fin : (⟨3 * m + (pos - C1) / 4, by omega⟩ : Fin (6 * m)) =
          ⟨3 * m + q.1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hqMid_eq, ha_fin, hq_fin]; rfl
    -- Exact count of `j : Fin d` in `σ₁` equals number of players `p < 3 * m` with `x p j = true`.
    have hcnt_σ₁ : ∀ j : Fin d, insertCount σ₁ j =
        (Finset.univ.filter fun p : Fin (3 * m) => x ⟨p.1, by omega⟩ j = true).card := by
      intro j; dsimp only [σ₁]
      have hflat : ∀ L : List (Fin (3 * m)),
          insertCount (L.flatMap (fun p => activeItems le_rfl (x ⟨p.1, by omega⟩))) j =
            (L.map (fun p => insertCount (activeItems le_rfl (x ⟨p.1, by omega⟩)) j)).sum := by
        intro L; induction L with
        | nil => rfl
        | cons a as ih => simp [List.flatMap_cons, insertCount_append, ih]
      rw [hflat, ← Fin.sum_univ_def, Finset.card_filter]
      refine Finset.sum_congr rfl fun p _ => by rw [insertCount_activeItems]; simp [j.isLt]
    -- Show the deterministic output bit `outBit` equals `mostlyDisjFn d (4 * m) (6 * m) x`.
    have hout_eq : decide (∃ a : Fin 4,
        2 ≤ (Finset.univ.filter fun q : Fin (3 * m) =>
          τ0 ⟨C1 + q.1 * 4 + a.1, by have := q.isLt; have := a.isLt; dsimp only [C1, C2]; omega⟩ = true).card) =
        mostlyDisjFn d (4 * m) (6 * m) x := by
      -- Count total occurrences of any `j` split across first half `p < 3m` and second half `q < 3m`.
      have hsplit_cnt : ∀ j : Fin d,
          (Finset.univ.filter fun p : Fin (6 * m) => x p j = true).card =
            (Finset.univ.filter fun p : Fin (3 * m) => x ⟨p.1, by omega⟩ j = true).card +
            (Finset.univ.filter fun q : Fin (3 * m) => x ⟨3 * m + q.1, by omega⟩ j = true).card := by
        intro j
        rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
        let e : Fin (6 * m) ≃ Fin (3 * m) ⊕ Fin (3 * m) :=
          { toFun := fun p => if h : p.1 < 3 * m then Sum.inl ⟨p.1, h⟩ else Sum.inr ⟨p.1 - 3 * m, by omega⟩
            invFun := fun s => match s with
              | Sum.inl p => ⟨p.1, by omega⟩
              | Sum.inr q => ⟨3 * m + q.1, by omega⟩
            left_inv := fun p => by
              dsimp only; split_ifs with h
              · rfl
              · exact Fin.ext (by dsimp; omega)
            right_inv := fun s => by
              cases s with
              | inl p => simp [p.isLt]
              | inr q =>
                  have hnot : ¬(3 * m + q.1 < 3 * m) := by omega
                  simp only [hnot, ↓reduceDIte]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
        have heq_sum := Fintype.sum_equiv e
          (fun p : Fin (6 * m) => if x p j = true then (1 : Nat) else 0)
          (fun s => match s with
            | Sum.inl p => if x ⟨p.1, by omega⟩ j = true then (1 : Nat) else 0
            | Sum.inr q => if x ⟨3 * m + q.1, by omega⟩ j = true then (1 : Nat) else 0)
          (fun p => by
            by_cases h : p.1 < 3 * m
            · have he : e p = Sum.inl ⟨p.1, h⟩ := by dsimp only [e]; simp [h]
              rw [he]
            · have he : e p = Sum.inr ⟨p.1 - 3 * m, by omega⟩ := by dsimp only [e]; simp [h]
              rw [he]
              have hpe : (⟨3 * m + (p.1 - 3 * m), by omega⟩ : Fin (6 * m)) = p :=
                Fin.ext (by dsimp; omega)
              dsimp only
              rw [hpe])
        rw [heq_sum, Fintype.sum_sum_type]
      rcases hx with hno | ⟨jStar, hj_cnt, hj_other⟩
      · -- NO case: every `j` occurs `≤ 1` time overall, hence `≤ 1` time in second half (`< 2`).
        have hfn : mostlyDisjFn d (4 * m) (6 * m) x = false := by
          unfold mostlyDisjFn; simp only [decide_eq_false_iff_not]; push Not
          intro j; have := hno j; omega
        rw [hfn, decide_eq_false_iff_not]; push Not
        intro a
        cases hcand : topFourCand (A.eval 1 σ₁) a with
        | none =>
            have hemp : (Finset.univ.filter fun q : Fin (3 * m) =>
                τ0 ⟨C1 + q.1 * 4 + a.1, by have := q.isLt; have := a.isLt; dsimp only [C1, C2]; omega⟩ = true) = ∅ := by
              ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              rw [hph2 q a, hcand]; simp
            rw [hemp]; simp
        | some idx =>
            have hle1 : (Finset.univ.filter fun q : Fin (3 * m) =>
                x ⟨3 * m + q.1, by omega⟩ idx = true).card ≤ 1 := by
              have hs := hsplit_cnt idx; have hn := hno idx; unfold boolWeight at hn; dsimp only at hn; omega
            have hfeq : (Finset.univ.filter fun q : Fin (3 * m) =>
                τ0 ⟨C1 + q.1 * 4 + a.1, by have := q.isLt; have := a.isLt; dsimp only [C1, C2]; omega⟩ = true) =
                (Finset.univ.filter fun q : Fin (3 * m) => x ⟨3 * m + q.1, by omega⟩ idx = true) := by
              ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hph2 q a, hcand]
            rw [hfeq]; omega
      · -- YES case: `jStar` occurs `≥ m` times in `σ₁` AND `≥ m ≥ 2` times in the second half!
        have hfn : mostlyDisjFn d (4 * m) (6 * m) x = true := by
          unfold mostlyDisjFn; simp only [decide_eq_true_eq]; exact ⟨jStar, by omega⟩
        rw [hfn, decide_eq_true_eq]
        have hcnt1_le : (Finset.univ.filter fun p : Fin (3 * m) => x ⟨p.1, by omega⟩ jStar = true).card ≤ 3 * m :=
          (Finset.card_le_univ _).trans (by simp)
        have hcnt2_le :
            (Finset.univ.filter fun q : Fin (3 * m) => x ⟨3 * m + q.1, by omega⟩ jStar = true).card ≤
              3 * m :=
          (Finset.card_le_univ _).trans (by simp)
        have hs := hsplit_cnt jStar
        unfold boolWeight at hj_cnt; dsimp only at hj_cnt
        have hcnt1_ge : m ≤ insertCount σ₁ jStar := by rw [hcnt_σ₁]; omega
        have hcnt2_ge :
            m ≤ (Finset.univ.filter fun q : Fin (3 * m) =>
              x ⟨3 * m + q.1, by omega⟩ jStar = true).card := by
          omega
        have hother1 : ∀ j : Fin d, j ≠ jStar → insertCount σ₁ j ≤ 1 := fun j hne => by
          rw [hcnt_σ₁]; have hs' := hsplit_cnt j; have ho := hj_other j hne
          unfold boolWeight at ho; dsimp only at ho; omega
        have hhv := hheavy σ₁ jStar hcnt1_ge hother1
        obtain ⟨aStar, haStar⟩ := mem_topFourCand_of_unit (hunit σ₁) hhv
        refine ⟨aStar, ?_⟩
        have hfeq : (Finset.univ.filter fun q : Fin (3 * m) =>
            τ0 ⟨C1 + q.1 * 4 + aStar.1, by have := q.isLt; have := aStar.isLt; dsimp only [C1, C2]; omega⟩ = true) =
            (Finset.univ.filter fun q : Fin (3 * m) => x ⟨3 * m + q.1, by omega⟩ jStar = true) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hph2 q aStar, haStar]
        rw [hfeq]; omega
    -- Since `proto` is deterministic (`PubCoin = PUnit`, `PrivCoin = PUnit`), `evalOutDist` is Dirac on `outBit`.
    have hev1 : probEvent (evalOutDist proto x) (fun b => b = mostlyDisjFn d (4 * m) (6 * m) x) = 1 := by
      unfold probEvent evalOutDist fullTranscriptDist bindProbDist jointProbDist
      dsimp only
      rw [Finset.sum_eq_single (mostlyDisjFn d (4 * m) (6 * m) x)]
      · simp only [↓reduceIte, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single PUnit.unit]
        · have htr_d : ∀ τ : Fin (C1 + C2) → Bool,
              ((proto.fixPub PUnit.unit).prot.transcriptDist x).p τ = if τ = τ0 then 1 else 0 := by
            intro τ
            unfold PrivCoinProtocol.transcriptDist mapProbDist; dsimp only
            rw [Finset.sum_eq_single priv0]
            · have hpi1 : (piProbDist (proto.fixPub PUnit.unit).prot.PrivCoin
                  (proto.fixPub PUnit.unit).prot.coinDist).p priv0 = 1 := by
                unfold piProbDist; dsimp only [proto, PubCoinProtocol.fixPub, diracProbDist]
                exact Finset.prod_eq_one fun _ _ => by simp [priv0]
              rw [hpi1]
              change (if τ0 = τ then (1 : ℝ) else 0) = if τ = τ0 then 1 else 0
              by_cases h : τ = τ0 <;> simp [h, eq_comm]
            · intro priv _ hne
              exact absurd (funext fun i => by cases (priv i : PUnit); rfl) hne
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [Finset.sum_eq_single τ0]
          · rw [htr_d τ0]; simp only [↓reduceIte, mul_one]
            dsimp only [proto, diracProbDist]; simp [hout_eq]
          · intro τ _ hne; rw [htr_d τ]; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro u _ hne; exact absurd (Subsingleton.elim u PUnit.unit) hne
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro b _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    linarith
  -- Apply `kpw21_theorem1_deterministic_lb` to `proto` (`c = 4m / 6m = 2/3`, `(1 - c)^2 / 8 = 1 / 72`).
  have hlb := kpw21_theorem1_deterministic_lb (by omega : 2 ≤ 4 * m) (by omega : 4 * m < 6 * m) proto hsol
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1c : (1 - ((4 * m : Nat) : ℝ) / ((6 * m : Nat) : ℝ)) ^ 2 / 8 = 1 / 72 := by
    push_cast; field_simp [hm_pos.ne']; ring
  rw [h1c] at hlb
  have hC : (proto.C : ℝ) = 3 * (m : ℝ) * ((S : ℝ) + 4) := by
    dsimp only [proto, C1, C2]; push_cast; ring
  rw [hC] at hlb
  have hdiv : (d : ℝ) / (216 * (m : ℝ)) ≤ (S : ℝ) + 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **`Theorem 25a` (Repaired 1-Pass Deterministic Frobenius Rank-1 LRA Lower Bound, `ε = O(1 / √d)`):**
For every `d ≥ 4`, `m = Nat.sqrt d ≥ 2`, and `0 < ε ≤ (m - 1) / (2 * d)`, every 1-pass deterministic
`S`-bit streaming algorithm over 1-sparse rows `e_i^T ∈ ℝ^d` outputting a unit vector `v` with
`‖A - A v v^T‖_F^2 ≤ (1 + ε) * ‖A - A_1‖_F^2` satisfies `√d / 216 - 4 ≤ S` (hence `S = Ω(√d)`). -/
theorem kpw21_theorem25a_frob_lra_lb {d S : Nat} [NeZero d] {ε : ℝ}
    (hd : 4 ≤ d) (hε_hi : ε * (d : ℝ) ≤ ((Nat.sqrt d : ℝ) - 1) / 2)
    (A : DetMultiPassStreamAlgo (Fin d) (Fin d → ℝ) S)
    (hunit : ∀ σ : List (Fin d), ∑ i : Fin d, (A.eval 1 σ i) ^ 2 = 1)
    (hfrob : ∀ σ : List (Fin d),
      rowArrivalFrobErrSq σ (A.eval 1 σ) ≤ (1 + ε) * optRank1FrobErrSq σ) :
    Real.sqrt (d : ℝ) / 216 - 4 ≤ (S : ℝ) := by
  set m : Nat := Nat.sqrt d
  have hm2 : 2 ≤ m := by
    have : 2 * 2 ≤ d := by omega
    exact Nat.le_sqrt.mpr this
  have hheavy : ∀ (σ : List (Fin d)) (iStar : Fin d),
      m ≤ insertCount σ iStar → (∀ j : Fin d, j ≠ iStar → insertCount σ j ≤ 1) →
      (1 / 4 : ℝ) ≤ (A.eval 1 σ iStar) ^ 2 := by
    intro σ iStar hcnt_hi hother
    set v := A.eval 1 σ
    have hv_u := hunit σ
    have hfr := hfrob σ
    -- The maximum coordinate count is `insertCount σ iStar`, so `optRank1FrobErrSq σ ≤ d`.
    have hmax_eq : (Finset.univ.image (fun i : Fin d => insertCount σ i)).max'
        (Finset.Nonempty.image ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩ _) = insertCount σ iStar := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun c hc => ?_
        rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
        by_cases hj : j = iStar
        · subst hj; exact le_rfl
        · have := hother j hj; omega
      · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨iStar, Finset.mem_univ _, rfl⟩)
    have hopt_le_d : optRank1FrobErrSq σ ≤ (d : ℝ) := by
      unfold optRank1FrobErrSq
      rw [hmax_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ iStar)]
      have hrest : ∑ j ∈ Finset.univ.erase iStar, (insertCount σ j : ℝ) ≤ (d : ℝ) := by
        calc ∑ j ∈ Finset.univ.erase iStar, (insertCount σ j : ℝ)
            ≤ ∑ _j ∈ Finset.univ.erase iStar, (1 : ℝ) :=
                Finset.sum_le_sum fun j hj => by exact_mod_cast hother j (Finset.mem_erase.mp hj).1
          _ ≤ ∑ _j : Fin d, (1 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => zero_le_one
          _ = (d : ℝ) := by simp
      linarith
    have hopt_nn : 0 ≤ optRank1FrobErrSq σ := by
      unfold optRank1FrobErrSq
      rw [hmax_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ iStar)]
      have : 0 ≤ ∑ j ∈ Finset.univ.erase iStar, (insertCount σ j : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    -- Upper-bound `∑ i, cnt(i) * v_i^2 ≤ cnt(i*) * v_{i*}^2 + (1 - v_{i*}^2)`.
    have hsum_v : ∑ i : Fin d, (insertCount σ i : ℝ) * (v i) ^ 2 ≤
        (insertCount σ iStar : ℝ) * (v iStar) ^ 2 + (1 - (v iStar) ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iStar)]
      have hrest_v : ∑ j ∈ Finset.univ.erase iStar, (insertCount σ j : ℝ) * (v j) ^ 2 ≤
          1 - (v iStar) ^ 2 := by
        calc ∑ j ∈ Finset.univ.erase iStar, (insertCount σ j : ℝ) * (v j) ^ 2
            ≤ ∑ j ∈ Finset.univ.erase iStar, 1 * (v j) ^ 2 :=
                Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
                  (by exact_mod_cast hother j (Finset.mem_erase.mp hj).1) (sq_nonneg _)
          _ = ∑ j ∈ Finset.univ.erase iStar, (v j) ^ 2 := by simp
          _ = 1 - (v iStar) ^ 2 := by
                have := Finset.add_sum_erase Finset.univ (fun j : Fin d => (v j) ^ 2)
                  (Finset.mem_univ iStar)
                linarith
      linarith
    -- Deduce `(cnt(i*) - 1) * (1 - v_{i*}^2) ≤ ε * optErr ≤ ε * d ≤ (m - 1) / 2`.
    have hdiff : ((insertCount σ iStar : ℝ) - 1) * (1 - (v iStar) ^ 2) ≤
        ε * optRank1FrobErrSq σ := by
      unfold rowArrivalFrobErrSq optRank1FrobErrSq at hfr
      rw [hmax_eq] at hfr
      unfold optRank1FrobErrSq
      rw [hmax_eq]
      linarith [hsum_v, hfr]
    have hεopt : ε * optRank1FrobErrSq σ ≤ ((m : ℝ) - 1) / 2 := by
      by_cases hε0 : 0 ≤ ε
      · exact (mul_le_mul_of_nonneg_left hopt_le_d hε0).trans hε_hi
      · have hneg : ε * optRank1FrobErrSq σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hε0) hopt_nn
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        linarith
    have hcm : (m : ℝ) ≤ (insertCount σ iStar : ℝ) := by exact_mod_cast hcnt_hi
    have hm_gt1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hv_le1 : (v iStar) ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ iStar)
      linarith
    nlinarith
  have hlb := lra_half_stream_lb hm2 A hunit hheavy
  -- Compare `d / (216 * m) ≥ √d / 216` since `m = Nat.sqrt d ≤ √d`.
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_le_sq : (m : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have hsq : m * m ≤ d := Nat.sqrt_le d
    have hsqr : (m : ℝ) ^ 2 ≤ (d : ℝ) := by rw [sq]; exact_mod_cast hsq
    calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq hm_pos.le).symm
      _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hsqr
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hcmp : Real.sqrt (d : ℝ) / 216 ≤ (d : ℝ) / (216 * (m : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hm_le_sq (by positivity : 0 ≤ Real.sqrt (d : ℝ) * 216)
    have hss : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    nlinarith
  linarith

/-- **`Theorem 25b` (Repaired 1-Pass Deterministic Constant-Factor Spectral Rank-1 LRA Lower Bound):**
For every `d ≥ 4`, `m = Nat.sqrt d ≥ 2`, and ANY spectral approximation factor `C ≥ 1` satisfying
`4 * C ^ 2 < m` (in particular any constant `C`, e.g. `C = 2` for `d ≥ 289`, or any `C = o(d^{1/4})`),
every 1-pass deterministic `S`-bit streaming algorithm over 1-sparse rows `e_i^T ∈ ℝ^d` outputting
a unit vector `v` with `‖(A - A v v^T) u‖_2^2 ≤ C^2 * ‖A - A_1‖_2^2 * ‖u‖_2^2` satisfies
`√d / 216 - 4 ≤ S` (`Ω(√d)` bits). -/
theorem kpw21_theorem25b_spectral_lra_lb {d S : Nat} {C : ℝ}
    (hd : 4 ≤ d) (_hC_pos : 0 < C) (h4C2 : 4 * C ^ 2 < (Nat.sqrt d : ℝ))
    (A : DetMultiPassStreamAlgo (Fin d) (Fin d → ℝ) S)
    (hunit : ∀ σ : List (Fin d), ∑ i : Fin d, (A.eval 1 σ i) ^ 2 = 1)
    (hspec : ∀ (σ : List (Fin d)) (vOpt : Fin d → ℝ),
      (∑ i : Fin d, (vOpt i) ^ 2 = 1) →
      ∀ (B : ℝ), (∀ u : Fin d → ℝ, rowArrivalSpecEvalSq σ vOpt u ≤ B * ∑ i : Fin d, (u i) ^ 2) →
      ∀ u : Fin d → ℝ, rowArrivalSpecEvalSq σ (A.eval 1 σ) u ≤ C ^ 2 * B * ∑ i : Fin d, (u i) ^ 2) :
    Real.sqrt (d : ℝ) / 216 - 4 ≤ (S : ℝ) := by
  set m : Nat := Nat.sqrt d
  have hm2 : 2 ≤ m := Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ d)
  have hheavy : ∀ (σ : List (Fin d)) (iStar : Fin d),
      m ≤ insertCount σ iStar → (∀ j : Fin d, j ≠ iStar → insertCount σ j ≤ 1) →
      (1 / 4 : ℝ) ≤ (A.eval 1 σ iStar) ^ 2 := by
    intro σ iStar hcnt_hi hother
    let eI : Fin d → ℝ := fun j => if j = iStar then 1 else 0
    have heI_unit : ∑ i : Fin d, (eI i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single iStar]
      · dsimp only [eI]; norm_num
      · intro j _ hne; dsimp only [eI]; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    -- Best rank-1 projection `eI` achieves spectral norm squared `≤ 1` on `σ`.
    have hopt_spec : ∀ u : Fin d → ℝ, rowArrivalSpecEvalSq σ eI u ≤ 1 * ∑ i : Fin d, (u i) ^ 2 := by
      intro u
      unfold rowArrivalSpecEvalSq
      have hip : ∑ j : Fin d, eI j * u j = u iStar := by
        rw [Finset.sum_eq_single iStar]
        · dsimp only [eI]; simp
        · intro j _ hne; dsimp only [eI]; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hip, one_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = iStar
      · subst hj; dsimp only [eI]; simp [sq_nonneg]
      · dsimp only [eI]; simp only [hj, ↓reduceIte, mul_zero, sub_zero]
        have h1 : (insertCount σ j : ℝ) ≤ 1 := by exact_mod_cast hother j hj
        nlinarith [sq_nonneg (u j)]
    -- Evaluate `A.eval 1 σ` on test vector `u = eI`: `cnt(i*) * (1 - v_{i*}^2)^2 ≤ C^2`.
    have htest := hspec σ eI heI_unit 1 hopt_spec eI
    rw [heI_unit, mul_one, mul_one] at htest
    have hlb_test : (m : ℝ) * (1 - (A.eval 1 σ iStar) ^ 2) ^ 2 ≤
        rowArrivalSpecEvalSq σ (A.eval 1 σ) eI := by
      unfold rowArrivalSpecEvalSq
      have hip : ∑ j : Fin d, A.eval 1 σ j * eI j = A.eval 1 σ iStar := by
        rw [Finset.sum_eq_single iStar]
        · dsimp only [eI]; simp
        · intro j _ hne; dsimp only [eI]; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hip]
      have hs := Finset.single_le_sum
        (f := fun i : Fin d => (insertCount σ i : ℝ) * (eI i - A.eval 1 σ iStar * A.eval 1 σ i) ^ 2)
        (fun i _ => mul_nonneg (Nat.cast_nonneg (insertCount σ i)) (sq_nonneg _))
        (Finset.mem_univ iStar)
      dsimp only [eI] at hs
      simp only [↓reduceIte] at hs
      have hsq_eq : (1 - A.eval 1 σ iStar * A.eval 1 σ iStar) ^ 2 =
          (1 - (A.eval 1 σ iStar) ^ 2) ^ 2 := by ring
      rw [hsq_eq] at hs
      have hcm : (m : ℝ) ≤ (insertCount σ iStar : ℝ) := by exact_mod_cast hcnt_hi
      exact (mul_le_mul_of_nonneg_right hcm (sq_nonneg _)).trans hs
    have hprod_lt : (m : ℝ) * (1 - (A.eval 1 σ iStar) ^ 2) ^ 2 < (m : ℝ) * (1 / 4 : ℝ) := by
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsq_lt : (1 - (A.eval 1 σ iStar) ^ 2) ^ 2 < 1 / 4 := by nlinarith
    have hsub_lt : 1 - (A.eval 1 σ iStar) ^ 2 < 1 / 2 := by nlinarith
    linarith
  have hlb := lra_half_stream_lb hm2 A hunit hheavy
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_le_sq : (m : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have hsqr : (m : ℝ) ^ 2 ≤ (d : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le d
    calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq hm_pos.le).symm
      _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hsqr
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcmp : Real.sqrt (d : ℝ) / 216 ≤ (d : ℝ) / (216 * (m : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hm_le_sq (by positivity : 0 ≤ Real.sqrt (d : ℝ) * 216)
    have hss : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    nlinarith
  linarith

end Theorem25LowRankApprox

/-! ## Section 2: Bounded-Length Turnstile `O((L/ε)^{2/3})` Upper & `Ω(min(n, L))` Lower Bounds (`Thm 26`, `Rem 27`) -/

section Theorem26AndRemark27

/-- **`[KPW21-E6]` Strict-Turnstile `3 L / S` Threshold Counterexample (`Theorem 26`):**
With `L = 100000`, `ε = 1 / 10`, and `S = 10000` (meeting `S = (L / ε) ^ (2 / 3)` exactly,
`10000 ^ 3 = (100000 / (1 / 10)) ^ 2`), the vector `x = (40, 1, ..., 1)` (`99960` ones,
`‖x‖_1 = 100000 = L > S`, `‖x‖_2^2 = 101560`) satisfies `x_0 = 40 > 3 * L / S = 30`, yet
`x_0 ^ 2 = 1600 < 4062.4 = (2 * ε) ^ 2 * ‖x‖_2^2`. Thus `KPW '21`'s threshold `> 3 L / S` outputs
a coordinate that is NOT even a `2 ε`-heavy hitter. -/
theorem kpw21_e6_thm26_threshold_counterexample :
    let L : ℝ := 100000
    let ε : ℝ := 1 / 10
    let S : ℝ := 10000
    let x0 : ℝ := 40
    let l1 : ℝ := 40 + 99960
    let l2Sq : ℝ := 40 ^ 2 + 99960
    (S ^ 3 = (L / ε) ^ 2) ∧ (l1 = L) ∧ (S < l1) ∧
    (3 * L / S < x0) ∧ (x0 ^ 2 < (2 * ε) ^ 2 * l2Sq) := by
  norm_num

/-! ### Part 7A: Executable Deterministic Misra–Gries (`2 * S` Words) -/

/-- State of deterministic `S`-slot Misra–Gries over `Fin n`: a counter table with at most `S`
positive entries (`2 * S` words) together with the auxiliary decrement count `decs`. -/
structure MGState (n : Nat) where
  -- Current estimated counts (at most `S` positive coordinates).
  counts : Fin n → Nat
  -- Number of global decrement steps performed so far.
  decs : Nat

/-- Initial all-zero Misra–Gries state. -/
def mgInit (n : Nat) : MGState n := ⟨fun _ => 0, 0⟩

/-- Single deterministic Misra–Gries update step for capacity `S`. -/
def mgStep {n : Nat} (S : Nat) (st : MGState n) (item : Fin n) : MGState n :=
  let c' : Fin n → Nat := Function.update st.counts item (st.counts item + 1)
  if (Finset.univ.filter fun i : Fin n => 0 < c' i).card ≤ S then
    ⟨c', st.decs⟩
  else
    ⟨fun i => c' i - 1, st.decs + 1⟩

/-- Execute deterministic `S`-slot Misra–Gries over an insertion stream `σ : List (Fin n)`. -/
def mgRun {n : Nat} (S : Nat) (σ : List (Fin n)) : MGState n :=
  σ.foldl (mgStep S) (mgInit n)

-- Combined Misra–Gries invariant proved by 1-pass induction over `σ`.
private theorem mgRun_invariants {n : Nat} (S : Nat) (σ : List (Fin n)) :
    let st := mgRun S σ
    ((Finset.univ.filter fun i : Fin n => 0 < st.counts i).card ≤ S) ∧
    ((S + 1) * st.decs + ∑ i : Fin n, st.counts i = σ.length) ∧
    (∀ i : Fin n, st.counts i ≤ insertCount σ i ∧ insertCount σ i ≤ st.counts i + st.decs) := by
  induction σ using List.reverseRecOn with
  | nil =>
      refine ⟨by simp [mgRun, mgInit], by simp [mgRun, mgInit], fun i => by
        simp [mgRun, mgInit, insertCount]⟩
  | append_singleton σ item ih =>
      rcases ih with ⟨hsupp, hmass, hsand⟩
      set st := mgRun S σ
      have hrun_eq : mgRun S (σ ++ [item]) = mgStep S st item := by
        simp [mgRun, st, List.foldl_append]
      rw [hrun_eq]
      let c' : Fin n → Nat := Function.update st.counts item (st.counts item + 1)
      have hcnt_step : ∀ i : Fin n,
          insertCount (σ ++ [item]) i = insertCount σ i + if i = item then 1 else 0 := fun i => by
        rw [insertCount_append]; unfold insertCount
        by_cases h : i = item
        · subst h; simp
        · simp [h, Ne.symm h]
      have hsum_c' : ∑ i : Fin n, c' i = (∑ i : Fin n, st.counts i) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ item),
          ← Finset.add_sum_erase Finset.univ st.counts (Finset.mem_univ item)]
        have hrest : ∑ i ∈ Finset.univ.erase item, c' i = ∑ i ∈ Finset.univ.erase item, st.counts i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
        dsimp only [c']; rw [Function.update_self, hrest]; omega
      have hsupp_c'_le : (Finset.univ.filter fun i : Fin n => 0 < c' i).card ≤ S + 1 := by
        have hsub : (Finset.univ.filter fun i : Fin n => 0 < c' i) ⊆
            insert item (Finset.univ.filter fun i : Fin n => 0 < st.counts i) := by
          intro i hi
          by_cases h : i = item
          · subst h; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            have hpos := (Finset.mem_filter.mp hi).2
            dsimp only [c'] at hpos; rw [Function.update_of_ne h] at hpos
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
      unfold mgStep; dsimp only
      change
        let res := if (Finset.univ.filter fun i : Fin n => 0 < c' i).card ≤ S then
          (⟨c', st.decs⟩ : MGState n)
        else ⟨fun i => c' i - 1, st.decs + 1⟩
        ((Finset.univ.filter fun i : Fin n => 0 < res.counts i).card ≤ S) ∧
        ((S + 1) * res.decs + ∑ i : Fin n, res.counts i = (σ ++ [item]).length) ∧
        (∀ i : Fin n, res.counts i ≤ insertCount (σ ++ [item]) i ∧
          insertCount (σ ++ [item]) i ≤ res.counts i + res.decs)
      dsimp only
      split_ifs with hle
      · -- No decrement branch: support `≤ S`.
        refine ⟨hle, ?_, fun i => ?_⟩
        · change (S + 1) * st.decs + ∑ i : Fin n, st.counts i = σ.length at hmass
          rw [hsum_c', List.length_append, List.length_singleton, ← add_assoc, hmass]
        · rw [hcnt_step i]; rcases hsand i with ⟨h1, h2⟩
          by_cases h : i = item
          · subst h; dsimp only [c']; simp [Function.update_self]; omega
          · dsimp only [c']; simp [h]; omega
      · -- Decrement branch: strictly `S + 1` positive entries, all decremented by `1`!
        have hcard_eq : (Finset.univ.filter fun i : Fin n => 0 < c' i).card = S + 1 := by omega
        -- At least one entry of `c'` was `1`? Not necessarily! Wait: if ALL `S + 1` entries were `≥ 2`,
        -- after decrementing they STILL have `S + 1` positive entries! Wait: does Misra–Gries EVER
        -- have `S + 1` entries all `≥ 2`? NO! Because BEFORE the increment, `st.counts` had `≤ S`
        -- positive entries, so `item` had `st.counts item = 0`, hence `c' item = 1`, so `c' item - 1 = 0`!
        have hitem0 : st.counts item = 0 := by
          by_contra hne
          have hpos : 0 < st.counts item := Nat.pos_of_ne_zero hne
          have hsub : (Finset.univ.filter fun i : Fin n => 0 < c' i) ⊆
              (Finset.univ.filter fun i : Fin n => 0 < st.counts i) := by
            intro i hi
            by_cases h : i = item
            · subst h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
            · have hp := (Finset.mem_filter.mp hi).2
              dsimp only [c'] at hp; rw [Function.update_of_ne h] at hp
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
          have := (Finset.card_le_card hsub).trans hsupp
          exact hle this
        have hsub_dec : (Finset.univ.filter fun i : Fin n => 0 < c' i - 1) ⊆
            (Finset.univ.filter fun i : Fin n => 0 < c' i).erase item := by
          intro i hi
          have hpos := (Finset.mem_filter.mp hi).2
          have hne : i ≠ item := by
            intro heq; subst heq; dsimp only [c'] at hpos
            rw [Function.update_self, hitem0] at hpos; omega
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
        have hitem_mem : item ∈ Finset.univ.filter (fun i : Fin n => 0 < c' i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ item, by dsimp only [c']; rw [Function.update_self]; omega⟩
        have hsupp_new : (Finset.univ.filter fun i : Fin n => 0 < c' i - 1).card ≤ S := by
          have := Finset.card_le_card hsub_dec
          rw [Finset.card_erase_of_mem hitem_mem, hcard_eq] at this
          omega
        -- Sum after decrement drops by exactly `S + 1`.
        have hsum_dec : (∑ i : Fin n, (c' i - 1)) + (S + 1) = ∑ i : Fin n, c' i := by
          have hadd : ∀ i : Fin n, (c' i - 1) + (if 0 < c' i then 1 else 0) = c' i := fun i => by
            split_ifs <;> omega
          have htot : ∑ i : Fin n, ((c' i - 1) + (if 0 < c' i then 1 else 0)) = ∑ i : Fin n, c' i :=
            Finset.sum_congr rfl fun i _ => hadd i
          rw [Finset.sum_add_distrib, ← Finset.card_filter, hcard_eq] at htot
          exact htot
        refine ⟨hsupp_new, ?_, fun i => ?_⟩
        · dsimp only; rw [List.length_append, List.length_singleton]; nlinarith [hsum_c', hsum_dec, hmass]
        · dsimp only; rw [hcnt_step i]; rcases hsand i with ⟨h1, h2⟩
          by_cases h : i = item
          · subst h; dsimp only [c']; simp only [Function.update_self, ↓reduceIte]; omega
          · dsimp only [c']; simp only [Function.update_of_ne h, h, ↓reduceIte]; omega

/-- **Misra–Gries Exact Space & Additive Error Guarantee (`mgRun_error_bound`):**
For every `S ≥ 1` and stream `σ : List (Fin n)`, `mgRun S σ` stores at most `S` nonzero counters
(`2 * S` words) and satisfies `insertCount σ i - σ.length / (S + 1) ≤ (mgRun S σ).counts i ≤ insertCount σ i`. -/
theorem mgRun_error_bound {n : Nat} (S : Nat) (σ : List (Fin n)) :
    (Finset.univ.filter fun i : Fin n => 0 < (mgRun S σ).counts i).card ≤ S ∧
    (S + 1) * (mgRun S σ).decs ≤ σ.length ∧
    (∀ i : Fin n,
      ((mgRun S σ).counts i : ℝ) ≤ (insertCount σ i : ℝ) ∧
      (insertCount σ i : ℝ) - (σ.length : ℝ) / ((S + 1 : Nat) : ℝ) ≤ ((mgRun S σ).counts i : ℝ)) := by
  obtain ⟨hsupp, hmass, hsand⟩ := mgRun_invariants S σ
  have hdec_le : (S + 1) * (mgRun S σ).decs ≤ σ.length := by omega
  refine ⟨hsupp, hdec_le, fun i => ?_⟩
  rcases hsand i with ⟨h1, h2⟩
  refine ⟨by exact_mod_cast h1, ?_⟩
  have hS1_pos : (0 : ℝ) < ((S + 1 : Nat) : ℝ) := by positivity
  have hdec_r : ((mgRun S σ).decs : ℝ) ≤ (σ.length : ℝ) / ((S + 1 : Nat) : ℝ) := by
    rw [le_div_iff₀ hS1_pos]
    have : (((mgRun S σ).decs * (S + 1) : Nat) : ℝ) ≤ (σ.length : ℝ) := by
      exact_mod_cast (by linarith : (mgRun S σ).decs * (S + 1) ≤ σ.length)
    rw [Nat.cast_mul] at this; exact this
  have h2r : (insertCount σ i : ℝ) ≤ ((mgRun S σ).counts i : ℝ) + ((mgRun S σ).decs : ℝ) := by
    exact_mod_cast h2
  linarith

/-- Positive-update substream of a `TurnstileStream n`. -/
def posSubstream {n : Nat} (σ : TurnstileStream n) : List (Fin n) :=
  (σ.filter (fun u => u.isAdd)).map TurnstileUpdate.coord

/-- Negative-update substream of a `TurnstileStream n`. -/
def negSubstream {n : Nat} (σ : TurnstileStream n) : List (Fin n) :=
  (σ.filter (fun u => !u.isAdd)).map TurnstileUpdate.coord

/-- Exact decomposition `freqVec σ i = insertCount (posSubstream σ) i - insertCount (negSubstream σ) i`
and `posSubstream.length + negSubstream.length = σ.length`. -/
theorem freqVec_eq_pos_sub_neg {n : Nat} (σ : TurnstileStream n) :
    (posSubstream σ).length + (negSubstream σ).length = σ.length ∧
    ∀ i : Fin n, freqVec σ i =
      (insertCount (posSubstream σ) i : Int) - (insertCount (negSubstream σ) i : Int) := by
  induction σ using List.reverseRecOn with
  | nil =>
      refine ⟨rfl, fun _ => rfl⟩
  | append_singleton σ u ih =>
      rcases ih with ⟨hlen, hvec⟩
      have hpos_app : posSubstream (σ ++ [u]) = posSubstream σ ++ if u.isAdd then [u.coord] else [] := by
        unfold posSubstream; rw [List.filter_append, List.map_append]
        cases hu : u.isAdd <;> simp [hu]
      have hneg_app : negSubstream (σ ++ [u]) = negSubstream σ ++ if !u.isAdd then [u.coord] else [] := by
        unfold negSubstream; rw [List.filter_append, List.map_append]
        cases hu : u.isAdd <;> simp [hu]
      have hfv_app : ∀ i : Fin n, freqVec (σ ++ [u]) i =
          freqVec σ i + if i = u.coord then u.delta else 0 := fun i => by
        unfold freqVec; rw [List.foldl_append]; dsimp only [List.foldl]
        by_cases h : i = u.coord <;> simp [h]
      refine ⟨?_, fun i => ?_⟩
      · rw [hpos_app, hneg_app, List.length_append, List.length_append, List.length_append,
          List.length_singleton]
        cases u.isAdd <;> simp <;> omega
      · rw [hfv_app i, hvec i, hpos_app, hneg_app, insertCount_append, insertCount_append]
        cases hu : u.isAdd <;> by_cases hi : i = u.coord <;>
          simp [hu, hi, TurnstileUpdate.delta, insertCount, List.count_singleton] <;> omega

/-- Combined two-sided Misra–Gries estimator `x̂ = x̂⁺ - x̂⁻` using `4 * S` words (`2 * S` positive +
`2 * S` negative). -/
def mgTurnstileEst {n : Nat} (S : Nat) (σ : TurnstileStream n) (i : Fin n) : Int :=
  ((mgRun S (posSubstream σ)).counts i : Int) - ((mgRun S (negSubstream σ)).counts i : Int)

/-- Two-sided Misra–Gries satisfies `|x̂ i - freqVec σ i| ≤ σ.length / (S + 1)` unconditionally for
every turnstile stream `σ`. -/
theorem mgTurnstileEst_err_le {n : Nat} (S : Nat) (σ : TurnstileStream n) (i : Fin n) :
    |(mgTurnstileEst S σ i : ℝ) - (freqVec σ i : ℝ)| ≤ (σ.length : ℝ) / ((S + 1 : Nat) : ℝ) := by
  obtain ⟨hlen, hvec⟩ := freqVec_eq_pos_sub_neg σ
  obtain ⟨_, _, hp⟩ := mgRun_error_bound S (posSubstream σ)
  obtain ⟨_, _, hn⟩ := mgRun_error_bound S (negSubstream σ)
  rcases hp i with ⟨hp_hi, hp_lo⟩
  rcases hn i with ⟨hn_hi, hn_lo⟩
  have hS1_pos : (0 : ℝ) < ((S + 1 : Nat) : ℝ) := by positivity
  have hp_len : ((posSubstream σ).length : ℝ) ≤ (σ.length : ℝ) := by
    exact_mod_cast (by omega : (posSubstream σ).length ≤ σ.length)
  have hn_len : ((negSubstream σ).length : ℝ) ≤ (σ.length : ℝ) := by
    exact_mod_cast (by omega : (negSubstream σ).length ≤ σ.length)
  have hp_div : ((posSubstream σ).length : ℝ) / ((S + 1 : Nat) : ℝ) ≤ (σ.length : ℝ) / ((S + 1 : Nat) : ℝ) :=
    div_le_div_of_nonneg_right hp_len hS1_pos.le
  have hn_div : ((negSubstream σ).length : ℝ) / ((S + 1 : Nat) : ℝ) ≤ (σ.length : ℝ) / ((S + 1 : Nat) : ℝ) :=
    div_le_div_of_nonneg_right hn_len hS1_pos.le
  have hdiff : (mgTurnstileEst S σ i : ℝ) - (freqVec σ i : ℝ) =
      (((mgRun S (posSubstream σ)).counts i : ℝ) - (insertCount (posSubstream σ) i : ℝ)) -
      (((mgRun S (negSubstream σ)).counts i : ℝ) - (insertCount (negSubstream σ) i : ℝ)) := by
    unfold mgTurnstileEst; rw [hvec i]; push_cast; ring
  rw [hdiff, abs_le]
  constructor <;> linarith

/-! ### Part 7B: Exact `2 * S`-Word `ZMod p` Vandermonde Sparse Recovery (`[KPW21-P2-C1]`) -/

/-- Support cardinality `‖x‖_0` of an integer vector `x : Fin n → Int`. -/
def intSupportCard {n : Nat} (x : Fin n → Int) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i ≠ 0).card

/-- `2 * S`-word Vandermonde power-sum linear sketch over `ZMod p` (`[KPW21-P2-C1]`):
maps `x : Fin n → ℤ` additively to `(∑_i x_i * i^k mod p)_{k < 2 * S} ∈ (ZMod p)^{2 * S}`. -/
def vandermondeSketch (p n S : Nat) : (Fin n → Int) →+ (Fin (2 * S) → ZMod p) where
  toFun x k := ∑ i : Fin n, (x i : ZMod p) * ((i.1 : ZMod p) ^ k.1)
  map_zero' := by funext k; simp
  map_add' x y := by
    funext k
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- **Exact `ZMod p` Vandermonde Injectivity on `S`-Sparse `[-L, L]` Vectors (`[KPW21-P2-C1]`):**
For any prime `p > max n (2 * L)`, `vandermondeSketch p n S` (strictly `2 * S` `ZMod p` words!)
is injective on `{x : Fin n → ℤ | ‖x‖_0 ≤ S ∧ ∀ i, |x i| ≤ L}`. -/
theorem vandermondeSketch_injective_on_sparse {p n S L : Nat} (hp : p.Prime)
    (hp_n : n < p) (hp_L : 2 * L < p)
    {x y : Fin n → Int}
    (hx0 : intSupportCard x ≤ S) (hy0 : intSupportCard y ≤ S)
    (hxL : ∀ i : Fin n, (x i).natAbs ≤ L) (hyL : ∀ i : Fin n, (y i).natAbs ≤ L)
    (heq : vandermondeSketch p n S x = vandermondeSketch p n S y) :
    x = y := by
  have : Fact p.Prime := ⟨hp⟩
  let d : Fin n → Int := fun i => x i - y i
  have hd_sketch : vandermondeSketch p n S d = 0 := by
    have hsub : d = x - y := rfl
    rw [hsub, map_sub, heq, sub_self]
  let supp : Finset (Fin n) := Finset.univ.filter fun i : Fin n => d i ≠ 0
  have hsupp_sub : supp ⊆
      (Finset.univ.filter fun i : Fin n => x i ≠ 0) ∪
      (Finset.univ.filter fun i : Fin n => y i ≠ 0) := by
    intro i hi
    have hne : x i - y i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_cases hx : x i = 0
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hy => hne (by simp [hx, hy])⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
  have hm_le : supp.card ≤ 2 * S := by
    calc supp.card
        ≤ ((Finset.univ.filter fun i : Fin n => x i ≠ 0) ∪
           (Finset.univ.filter fun i : Fin n => y i ≠ 0)).card := Finset.card_le_card hsupp_sub
      _ ≤ intSupportCard x + intSupportCard y := Finset.card_union_le _ _
      _ ≤ 2 * S := by omega
  set m : Nat := supp.card
  -- Enumerate `supp` via an equivalence `e : Fin m ≃ supp`.
  let e : Fin m ≃ supp := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let nodes : Fin m → ZMod p := fun a => ((e a).1.1 : ZMod p)
  let vals : Fin m → ZMod p := fun a => (d (e a).1 : ZMod p)
  -- `nodes` is injective because `e` is injective and `i.1 < n < p`.
  have hnodes_inj : Function.Injective nodes := by
    intro a b hab
    have hmod : (e a).1.1 % p = (e b).1.1 % p := by
      have h1 := (ZMod.natCast_eq_natCast_iff' (e a).1.1 (e b).1.1 p).mp hab
      exact h1
    rw [Nat.mod_eq_of_lt ((e a).1.isLt.trans hp_n), Nat.mod_eq_of_lt ((e b).1.isLt.trans hp_n)] at hmod
    exact e.injective (Subtype.ext (Fin.ext hmod))
  -- Show `(Matrix.vandermonde nodes)ᵀ *ᵥ vals = 0`.
  have hmul0 : (Matrix.vandermonde nodes)ᵀ.mulVec vals = 0 := by
    funext k
    have hk_lt : k.1 < 2 * S := Nat.lt_of_lt_of_le k.isLt hm_le
    have hsk := congrFun hd_sketch ⟨k.1, hk_lt⟩
    dsimp only [vandermondeSketch, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hsk
    rw [Matrix.mulVec, dotProduct]
    -- Restrict `∑ i : Fin n` to `supp`, then reindex by `e : Fin m ≃ supp`.
    have hsub_sum : ∑ i : Fin n, (d i : ZMod p) * ((i.1 : ZMod p) ^ k.1) =
        ∑ i ∈ supp, (d i : ZMod p) * ((i.1 : ZMod p) ^ k.1) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hnot
      have hd0 : d i = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hd0]
    rw [hsub_sum] at hsk
    have hreidx : ∑ a : Fin m, (Matrix.vandermonde nodes)ᵀ k a * vals a =
        ∑ i ∈ supp, (d i : ZMod p) * ((i.1 : ZMod p) ^ k.1) :=
      (Fintype.sum_equiv e (fun a => (Matrix.vandermonde nodes)ᵀ k a * vals a)
        (fun s : supp => (d s.1 : ZMod p) * ((s.1.1 : ZMod p) ^ k.1)) fun a => by
          simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, nodes, vals]; ring).trans
        (Finset.sum_attach supp (fun i => (d i : ZMod p) * ((i.1 : ZMod p) ^ k.1)))
    rw [hreidx, hsk]; rfl
  -- Nonsingularity of `Matrix.vandermonde nodes` over field `ZMod p` implies `vals = 0`.
  have hdet_ne : (Matrix.vandermonde nodes)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
    have hne : b ≠ a := (Finset.mem_Ioi.mp hb).ne'
    exact sub_ne_zero.mpr (fun heq => hne (hnodes_inj heq))
  have hvals0 : vals = 0 := by
    have hinv : IsUnit (Matrix.vandermonde nodes)ᵀ.det := isUnit_iff_ne_zero.mpr hdet_ne
    have hmul_inv := congrArg ((Matrix.vandermonde nodes)ᵀ⁻¹.mulVec) hmul0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul_inv
    exact hmul_inv
  -- Every `i ∈ supp` has `0 < |d i| ≤ 2 * L < p`, contradicting `(d i : ZMod p) = 0`.
  funext i
  by_contra hxy
  have hdi_ne : d i ≠ 0 := sub_ne_zero.mpr hxy
  have hi_mem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi_ne⟩
  let a := e.symm ⟨i, hi_mem⟩
  have hza : (d i : ZMod p) = 0 := by
    have := congrFun hvals0 a
    dsimp only [vals, a] at this
    rwa [e.apply_symm_apply] at this
  have hdvd : (p : Int) ∣ d i := (ZMod.intCast_zmod_eq_zero_iff_dvd (d i) p).mp hza
  have hdvd_nat : p ∣ (d i).natAbs := Int.natCast_dvd.mp hdvd
  have hpos_abs : 0 < (d i).natAbs := Int.natAbs_pos.mpr hdi_ne
  have hle_p : p ≤ (d i).natAbs := Nat.le_of_dvd hpos_abs hdvd_nat
  have habs_le : (d i).natAbs ≤ 2 * L := by
    have h1 : (d i).natAbs ≤ (x i).natAbs + (y i).natAbs := Int.natAbs_sub_le (x i) (y i)
    have hx := hxL i; have hy := hyL i; omega
  omega

/-- Exact `S`-sparse decoder from the `2 * S`-word `ZMod p` Vandermonde sketch (well-defined by
`vandermondeSketch_injective_on_sparse`). -/
noncomputable def vandermondeDecode (p n S L : Nat) (sk : Fin (2 * S) → ZMod p) : Fin n → Int := by
  classical
  exact if h : ∃ x : Fin n → Int, intSupportCard x ≤ S ∧ (∀ i, (x i).natAbs ≤ L) ∧
      vandermondeSketch p n S x = sk then
    Classical.choose h
  else fun _ => 0

/-- Exact recovery guarantee of `vandermondeDecode` on every `S`-sparse `[-L, L]` vector. -/
theorem vandermondeDecode_exact {p n S L : Nat} (hp : p.Prime)
    (hp_n : n < p) (hp_L : 2 * L < p) {x : Fin n → Int}
    (hx0 : intSupportCard x ≤ S) (hxL : ∀ i : Fin n, (x i).natAbs ≤ L) :
    vandermondeDecode p n S L (vandermondeSketch p n S x) = x := by
  classical
  unfold vandermondeDecode
  have hex : ∃ y : Fin n → Int, intSupportCard y ≤ S ∧ (∀ i, (y i).natAbs ≤ L) ∧
      vandermondeSketch p n S y = vandermondeSketch p n S x := ⟨x, hx0, hxL, rfl⟩
  simp only [hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨hy0, hyL, hsk⟩
  exact vandermondeSketch_injective_on_sparse hp hp_n hp_L hy0 hx0 hyL hxL hsk

/-- Combined `6 * S`-word deterministic estimator `ẑ` (`4 * S` Misra–Gries + `2 * S` `ZMod p`
Vandermonde) from `KPW '21` `Theorem 26` / `Remark 27`: outputs `ŷ` if `‖ŷ - x̂‖_∞ ≤ L / (S + 1)`,
else `x̂`. -/
noncomputable def kpw21CombinedEst (p n S L : Nat) (σ : TurnstileStream n) : Fin n → Int := by
  classical
  let xHat : Fin n → Int := mgTurnstileEst S σ
  let yHat : Fin n → Int := vandermondeDecode p n S L (vandermondeSketch p n S (freqVec σ))
  exact if ∀ i : Fin n, |(yHat i : ℝ) - (xHat i : ℝ)| ≤ (L : ℝ) / ((S + 1 : Nat) : ℝ) then
    yHat
  else xHat

/-- **`Theorem 26` & `Remark 27` (Unconditional `ℓ_∞ / ℓ_2` Upper Bound in `O((L / ε)^{2/3})` Words):**
For EVERY universe `n`, stream length cap `L ≥ 1`, `0 < ε`, and `S ≥ 2 * (L / ε) ^ (2 / 3)`, there
exists a prime `p > max n (2 * L)` such that the deterministic `6 * S`-word (`4 * S` Misra–Gries +
`2 * S` `ZMod p` Vandermonde) streaming estimator `kpw21CombinedEst p n S L` achieves the
unconditional `ℓ_∞ / ℓ_2` guarantee `|ẑ i - x i| ≤ ε * ‖x‖_2` on EVERY length-`≤ L` turnstile
stream `σ` (both strict AND non-strict!). -/
theorem kpw21_theorem26_and_remark27_upper_bound {n L S : Nat} {ε : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hS_lb : (2 * ((L : ℝ) / ε) ^ ((2 : ℝ) / 3)) ≤ (S : ℝ)) :
    ∃ p : Nat, p.Prime ∧ n < p ∧ 2 * L < p ∧
      ∀ σ : TurnstileStream n, σ.length ≤ L →
        ∀ i : Fin n,
          |(kpw21CombinedEst p n S L σ i : ℝ) - (freqVec σ i : ℝ)| ≤
            ε * Real.sqrt (freqL2Sq (fun j => (freqVec σ j : ℝ))) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max n (2 * L) + 1)
  have hp_n : n < p := lt_of_le_of_lt (le_max_left n (2 * L)) (Nat.lt_of_succ_le hp_ge)
  have hp_L : 2 * L < p := lt_of_le_of_lt (le_max_right n (2 * L)) (Nat.lt_of_succ_le hp_ge)
  refine ⟨p, hp_prime, hp_n, hp_L, fun σ hσL i => ?_⟩
  have hS_pos : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (by positivity) hS_lb
  have hS1_pos : (0 : ℝ) < ((S + 1 : Nat) : ℝ) := by positivity
  -- Bound `|(freqVec σ j).natAbs| ≤ σ.length ≤ L`.
  have hxL : ∀ j : Fin n, (freqVec σ j).natAbs ≤ L := fun j => by
    obtain ⟨hlen, hvec⟩ := freqVec_eq_pos_sub_neg σ
    rw [hvec j]
    have hp_le : insertCount (posSubstream σ) j ≤ (posSubstream σ).length := List.count_le_length
    have hn_le : insertCount (negSubstream σ) j ≤ (negSubstream σ).length := List.count_le_length
    omega
  -- Bound `|xHat j - x j| ≤ L / (S + 1)`.
  have hxHat_err : ∀ j : Fin n,
      |(mgTurnstileEst S σ j : ℝ) - (freqVec σ j : ℝ)| ≤ (L : ℝ) / ((S + 1 : Nat) : ℝ) := fun j => by
    exact (mgTurnstileEst_err_le S σ j).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hσL) hS1_pos.le)
  by_cases hsp : intSupportCard (freqVec σ) ≤ S
  · -- Sparse case `‖x‖_0 ≤ S`: Vandermonde recovers `x` exactly, so `ẑ = ŷ = x` (`0` error!).
    have hy_eq : vandermondeDecode p n S L (vandermondeSketch p n S (freqVec σ)) = freqVec σ :=
      vandermondeDecode_exact hp_prime hp_n hp_L hsp hxL
    have hcond : ∀ j : Fin n,
        |(vandermondeDecode p n S L (vandermondeSketch p n S (freqVec σ)) j : ℝ) -
          (mgTurnstileEst S σ j : ℝ)| ≤ (L : ℝ) / ((S + 1 : Nat) : ℝ) := fun j => by
      rw [hy_eq, abs_sub_comm]; exact hxHat_err j
    have hz_eq : kpw21CombinedEst p n S L σ = freqVec σ := by
      unfold kpw21CombinedEst; dsimp only
      split_ifs
      exact hy_eq
    rw [hz_eq, sub_self, abs_zero]
    exact mul_nonneg hε.le (Real.sqrt_nonneg _)
  · -- Dense case `‖x‖_0 > S`: `‖x‖_2 ≥ √S`, and `|ẑ i - x i| ≤ 2 * L / (S + 1) ≤ ε * √S ≤ ε * ‖x‖_2`.
    have hsp_ge : S ≤ intSupportCard (freqVec σ) := by omega
    have hl2_ge : (S : ℝ) ≤ freqL2Sq (fun j => (freqVec σ j : ℝ)) := by
      unfold freqL2Sq
      calc (S : ℝ)
          ≤ (intSupportCard (freqVec σ) : ℝ) := by exact_mod_cast hsp_ge
        _ = ∑ _j ∈ (Finset.univ.filter fun j : Fin n => freqVec σ j ≠ 0), (1 : ℝ) := by
              unfold intSupportCard; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ j ∈ (Finset.univ.filter fun j : Fin n => freqVec σ j ≠ 0), ((freqVec σ j : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hne : freqVec σ j ≠ 0 := (Finset.mem_filter.mp hj).2
              have h1 : (1 : Int) ≤ (freqVec σ j) ^ 2 := by
                have hna : 1 ≤ (freqVec σ j).natAbs := Int.natAbs_pos.mpr hne
                have hsq : ((freqVec σ j).natAbs : Int) ^ 2 = (freqVec σ j) ^ 2 := by
                  exact_mod_cast Int.natAbs_sq (freqVec σ j)
                have h1i : (1 : Int) ≤ ((freqVec σ j).natAbs : Int) := by exact_mod_cast hna
                nlinarith
              exact_mod_cast h1
        _ ≤ ∑ j : Fin n, ((freqVec σ j : ℝ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hsqrt_ge : Real.sqrt (S : ℝ) ≤ Real.sqrt (freqL2Sq (fun j => (freqVec σ j : ℝ))) :=
      Real.sqrt_le_sqrt hl2_ge
    -- Triangle inequality: `|ẑ i - x i| ≤ 2 * L / (S + 1)`.
    have hz_err : |(kpw21CombinedEst p n S L σ i : ℝ) - (freqVec σ i : ℝ)| ≤
        2 * (L : ℝ) / ((S + 1 : Nat) : ℝ) := by
      unfold kpw21CombinedEst
      split_ifs with hcond
      · have h1 := hcond i
        have h2 := hxHat_err i
        calc |(vandermondeDecode p n S L (vandermondeSketch p n S (freqVec σ)) i : ℝ) - (freqVec σ i : ℝ)|
            = |((vandermondeDecode p n S L (vandermondeSketch p n S (freqVec σ)) i : ℝ) -
                (mgTurnstileEst S σ i : ℝ)) + ((mgTurnstileEst S σ i : ℝ) - (freqVec σ i : ℝ))| := by
                ring_nf
          _ ≤ |(vandermondeDecode p n S L (vandermondeSketch p n S (freqVec σ)) i : ℝ) -
                (mgTurnstileEst S σ i : ℝ)| +
              |(mgTurnstileEst S σ i : ℝ) - (freqVec σ i : ℝ)| := abs_add_le _ _
          _ ≤ (L : ℝ) / ((S + 1 : Nat) : ℝ) + (L : ℝ) / ((S + 1 : Nat) : ℝ) := add_le_add h1 h2
          _ = 2 * (L : ℝ) / ((S + 1 : Nat) : ℝ) := by ring
      · have h2 := hxHat_err i
        have hnn : 0 ≤ (L : ℝ) / ((S + 1 : Nat) : ℝ) := by positivity
        have halg : 2 * (L : ℝ) / ((S + 1 : Nat) : ℝ) =
            (L : ℝ) / ((S + 1 : Nat) : ℝ) + (L : ℝ) / ((S + 1 : Nat) : ℝ) := by ring
        linarith
    -- From `2 * (L / ε)^{2/3} ≤ S`, deduce `2 * L / S ≤ ε * √S` (cubing `2 * L ≤ ε * S^{3/2}`).
    have h2LS : 2 * (L : ℝ) / ((S + 1 : Nat) : ℝ) ≤ ε * Real.sqrt (S : ℝ) := by
      have hS_le_S1 : (S : ℝ) ≤ ((S + 1 : Nat) : ℝ) := by push_cast; linarith
      have hstep1 : 2 * (L : ℝ) / ((S + 1 : Nat) : ℝ) ≤ 2 * (L : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hS_pos hS_le_S1
      -- Show `2 * L ≤ ε * S * √S` by squaring: `(2 L)^2 ≤ ε^2 * S^3` since `S^3 ≥ 8 * (L / ε)^2`!
      have hcube : 8 * ((L : ℝ) / ε) ^ 2 ≤ (S : ℝ) ^ 3 := by
        have hp3 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ((L : ℝ) / ε) ^ ((2 : ℝ) / 3)) hS_lb 3
        have hpow_eq : (2 * ((L : ℝ) / ε) ^ ((2 : ℝ) / 3)) ^ 3 = 8 * ((L : ℝ) / ε) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (((L : ℝ) / ε) ^ ((2 : ℝ) / 3)) 3,
            ← Real.rpow_mul (by positivity)]
          norm_num
        rwa [hpow_eq] at hp3
      have hsq : (2 * (L : ℝ)) ^ 2 ≤ (ε * (S : ℝ) * Real.sqrt (S : ℝ)) ^ 2 := by
        have hsq_s : (Real.sqrt (S : ℝ)) ^ 2 = (S : ℝ) := Real.sq_sqrt hS_pos.le
        have hrhs : (ε * (S : ℝ) * Real.sqrt (S : ℝ)) ^ 2 = ε ^ 2 * (S : ℝ) ^ 3 := by
          calc (ε * (S : ℝ) * Real.sqrt (S : ℝ)) ^ 2
              = ε ^ 2 * (S : ℝ) ^ 2 * (Real.sqrt (S : ℝ)) ^ 2 := by ring
            _ = ε ^ 2 * (S : ℝ) ^ 2 * (S : ℝ) := by rw [hsq_s]
            _ = ε ^ 2 * (S : ℝ) ^ 3 := by ring
        rw [hrhs]
        have hmul := mul_le_mul_of_nonneg_left hcube (sq_nonneg ε)
        have hsimp : ε ^ 2 * (8 * ((L : ℝ) / ε) ^ 2) = 8 * (L : ℝ) ^ 2 := by
          field_simp [hε.ne']
        rw [hsimp] at hmul
        nlinarith [sq_nonneg (L : ℝ)]
      have hlin : 2 * (L : ℝ) ≤ ε * (S : ℝ) * Real.sqrt (S : ℝ) := by
        nlinarith [sq_nonneg (ε * (S : ℝ) * Real.sqrt (S : ℝ) - 2 * (L : ℝ)),
          mul_nonneg (mul_nonneg hε.le hS_pos.le) (Real.sqrt_nonneg (S : ℝ))]
      have hdiv : 2 * (L : ℝ) / (S : ℝ) ≤ ε * Real.sqrt (S : ℝ) := by
        rw [div_le_iff₀ hS_pos]; linarith
      exact hstep1.trans hdiv
    exact hz_err.trans (h2LS.trans (mul_le_mul_of_nonneg_left hsqrt_ge hε.le))

/-- **Repaired Strict-Turnstile Heavy-Hitter Recall (`Theorem 26` Repaired):**
On any strict turnstile stream (`∀ i, 0 ≤ freqVec σ i`) of length `≤ L`, if `S ≥ (L / ε) ^ (2 / 3)`
and `‖x‖_1 > S`, outputting `{i | (mgTurnstileEst S σ i : ℝ) > 3 * L / (S + 1)}` returns EVERY
`4 ε`-heavy hitter AND ONLY coordinates with true frequency `freqVec σ i > 2 * L / (S + 1)`
(while when `‖x‖_1 ≤ S`, `vandermondeDecode` recovers `x` with `0` error!). -/
theorem kpw21_theorem26_strict_turnstile_hh {n L S : Nat} {ε : ℝ}
    (hL : 1 ≤ L) (hε : 0 < ε) (hS_lb : ((L : ℝ) / ε) ^ ((2 : ℝ) / 3) ≤ (S : ℝ))
    (σ : TurnstileStream n) (hσL : σ.length ≤ L)
    (hstrict : ∀ i : Fin n, 0 ≤ freqVec σ i)
    (hl1_gt : (S : ℝ) < ∑ i : Fin n, (freqVec σ i : ℝ)) :
    let thresh : ℝ := 3 * (L : ℝ) / ((S + 1 : Nat) : ℝ)
    (∀ i : Fin n, IsL2HeavyHitter (4 * ε) (fun j => (freqVec σ j : ℝ)) i →
      thresh < (mgTurnstileEst S σ i : ℝ)) ∧
    (∀ i : Fin n, thresh < (mgTurnstileEst S σ i : ℝ) →
      2 * (L : ℝ) / ((S + 1 : Nat) : ℝ) < (freqVec σ i : ℝ)) := by
  intro thresh
  have hS_pos : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (by positivity) hS_lb
  have hS1_pos : (0 : ℝ) < ((S + 1 : Nat) : ℝ) := by positivity
  have herr : ∀ i : Fin n,
      |(mgTurnstileEst S σ i : ℝ) - (freqVec σ i : ℝ)| ≤ (L : ℝ) / ((S + 1 : Nat) : ℝ) := fun i =>
    (mgTurnstileEst_err_le S σ i).trans (div_le_div_of_nonneg_right (by exact_mod_cast hσL) hS1_pos.le)
  -- Since `x_i ∈ ℕ` (`0 ≤ x_i`), `x_i ≤ x_i ^ 2`, so `‖x‖_2^2 ≥ ‖x‖_1 > S`.
  have hl2_gt : (S : ℝ) < freqL2Sq (fun j => (freqVec σ j : ℝ)) := by
    have hle : ∑ j : Fin n, (freqVec σ j : ℝ) ≤ freqL2Sq (fun j => (freqVec σ j : ℝ)) := by
      unfold freqL2Sq
      refine Finset.sum_le_sum fun j _ => ?_
      have hj0 : 0 ≤ freqVec σ j := hstrict j
      have hint : freqVec σ j ≤ (freqVec σ j) ^ 2 := by
        have h1 : freqVec σ j = 0 ∨ 1 ≤ freqVec σ j := by omega
        rcases h1 with h0 | hge1
        · simp [h0]
        · nlinarith
      simpa using (Int.cast_le (R := ℝ)).mpr hint
    linarith
  -- From `(L / ε)^{2/3} ≤ S`, get `L / (S + 1) < L / S ≤ ε * √S < ε * ‖x‖_2`.
  have hL_lt_εl2 : (L : ℝ) / ((S + 1 : Nat) : ℝ) <
      ε * Real.sqrt (freqL2Sq (fun j => (freqVec σ j : ℝ))) := by
    have hcube : ((L : ℝ) / ε) ^ 2 ≤ (S : ℝ) ^ 3 := by
      have hp3 := pow_le_pow_left₀ (by positivity : 0 ≤ ((L : ℝ) / ε) ^ ((2 : ℝ) / 3)) hS_lb 3
      have hpow_eq : (((L : ℝ) / ε) ^ ((2 : ℝ) / 3)) ^ 3 = ((L : ℝ) / ε) ^ 2 := by
        rw [← Real.rpow_natCast (((L : ℝ) / ε) ^ ((2 : ℝ) / 3)) 3,
          ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [hpow_eq] at hp3
    have hsq : (L : ℝ) ^ 2 ≤ (ε * (S : ℝ) * Real.sqrt (S : ℝ)) ^ 2 := by
      have hsq_s : (Real.sqrt (S : ℝ)) ^ 2 = (S : ℝ) := Real.sq_sqrt hS_pos.le
      have hrhs : (ε * (S : ℝ) * Real.sqrt (S : ℝ)) ^ 2 = ε ^ 2 * (S : ℝ) ^ 3 := by
        calc (ε * (S : ℝ) * Real.sqrt (S : ℝ)) ^ 2
            = ε ^ 2 * (S : ℝ) ^ 2 * (Real.sqrt (S : ℝ)) ^ 2 := by ring
          _ = ε ^ 2 * (S : ℝ) ^ 2 * (S : ℝ) := by rw [hsq_s]
          _ = ε ^ 2 * (S : ℝ) ^ 3 := by ring
      rw [hrhs]
      have hmul := mul_le_mul_of_nonneg_left hcube (sq_nonneg ε)
      have hsimp : ε ^ 2 * ((L : ℝ) / ε) ^ 2 = (L : ℝ) ^ 2 := by field_simp [hε.ne']
      rwa [hsimp] at hmul
    have hlin : (L : ℝ) ≤ ε * (S : ℝ) * Real.sqrt (S : ℝ) := by
      nlinarith [sq_nonneg (ε * (S : ℝ) * Real.sqrt (S : ℝ) - (L : ℝ)),
        mul_nonneg (mul_nonneg hε.le hS_pos.le) (Real.sqrt_nonneg (S : ℝ))]
    have hdiv : (L : ℝ) / ((S + 1 : Nat) : ℝ) ≤ ε * Real.sqrt (S : ℝ) := by
      have hS_le : (S : ℝ) ≤ ((S + 1 : Nat) : ℝ) := by push_cast; linarith
      calc (L : ℝ) / ((S + 1 : Nat) : ℝ) ≤ (L : ℝ) / (S : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hS_pos hS_le
        _ ≤ ε * Real.sqrt (S : ℝ) := (div_le_iff₀ hS_pos).mpr (by linarith)
    have hsqrt_lt : Real.sqrt (S : ℝ) < Real.sqrt (freqL2Sq (fun j => (freqVec σ j : ℝ))) :=
      Real.sqrt_lt_sqrt hS_pos.le hl2_gt
    exact lt_of_le_of_lt hdiv (mul_lt_mul_of_pos_left hsqrt_lt hε)
  refine ⟨fun i hhh => ?_, fun i hgt => ?_⟩
  · unfold IsL2HeavyHitter at hhh
    have hxi_nn : (0 : ℝ) ≤ (freqVec σ i : ℝ) := by exact_mod_cast hstrict i
    have hxi_ge : 4 * ε * Real.sqrt (freqL2Sq (fun j => (freqVec σ j : ℝ))) ≤ (freqVec σ i : ℝ) := by
      have hsq : (4 * ε * Real.sqrt (freqL2Sq (fun j => (freqVec σ j : ℝ)))) ^ 2 ≤
          ((freqVec σ i : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        exact hhh
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * ε)
        (Real.sqrt_nonneg (freqL2Sq (fun j => (freqVec σ j : ℝ)))),
        sq_nonneg ((freqVec σ i : ℝ) - 4 * ε * Real.sqrt (freqL2Sq (fun j => (freqVec σ j : ℝ))))]
    have habs := (abs_le.mp (herr i)).1
    have h4 : 4 * ((L : ℝ) / ((S + 1 : Nat) : ℝ)) <
        4 * ε * Real.sqrt (freqL2Sq (fun j => (freqVec σ j : ℝ))) := by linarith
    have halg : 4 * ((L : ℝ) / ((S + 1 : Nat) : ℝ)) - (L : ℝ) / ((S + 1 : Nat) : ℝ) = thresh := by
      dsimp only [thresh]; ring
    linarith
  · have habs := (abs_le.mp (herr i)).2
    have halg : thresh - (L : ℝ) / ((S + 1 : Nat) : ℝ) = 2 * (L : ℝ) / ((S + 1 : Nat) : ℝ) := by
      dsimp only [thresh]; ring
    linarith

/-! ### Part 7C: Self-Contained Gilbert–Varshamov Code & `Remark 27` `Ω(min(n, L))` Non-Strict LB -/

/-- Hamming distance between two Boolean vectors in `Fin m → Bool`. -/
def boolHammingDist {m : Nat} (u v : Fin m → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin m => u i ≠ v i).card

/-- Hamming ball of radius `d` centered at `u : Fin m → Bool`. -/
def boolHammingBall {m : Nat} (u : Fin m → Bool) (d : Nat) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun v : Fin m → Bool => boolHammingDist u v ≤ d

-- Helper: `boolHammingBall u d` has exact cardinality `∑_{j ≤ d} C(m, j)`.
private theorem card_boolHammingBall {m : Nat} (u : Fin m → Bool) (d : Nat) :
    (boolHammingBall u d).card =
      ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j ≤ d), Nat.choose m j := by
  classical
  let e : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun v => Finset.univ.filter fun i => u i ≠ v i
      invFun := fun S i => if i ∈ S then !u i else u i
      left_inv := fun v => by
        funext i; dsimp only; by_cases h : u i ≠ v i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at h ⊢
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, ↓reduceIte]
          exact not_not.mp h
      right_inv := fun S => by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : i ∈ S <;> simp [h] }
  have hcard_eq : (boolHammingBall u d).card =
      ((Finset.univ : Finset (Finset (Fin m))).filter fun S => S.card ≤ d).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      have hle : boolHammingDist u v ≤ d := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    · intro v₁ _ v₂ _ heq; exact e.injective heq
    · intro S hS
      refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
      have hle := (Finset.mem_filter.mp hS).2
      have hd : boolHammingDist u (e.symm S) = (e (e.symm S)).card := rfl
      rw [hd, e.apply_symm_apply]; exact hle
  rw [hcard_eq]
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1))
    (g := Finset.card) (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using Finset.card_le_univ S)))]
  have hmove : ∀ j ∈ Finset.range (m + 1),
      (∑ _S ∈ ((Finset.univ : Finset (Finset (Fin m))).filter fun S => S.card ≤ d).filter
        (fun S => S.card = j), 1) =
      if j ≤ d then Nat.choose m j else 0 := by
    intro j _
    by_cases hjd : j ≤ d
    · simp only [hjd, ↓reduceIte]
      have hflt : (((Finset.univ : Finset (Finset (Fin m))).filter fun S => S.card ≤ d).filter
          (fun S => S.card = j)) = (Finset.univ : Finset (Fin m)).powersetCard j := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        constructor
        · intro ⟨_, h2⟩; exact h2
        · intro h2; exact ⟨h2 ▸ hjd, h2⟩
      rw [hflt, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    · simp only [hjd, ↓reduceIte]
      have hemp : (((Finset.univ : Finset (Finset (Fin m))).filter fun S => S.card ≤ d).filter
          (fun S => S.card = j)) = ∅ := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ⟨h1, h2⟩; exact hjd (h2 ▸ h1)
      rw [hemp]; simp
  rw [Finset.sum_congr rfl hmove, ← Finset.sum_filter]

-- Helper: Chernoff tilting at `t = 1 / 9` proves `|Ball(m, ⌊m / 10⌋)| ^ 2 < 2 ^ m` (since `10^10 < 32 * 9^9`).
private theorem card_boolHammingBall_sq_lt {m : Nat} (hm : 1 ≤ m) (u : Fin m → Bool) :
    ((boolHammingBall u (m / 10)).card : ℝ) ^ 2 < (2 : ℝ) ^ m := by
  set d : Nat := m / 10
  have h10d : 10 * d ≤ m := Nat.mul_div_le m 10
  have hcard : ((boolHammingBall u d).card : ℝ) =
      ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j ≤ d), (Nat.choose m j : ℝ) := by
    rw [card_boolHammingBall]; push_cast; rfl
  -- `(1 / 9) ^ d * |Ball(m, d)| ≤ ∑_{j ≤ m} C(m, j) * (1 / 9) ^ j = (10 / 9) ^ m`.
  have hchern : (1 / 9 : ℝ) ^ d * ((boolHammingBall u d).card : ℝ) ≤ (10 / 9 : ℝ) ^ m := by
    rw [hcard, Finset.mul_sum]
    calc ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j ≤ d), (1 / 9 : ℝ) ^ d * (Nat.choose m j : ℝ)
        ≤ ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j ≤ d), (1 / 9 : ℝ) ^ j * (Nat.choose m j : ℝ) := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hjd : j ≤ d := (Finset.mem_filter.mp hj).2
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hjd
      _ ≤ ∑ j ∈ Finset.range (m + 1), (1 / 9 : ℝ) ^ j * (Nat.choose m j : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = ((1 / 9 : ℝ) + 1) ^ m := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
      _ = (10 / 9 : ℝ) ^ m := by norm_num
  have hball_le : ((boolHammingBall u d).card : ℝ) ≤ (9 : ℝ) ^ d * (10 / 9 : ℝ) ^ m := by
    have hmul := mul_le_mul_of_nonneg_left hchern (by positivity : (0 : ℝ) ≤ (9 : ℝ) ^ d)
    have hcan : (9 : ℝ) ^ d * (1 / 9 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_assoc, hcan, one_mul] at hmul
    exact hmul
  -- Raise to 10th power: `|Ball|^10 ≤ 9^(10 d) * (10/9)^(10 m) ≤ (10^10 / 9^9)^m < 32^m = (2^m)^5`.
  have h10 : ((boolHammingBall u d).card : ℝ) ^ 10 < ((2 : ℝ) ^ m) ^ 5 := by
    have hp10 := pow_le_pow_left₀ (Nat.cast_nonneg _) hball_le 10
    have h9le : (9 : ℝ) ^ (10 * d) ≤ (9 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) h10d
    have hnum_lt : ((10 : ℝ) ^ 10 / (9 : ℝ) ^ 9) < 32 := by norm_num
    have hpow_lt : ((10 : ℝ) ^ 10 / (9 : ℝ) ^ 9) ^ m < (32 : ℝ) ^ m :=
      pow_lt_pow_left₀ hnum_lt (by positivity) (by omega : m ≠ 0)
    have hrhs_eq : (32 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 5 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    calc ((boolHammingBall u d).card : ℝ) ^ 10
        ≤ ((9 : ℝ) ^ d * (10 / 9 : ℝ) ^ m) ^ 10 := hp10
      _ = (9 : ℝ) ^ (10 * d) * ((10 / 9 : ℝ) ^ 10) ^ m := by
            rw [mul_pow]
            congr 1
            · rw [← pow_mul, mul_comm]
            · rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (9 : ℝ) ^ m * ((10 / 9 : ℝ) ^ 10) ^ m :=
            mul_le_mul_of_nonneg_right h9le (by positivity)
      _ = ((9 : ℝ) * (10 / 9 : ℝ) ^ 10) ^ m := (mul_pow _ _ _).symm
      _ = ((10 : ℝ) ^ 10 / (9 : ℝ) ^ 9) ^ m := by congr 1; ring
      _ < (32 : ℝ) ^ m := hpow_lt
      _ = ((2 : ℝ) ^ m) ^ 5 := hrhs_eq
  -- Take 5th root: `(|Ball|^2)^5 = |Ball|^10 < (2^m)^5` implies `|Ball|^2 < 2^m`.
  by_contra hge; push Not at hge
  have hp5 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m) hge 5
  have heq : (((boolHammingBall u d).card : ℝ) ^ 2) ^ 5 = ((boolHammingBall u d).card : ℝ) ^ 10 := by
    rw [← pow_mul]
  linarith

/-- **Self-Contained Gilbert–Varshamov Binary Code (`exists_gv_binary_code`):**
For every `m ≥ 1`, there exists an explicit code `C : Fin (2 ^ (m / 2)) ↪ (Fin m → Bool)` such that
any two distinct codewords have Hamming distance strictly exceeding `m / 10`. -/
theorem exists_gv_binary_code {m : Nat} (hm : 1 ≤ m) :
    ∃ C : Fin (2 ^ (m / 2)) ↪ (Fin m → Bool),
      ∀ u v : Fin (2 ^ (m / 2)), u ≠ v → m / 10 < boolHammingDist (C u) (C v) := by
  classical
  -- Construct a maximal `(m / 10)`-separated code `M : Finset (Fin m → Bool)` by cardinality maximality.
  let IsSep (M : Finset (Fin m → Bool)) : Prop :=
    ∀ u ∈ M, ∀ v ∈ M, u ≠ v → m / 10 < boolHammingDist u v
  let validCodes : Finset (Finset (Fin m → Bool)) := Finset.univ.filter IsSep
  have hne_valid : validCodes.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image validCodes Finset.card hne_valid
  have hM_sep : IsSep M := (Finset.mem_filter.mp hM_mem).2
  -- Maximality implies the Hamming balls of radius `m / 10` around `M` cover `Finset.univ`.
  have hcover : (Finset.univ : Finset (Fin m → Bool)) ⊆ M.biUnion (fun u => boolHammingBall u (m / 10)) := by
    intro w _
    by_contra hnot
    have hfar : ∀ u ∈ M, m / 10 < boolHammingDist u w := by
      intro u hu
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩)
    have hw_not_mem : w ∉ M := fun hwm => by
      have hlt := hfar w hwm
      have h0 : boolHammingDist w w = 0 := by unfold boolHammingDist; simp
      omega
    have hsep_ins : IsSep (insert w M) := by
      intro a ha b hb hne
      rcases Finset.mem_insert.mp ha with rfl | haM <;>
      rcases Finset.mem_insert.mp hb with rfl | hbM
      · exact absurd rfl hne
      · have hsym : boolHammingDist a b = boolHammingDist b a := by
          unfold boolHammingDist; congr 1; ext i; simp [ne_comm]
        rw [hsym]; exact hfar b hbM
      · exact hfar a haM
      · exact hM_sep a haM b hbM hne
    have hins_mem : insert w M ∈ validCodes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep_ins⟩
    have hle := hM_max (insert w M) hins_mem
    rw [Finset.card_insert_of_notMem hw_not_mem] at hle
    omega
  -- Union bound: `2^m ≤ ∑_{u ∈ M} |Ball(u, m/10)| < |M| * 2^{m/2}`, hence `2^(m / 2) ≤ M.card`!
  have hM_ge : 2 ^ (m / 2) ≤ M.card := by
    have hu0 : Fin m → Bool := fun _ => false
    have hball_lt := card_boolHammingBall_sq_lt hm hu0
    have hball_eq : ∀ u : Fin m → Bool, (boolHammingBall u (m / 10)).card =
        (boolHammingBall hu0 (m / 10)).card := fun u => by
      rw [card_boolHammingBall, card_boolHammingBall]
    have hcov_card : 2 ^ m ≤ M.card * (boolHammingBall hu0 (m / 10)).card := by
      calc 2 ^ m
          = (Finset.univ : Finset (Fin m → Bool)).card := by simp
        _ ≤ (M.biUnion (fun u => boolHammingBall u (m / 10))).card := Finset.card_le_card hcover
        _ ≤ ∑ u ∈ M, (boolHammingBall u (m / 10)).card := Finset.card_biUnion_le
        _ = ∑ _u ∈ M, (boolHammingBall hu0 (m / 10)).card := Finset.sum_congr rfl fun u _ => hball_eq u
        _ = M.card * (boolHammingBall hu0 (m / 10)).card := by rw [Finset.sum_const, smul_eq_mul]
    have hcov_r : ((2 : ℝ) ^ m) ^ 2 ≤ (M.card : ℝ) ^ 2 * ((boolHammingBall hu0 (m / 10)).card : ℝ) ^ 2 := by
      have h1 : (2 : ℝ) ^ m ≤ (M.card : ℝ) * ((boolHammingBall hu0 (m / 10)).card : ℝ) := by
        exact_mod_cast hcov_card
      calc ((2 : ℝ) ^ m) ^ 2
          ≤ ((M.card : ℝ) * ((boolHammingBall hu0 (m / 10)).card : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
        _ = (M.card : ℝ) ^ 2 * ((boolHammingBall hu0 (m / 10)).card : ℝ) ^ 2 := mul_pow _ _ 2
    have hM_sq_gt : (2 : ℝ) ^ m < (M.card : ℝ) ^ 2 := by
      have hpos_m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hM_pos : 0 < (M.card : ℝ) := by
        by_contra hle; push Not at hle
        have hM0 : (M.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        rw [hM0, zero_pow (by norm_num), zero_mul] at hcov_r
        nlinarith [sq_pos_of_pos hpos_m]
      have hlt := mul_lt_mul_of_pos_left hball_lt (sq_pos_of_pos hM_pos)
      nlinarith
    have h2div : ((2 ^ (m / 2) : Nat) : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
      push_cast; rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega : m / 2 * 2 ≤ m)
    have hlt_r : ((2 ^ (m / 2) : Nat) : ℝ) < (M.card : ℝ) := by
      nlinarith [sq_nonneg ((M.card : ℝ) - ((2 ^ (m / 2) : Nat) : ℝ))]
    exact Nat.le_of_lt (by exact_mod_cast hlt_r)
  -- Extract an injection `Fin (2 ^ (m / 2)) ↪ M ↪ (Fin m → Bool)`.
  let eM : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (by simp)).symm
  let emb : Fin (2 ^ (m / 2)) ↪ (Fin m → Bool) :=
    { toFun := fun i => (eM ⟨i.1, Nat.lt_of_lt_of_le i.isLt hM_ge⟩).1
      inj' := fun a b hab => by
        have hsub : eM ⟨a.1, Nat.lt_of_lt_of_le a.isLt hM_ge⟩ =
            eM ⟨b.1, Nat.lt_of_lt_of_le b.isLt hM_ge⟩ := Subtype.ext hab
        have hfin := eM.injective hsub
        exact Fin.ext (by simpa using congrArg Fin.val hfin) }
  refine ⟨emb, fun u v hne => hM_sep _ (eM _).2 _ (eM _).2 (fun h => hne (emb.injective h))⟩

-- Helper: turnstile stream inserting `x 0 = 1` and `C y` on coordinates `1 .. m`.
private def aliceEqStream {n m : Nat} (hm : m + 1 ≤ n) (c : Fin m → Bool) : TurnstileStream n :=
  ⟨⟨0, by omega⟩, true⟩ ::
    ((List.finRange m).filter (fun j => c j)).map (fun j => ⟨⟨j.1 + 1, by omega⟩, true⟩)

-- Helper: turnstile stream subtracting `C y'` on coordinates `1 .. m`.
private def bobEqStream {n m : Nat} (hm : m + 1 ≤ n) (c : Fin m → Bool) : TurnstileStream n :=
  ((List.finRange m).filter (fun j => c j)).map (fun j => ⟨⟨j.1 + 1, by omega⟩, false⟩)

-- Exact frequency vector of `aliceEqStream hm c ++ bobEqStream hm c'`.
private theorem freqVec_alice_bob_eq {n m : Nat} (hm : m + 1 ≤ n) (c c' : Fin m → Bool) :
    (aliceEqStream hm c ++ bobEqStream hm c').length ≤ 2 * m + 1 ∧
    ∀ i : Fin n, freqVec (aliceEqStream hm c ++ bobEqStream hm c') i =
      if i.1 = 0 then 1
      else if h : i.1 - 1 < m then
        (if c ⟨i.1 - 1, h⟩ then (1 : Int) else 0) - (if c' ⟨i.1 - 1, h⟩ then (1 : Int) else 0)
      else 0 := by
  have hlen : (aliceEqStream hm c ++ bobEqStream hm c').length ≤ 2 * m + 1 := by
    unfold aliceEqStream bobEqStream
    rw [List.length_append, List.length_cons, List.length_map, List.length_map]
    have h1 : ((List.finRange m).filter (fun j => c j)).length ≤ m := by
      simpa using List.length_filter_le (fun j : Fin m => c j) (List.finRange m)
    have h2 : ((List.finRange m).filter (fun j => c' j)).length ≤ m := by
      simpa using List.length_filter_le (fun j : Fin m => c' j) (List.finRange m)
    omega
  refine ⟨hlen, fun i => ?_⟩
  obtain ⟨_, hdecomp⟩ := freqVec_eq_pos_sub_neg (aliceEqStream hm c ++ bobEqStream hm c')
  rw [hdecomp i]
  have hpos_eq : posSubstream (aliceEqStream hm c ++ bobEqStream hm c') =
      (⟨0, by omega⟩ : Fin n) ::
        ((List.finRange m).filter (fun j => c j)).map (fun j => (⟨j.1 + 1, by omega⟩ : Fin n)) := by
    unfold posSubstream aliceEqStream bobEqStream
    rw [List.filter_append, List.filter_cons]; simp only [↓reduceIte]
    rw [List.filter_map, List.filter_map]
    have h1 : ((List.finRange m).filter fun j => c j).filter
        ((fun u : TurnstileUpdate n => u.isAdd) ∘ fun j : Fin m => ⟨⟨j.1 + 1, by omega⟩, true⟩) =
        (List.finRange m).filter fun j => c j := List.filter_eq_self.mpr fun _ _ => rfl
    have h2 : ((List.finRange m).filter fun j => c' j).filter
        ((fun u : TurnstileUpdate n => u.isAdd) ∘ fun j : Fin m => ⟨⟨j.1 + 1, by omega⟩, false⟩) =
        [] := List.filter_eq_nil_iff.mpr fun _ _ => by simp
    rw [h1, h2, List.map_nil, List.append_nil, List.map_cons, List.map_map]; rfl
  have hneg_eq : negSubstream (aliceEqStream hm c ++ bobEqStream hm c') =
      ((List.finRange m).filter (fun j => c' j)).map (fun j => (⟨j.1 + 1, by omega⟩ : Fin n)) := by
    unfold negSubstream aliceEqStream bobEqStream
    rw [List.filter_append, List.filter_cons]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.filter_map, List.filter_map]
    have h1 : ((List.finRange m).filter fun j => c j).filter
        ((fun u : TurnstileUpdate n => !u.isAdd) ∘ fun j : Fin m => ⟨⟨j.1 + 1, by omega⟩, true⟩) =
        [] := List.filter_eq_nil_iff.mpr fun _ _ => by simp
    have h2 : ((List.finRange m).filter fun j => c' j).filter
        ((fun u : TurnstileUpdate n => !u.isAdd) ∘ fun j : Fin m => ⟨⟨j.1 + 1, by omega⟩, false⟩) =
        (List.finRange m).filter fun j => c' j := List.filter_eq_self.mpr fun _ _ => rfl
    rw [h1, h2, List.map_nil, List.nil_append, List.map_map]; rfl
  -- Helper: count of `i : Fin n` in `((List.finRange m).filter f).map (fun j => ⟨j.1 + 1, _⟩)`.
  have hcnt_shift : ∀ (f : Fin m → Bool),
      insertCount (((List.finRange m).filter f).map (fun j => (⟨j.1 + 1, by omega⟩ : Fin n))) i =
        if h : 0 < i.1 ∧ i.1 - 1 < m then (if f ⟨i.1 - 1, h.2⟩ then 1 else 0) else 0 := by
    intro f
    unfold insertCount; rw [List.count_eq_length_filter, List.filter_map]
    dsimp only [Function.comp_def]
    by_cases h : 0 < i.1 ∧ i.1 - 1 < m
    · simp only [h.1, h.2, and_self, ↓reduceDIte]
      have hnd := ((List.nodup_finRange m).filter f).filter
        (fun j : Fin m => ((⟨j.1 + 1, by omega⟩ : Fin n) == i))
      by_cases hf : f ⟨i.1 - 1, h.2⟩ = true
      · simp only [hf, ↓reduceIte]
        have hmem : ∀ a : Fin m, a ∈ ((List.finRange m).filter f).filter
            (fun j : Fin m => ((⟨j.1 + 1, by omega⟩ : Fin n) == i)) ↔ a = ⟨i.1 - 1, h.2⟩ := by
          intro a; simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
          constructor
          · intro ⟨_, heq⟩
            have hv : a.1 + 1 = i.1 := by simpa using congrArg Fin.val heq
            exact Fin.ext (by dsimp; omega)
          · intro heq; subst heq; exact ⟨hf, Fin.ext (by dsimp; omega)⟩
        cases hl : ((List.finRange m).filter f).filter
            (fun j : Fin m => ((⟨j.1 + 1, by omega⟩ : Fin n) == i)) with
        | nil => have := (hmem ⟨i.1 - 1, h.2⟩).mpr rfl; rw [hl] at this; simp at this
        | cons a rest =>
            have ha : a = ⟨i.1 - 1, h.2⟩ := (hmem a).mp (by rw [hl]; simp)
            subst ha
            cases rest with
            | nil => rfl
            | cons b bs =>
                have hb : b = ⟨i.1 - 1, h.2⟩ := (hmem b).mp (by rw [hl]; simp)
                subst hb; rw [hl] at hnd
                exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hnd).1
      · have hff : f ⟨i.1 - 1, h.2⟩ = false := Bool.eq_false_iff.mpr hf
        simp only [hff, Bool.false_eq_true, ↓reduceIte]
        rw [List.length_eq_zero_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro a ha; have hfa := (List.mem_filter.mp ha).2
        simp only [beq_iff_eq]; intro heq
        have hv : a.1 + 1 = i.1 := by simpa using congrArg Fin.val heq
        have ha_eq : a = ⟨i.1 - 1, h.2⟩ := Fin.ext (by dsimp; omega)
        subst ha_eq; exact hf hfa
    · simp only [h, ↓reduceDIte]
      rw [List.length_eq_zero_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro a _; simp only [beq_iff_eq]; intro heq
      have hv : a.1 + 1 = i.1 := by simpa using congrArg Fin.val heq
      exact h ⟨by omega, by have := a.isLt; omega⟩
  rw [hpos_eq, hneg_eq]
  have hcons : insertCount ((⟨0, by omega⟩ : Fin n) ::
      ((List.finRange m).filter (fun j => c j)).map (fun j => (⟨j.1 + 1, by omega⟩ : Fin n))) i =
      (if i.1 = 0 then 1 else 0) +
        insertCount (((List.finRange m).filter (fun j => c j)).map (fun j => (⟨j.1 + 1, by omega⟩ : Fin n))) i := by
    unfold insertCount; rw [List.count_cons]
    by_cases h0 : i.1 = 0
    · have : (⟨0, by omega⟩ : Fin n) = i := Fin.ext h0.symm
      simp [this, h0, add_comm]
    · have : (⟨0, by omega⟩ : Fin n) ≠ i := fun h => h0 (congrArg Fin.val h).symm
      simp [this, h0]
  rw [hcons, hcnt_shift c, hcnt_shift c']
  by_cases h0 : i.1 = 0
  · simp [h0]
  · have hpos_i : 0 < i.1 := by omega
    by_cases hlt : i.1 - 1 < m
    · simp only [h0, hlt, hpos_i, and_self, ↓reduceIte, ↓reduceDIte, zero_add]
      cases c ⟨i.1 - 1, hlt⟩ <;> cases c' ⟨i.1 - 1, hlt⟩ <;> decide
    · simp [h0, hlt]

/-- **`Remark 27` (Non-Strict Turnstile `ε-ℓ_2` Heavy Hitters `Ω(min(n, L))` Lower Bound):**
For EVERY `n ≥ 11`, `L ≥ 21`, and EVERY `0 < ε < 1` (covering both the large-`ε` Equality/GV-code
regime `√(10 / m) < ε < 1` AND the small-`ε` binary-reconstruction regime `0 < ε ≤ √(10 / m)`),
every deterministic 1-pass `S`-bit turnstile streaming algorithm `A` solving `ε-ℓ_2`-heavy hitters
on all length-`≤ L` non-strict turnstile streams over `Fin n` satisfies:
`min (n - 1) ((L - 1) / 2) / 10 ≤ S` (hence `S = Ω(min(n, L))`).
Contrasted with `kpw21_theorem26_and_remark27_upper_bound` (`O((L/ε)^{2/3})` words for `ℓ_∞/ℓ_2`
and strict turnstile heavy hitters) and `LNW14LinearSketchCollapseCore.insertionOnly_vs_turnstile_gap`. -/
theorem kpw21_remark27_nonstrict_hh_lb {n L S : Nat} {ε : ℝ}
    (hn : 11 ≤ n) (hL : 21 ≤ L) (hε0 : 0 < ε) (hε1 : ε < 1)
    (A : DetMultiPassStreamAlgo (TurnstileUpdate n) (Finset (Fin n)) S)
    (hA : ∀ σ : TurnstileStream n, σ.length ≤ L → ∀ i : Fin n,
      i ∈ A.eval 1 σ ↔ IsL2HeavyHitter ε (fun j => (freqVec σ j : ℝ)) i) :
    min (n - 1) ((L - 1) / 2) / 10 ≤ S := by
  set m : Nat := min (n - 1) ((L - 1) / 2)
  set s : Nat := m / 10
  have hm10 : 10 ≤ m := by omega
  have hs1 : 1 ≤ s := by omega
  have hm_n : m + 1 ≤ n := by omega
  have h2m_L : 2 * m + 1 ≤ L := by omega
  have hs1_pos : (0 : ℝ) < ((s + 1 : Nat) : ℝ) := by positivity
  by_cases hregime : (1 : ℝ) / ((s + 1 : Nat) : ℝ) < ε ^ 2
  · -- Regime 1 (Large `ε`: `ε^2 > 1 / (s + 1)`): Gilbert–Varshamov Equality reduction (`m / 2 ≤ S`).
    obtain ⟨C, hC_dist⟩ := exists_gv_binary_code (by omega : 1 ≤ m)
    -- Map `y : Fin (2 ^ (m / 2))` to Alice's state `A.runPass A.init (aliceEqStream hm_n (C y))`.
    let aliceState : Fin (2 ^ (m / 2)) → (Fin S → Bool) :=
      fun y => A.runPass A.init (aliceEqStream hm_n (C y))
    have hinj : Function.Injective aliceState := by
      intro y₁ y₂ hst
      by_contra hne
      -- Running Bob's suffix `bobEqStream hm_n (C y₁)` from equal states produces identical outputs.
      have heval_eq : A.eval 1 (aliceEqStream hm_n (C y₁) ++ bobEqStream hm_n (C y₁)) =
          A.eval 1 (aliceEqStream hm_n (C y₂) ++ bobEqStream hm_n (C y₁)) := by
        unfold DetMultiPassStreamAlgo.eval DetMultiPassStreamAlgo.runPasses
        rw [A.runPass_append, A.runPass_append]
        exact congrArg (fun q => A.decode (A.runPass q (bobEqStream hm_n (C y₁)))) hst
      obtain ⟨hlen1, hf1⟩ := freqVec_alice_bob_eq hm_n (C y₁) (C y₁)
      obtain ⟨hlen2, hf2⟩ := freqVec_alice_bob_eq hm_n (C y₂) (C y₁)
      -- On `(y₁, y₁)`: `freqVec = e_0`, so `0` IS an `ε`-heavy hitter (`1 ≥ ε^2 * 1`).
      have h0_in : (⟨0, by omega⟩ : Fin n) ∈
          A.eval 1 (aliceEqStream hm_n (C y₁) ++ bobEqStream hm_n (C y₁)) := by
        rw [hA _ (hlen1.trans h2m_L)]
        unfold IsL2HeavyHitter freqL2Sq
        have hl2 :
            ∑ j : Fin n,
              (freqVec (aliceEqStream hm_n (C y₁) ++ bobEqStream hm_n (C y₁)) j : ℝ) ^ 2 = 1 := by
          rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
          · rw [hf1]; simp
          · intro j _ hjne
            have hj0 : j.1 ≠ 0 := fun h => hjne (Fin.ext h)
            rw [hf1]; simp [hj0]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hf0 : freqVec (aliceEqStream hm_n (C y₁) ++ bobEqStream hm_n (C y₁)) ⟨0, by omega⟩ = 1 := by
          simpa using hf1 ⟨0, by omega⟩
        dsimp only; rw [hl2, hf0]; simp only [mul_one, Int.cast_one, one_pow]; nlinarith
      -- On `(y₂, y₁)`: `‖freqVec‖_2^2 ≥ 1 + (s + 1) > s + 1`, so `ε^2 * ‖freqVec‖_2^2 > 1 = x_0^2`.
      rw [heval_eq, hA _ (hlen2.trans h2m_L)] at h0_in
      unfold IsL2HeavyHitter at h0_in
      have hdist_gt : m / 10 < boolHammingDist (C y₂) (C y₁) := hC_dist y₂ y₁ (Ne.symm hne)
      have hl2_gt : ((s + 1 : Nat) : ℝ) <
          freqL2Sq (fun j => (freqVec (aliceEqStream hm_n (C y₂) ++ bobEqStream hm_n (C y₁)) j : ℝ)) := by
        unfold freqL2Sq
        let emb : Fin m → Fin n := fun j => ⟨j.1 + 1, by omega⟩
        have hemb_inj : Function.Injective emb := fun a b h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp only [emb] at this; omega)
        have hsum_ge : (1 : ℝ) + (boolHammingDist (C y₂) (C y₁) : ℝ) ≤
            ∑ j : Fin n,
              (freqVec (aliceEqStream hm_n (C y₂) ++ bobEqStream hm_n (C y₁)) j : ℝ) ^ 2 := by
          let Simg : Finset (Fin n) :=
            insert ⟨0, by omega⟩ ((Finset.univ.filter fun j : Fin m => C y₂ j ≠ C y₁ j).image emb)
          have h0_not : (⟨0, by omega⟩ : Fin n) ∉
              (Finset.univ.filter fun j : Fin m => C y₂ j ≠ C y₁ j).image emb := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
            have := congrArg Fin.val hj; dsimp only [emb] at this; omega
          have hsum_img : ∑ j ∈ Simg,
              (freqVec (aliceEqStream hm_n (C y₂) ++ bobEqStream hm_n (C y₁)) j : ℝ) ^ 2 =
              1 + (boolHammingDist (C y₂) (C y₁) : ℝ) := by
            dsimp only [Simg]
            rw [Finset.sum_insert h0_not, hf2 ⟨0, by omega⟩]
            simp only [↓reduceIte, Int.cast_one, one_pow]
            rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
            have hones : ∑ j ∈ (Finset.univ.filter fun j : Fin m => C y₂ j ≠ C y₁ j),
                (freqVec (aliceEqStream hm_n (C y₂) ++ bobEqStream hm_n (C y₁)) (emb j) : ℝ) ^ 2 =
                ∑ _j ∈ (Finset.univ.filter fun j : Fin m => C y₂ j ≠ C y₁ j), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hne_c : C y₂ j ≠ C y₁ j := (Finset.mem_filter.mp hj).2
              rw [hf2 (emb j)]; dsimp only [emb]
              have hne0 : j.1 + 1 ≠ 0 := by omega
              have hsub : j.1 + 1 - 1 = j.1 := by omega
              simp only [hne0, ↓reduceIte, hsub, j.isLt, ↓reduceDIte]
              cases h1 : C y₂ j <;> cases h2 : C y₁ j <;> simp [h1, h2] at hne_c ⊢
            rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
          rw [← hsum_img]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        have hdm : ((s + 1 : Nat) : ℝ) < (1 : ℝ) + (boolHammingDist (C y₂) (C y₁) : ℝ) := by
          have hnat : s + 1 < 1 + boolHammingDist (C y₂) (C y₁) := by omega
          exact_mod_cast hnat
        linarith
      have hf2_0 : freqVec (aliceEqStream hm_n (C y₂) ++ bobEqStream hm_n (C y₁)) ⟨0, by omega⟩ = 1 := by
        simpa using hf2 ⟨0, by omega⟩
      dsimp only at h0_in; rw [hf2_0] at h0_in; simp only [Int.cast_one, one_pow] at h0_in
      have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
      have hprod : 1 < ε ^ 2 *
          freqL2Sq (fun j => (freqVec (aliceEqStream hm_n (C y₂) ++ bobEqStream hm_n (C y₁)) j : ℝ)) := by
        have h1 : 1 < ε ^ 2 * ((s + 1 : Nat) : ℝ) := by
          have := mul_lt_mul_of_pos_right hregime hs1_pos
          rwa [show (1 : ℝ) / ((s + 1 : Nat) : ℝ) * ((s + 1 : Nat) : ℝ) = 1 by
            field_simp [hs1_pos.ne']] at this
        have h2 := mul_lt_mul_of_pos_left hl2_gt hε2_pos
        linarith
      linarith
    -- Cardinality pigeonhole: `2 ^ (m / 2) ≤ 2 ^ S`, so `m / 10 ≤ m / 2 ≤ S`.
    have hcard := Fintype.card_le_of_injective aliceState hinj
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hcard
    have hle : m / 2 ≤ S := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard
    omega
  · -- Regime 2 (Small `ε`: `ε^2 ≤ 1 / (s + 1)`): exact recovery of all `2 ^ s` binary vectors
    -- anchored with a `+1` item on coordinate `s` so `1 ≤ ‖x‖_2^2 ≤ s + 1`.
    push Not at hregime
    have hs_n : s ≤ n := by omega
    let mkStream : (Fin s → Bool) → TurnstileStream n := fun v =>
      ⟨⟨s, by omega⟩, true⟩ ::
        ((List.finRange s).filter (fun j => v j)).map (fun j => ⟨⟨j.1, by omega⟩, true⟩)
    let stOf : (Fin s → Bool) → (Fin S → Bool) := fun v => A.runPasses 1 (mkStream v)
    have hinj : Function.Injective stOf := by
      intro v₁ v₂ hst
      have heval_eq : A.eval 1 (mkStream v₁) = A.eval 1 (mkStream v₂) := congrArg A.decode hst
      have hfv : ∀ (v : Fin s → Bool) (i : Fin n),
          freqVec (mkStream v) i =
            if h : i.1 < s then (if v ⟨i.1, h⟩ then 1 else 0)
            else if i.1 = s then 1 else 0 := by
        intro v i
        obtain ⟨_, hdec⟩ := freqVec_eq_pos_sub_neg (mkStream v)
        rw [hdec i]
        have hpos : posSubstream (mkStream v) = ⟨s, by omega⟩ :: activeItems hs_n v := by
          unfold posSubstream mkStream activeItems
          simp only [List.filter_cons, ↓reduceIte, List.map_cons, List.filter_map]
          congr 1
          have h1 : ((List.finRange s).filter (fun j => v j)).filter
              ((fun u : TurnstileUpdate n => u.isAdd) ∘
                fun j : Fin s => ⟨⟨j.1, by omega⟩, true⟩) =
              (List.finRange s).filter (fun j => v j) := List.filter_eq_self.mpr fun _ _ => rfl
          rw [h1, List.map_map]; rfl
        have hneg : negSubstream (mkStream v) = [] := by
          unfold negSubstream mkStream
          simp only [List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.filter_map]
          have h1 : ((List.finRange s).filter (fun j => v j)).filter
              ((fun u : TurnstileUpdate n => !u.isAdd) ∘
                fun j : Fin s => ⟨⟨j.1, by omega⟩, true⟩) = [] :=
            List.filter_eq_nil_iff.mpr fun _ _ => by simp
          rw [h1]; rfl
        rw [hpos, hneg]
        change ((insertCount (⟨s, by omega⟩ :: activeItems hs_n v) i : Int) -
          (insertCount ([] : List (Fin n)) i : Int)) = _
        have hcons : insertCount (⟨s, by omega⟩ :: activeItems hs_n v) i =
            (if (⟨s, by omega⟩ : Fin n) = i then 1 else 0) + insertCount (activeItems hs_n v) i := by
          unfold insertCount; rw [List.count_cons]
          by_cases h : (⟨s, by omega⟩ : Fin n) = i <;> simp [h, beq_iff_eq, add_comm]
        rw [hcons, insertCount_activeItems]
        dsimp only [insertCount]; simp only [List.count_nil, Nat.cast_zero, sub_zero]
        by_cases hlt : i.1 < s
        · have hne : (⟨s, by omega⟩ : Fin n) ≠ i := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hlt, hne]
        · by_cases heq : i.1 = s
          · have hfeq : (⟨s, by omega⟩ : Fin n) = i := Fin.ext heq.symm
            simp [heq, hfeq]
          · have hne : (⟨s, by omega⟩ : Fin n) ≠ i := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [hlt, heq, hne]
      have hlen : ∀ v : Fin s → Bool, (mkStream v).length ≤ L := fun v => by
        unfold mkStream; simp only [List.length_cons, List.length_map]
        have : ((List.finRange s).filter (fun j => v j)).length ≤ s := by
          simpa using List.length_filter_le (fun j : Fin s => v j) (List.finRange s)
        omega
      -- Every `j : Fin s` satisfies `j ∈ A.eval 1 (mkStream v) ↔ v j = true`.
      have hrec : ∀ (v : Fin s → Bool) (j : Fin s),
          (⟨j.1, by omega⟩ : Fin n) ∈ A.eval 1 (mkStream v) ↔ v j = true := by
        intro v j
        rw [hA (mkStream v) (hlen v)]
        unfold IsL2HeavyHitter
        have hl2_ge1 : (1 : ℝ) ≤ freqL2Sq (fun i => (freqVec (mkStream v) i : ℝ)) := by
          unfold freqL2Sq
          have hs_term : (freqVec (mkStream v) ⟨s, by omega⟩ : ℝ) ^ 2 ≤
              ∑ i : Fin n, (freqVec (mkStream v) i : ℝ) ^ 2 :=
            Finset.single_le_sum (f := fun i : Fin n => (freqVec (mkStream v) i : ℝ) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨s, by omega⟩ : Fin n))
          rw [hfv v ⟨s, by omega⟩] at hs_term
          simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Int.cast_one, one_pow] at hs_term
          exact hs_term
        have hl2_le : freqL2Sq (fun i => (freqVec (mkStream v) i : ℝ)) ≤ ((s + 1 : Nat) : ℝ) := by
          unfold freqL2Sq
          have hsub : ∑ i : Fin n, (freqVec (mkStream v) i : ℝ) ^ 2 =
              ∑ i ∈ (Finset.univ.filter fun i : Fin n => i.1 < s + 1),
                (freqVec (mkStream v) i : ℝ) ^ 2 := by
            symm; apply Finset.sum_subset (Finset.subset_univ _)
            intro i _ hnot
            have hge : ¬(i.1 < s + 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rw [hfv v i]
            have h1 : ¬(i.1 < s) := by omega
            have h2 : i.1 ≠ s := by omega
            simp [h1, h2]
          rw [hsub]
          calc ∑ i ∈ (Finset.univ.filter fun i : Fin n => i.1 < s + 1),
                  (freqVec (mkStream v) i : ℝ) ^ 2
              ≤ ∑ _i ∈ (Finset.univ.filter fun i : Fin n => i.1 < s + 1), (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  rw [hfv v i]
                  by_cases hlt : i.1 < s
                  · simp only [hlt, ↓reduceDIte]
                    cases v ⟨i.1, hlt⟩ <;> norm_num
                  · simp only [hlt, ↓reduceDIte]
                    split_ifs <;> norm_num
            _ = ((Finset.univ.filter fun i : Fin n => i.1 < s + 1).card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ = ((s + 1 : Nat) : ℝ) := by
                  have himg : (Finset.univ.filter fun i : Fin n => i.1 < s + 1) =
                      Finset.univ.image (fun a : Fin (s + 1) => (⟨a.1, by omega⟩ : Fin n)) := by
                    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                    constructor
                    · intro hlt; exact ⟨⟨i.1, hlt⟩, rfl⟩
                    · rintro ⟨a, rfl⟩; exact a.isLt
                  have hinj_emb : Function.Injective (fun a : Fin (s + 1) => (⟨a.1, by omega⟩ : Fin n)) :=
                    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
                  rw [himg, Finset.card_image_of_injective _ hinj_emb,
                    Finset.card_univ, Fintype.card_fin]
        have hfj := hfv v ⟨j.1, by omega⟩
        simp only [j.isLt, ↓reduceDIte] at hfj
        dsimp only; rw [hfj]
        have hε2s : ε ^ 2 * ((s + 1 : Nat) : ℝ) ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_right hregime hs1_pos.le
          rwa [show (1 : ℝ) / ((s + 1 : Nat) : ℝ) * ((s + 1 : Nat) : ℝ) = 1 by
            field_simp [hs1_pos.ne']] at h1
        cases hvj : v j
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0),
            iff_false]
          have hpos : 0 < ε ^ 2 * freqL2Sq (fun i => (freqVec (mkStream v) i : ℝ)) :=
            mul_pos (sq_pos_of_pos hε0) (by linarith)
          linarith
        · simp only [↓reduceIte, Int.cast_one, one_pow, iff_true]
          have hmul := mul_le_mul_of_nonneg_left hl2_le (sq_nonneg ε)
          linarith
      funext j
      have hiff := (hrec v₁ j).symm.trans ((by rw [heval_eq] : _ ↔ _).trans (hrec v₂ j))
      cases h1 : v₁ j <;> cases h2 : v₂ j <;> simp [h1, h2] at hiff ⊢
    have hcard := Fintype.card_le_of_injective stOf hinj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

end Theorem26AndRemark27

end PNP.KPW21LRAAndTurnstileBoundsTheorem
