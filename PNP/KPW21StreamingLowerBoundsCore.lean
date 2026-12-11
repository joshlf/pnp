/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.KPW21MostlyDisjDirectSumCore

/-!
# Streaming, Heavy-Hitter, and Linear-Sketching Lower Bounds from `MostlyDISJ` (`KPW '21` §§4–5)

This module formalizes the streaming-to-communication reduction, deterministic nonnegative linear
sketching lower bound, and multi-pass `ε-ℓ_p` heavy-hitter, `F_p`-estimation, and Zipfian streaming
lower bounds of Akshay Kamath, Eric Price, and David P. Woodruff, *A Simple Proof of a New Set
Disjointness with Applications to Data Streams*, CCC 2021
(`https://doi.org/10.4230/LIPIcs.CCC.2021.37`) and `arXiv:2105.11338v1`
(`https://doi.org/10.48550/arXiv.2105.11338`), together with explicit falsification witnesses and
repaired proofs for the boundary and Zipfian range gaps:

1. **Clocked `Type 0` Multi-Pass Streaming Machines & NIH Protocol Reduction (Section 1):**
   - `DetMultiPassStreamAlgo`, `RandMultiPassStreamAlgo`, and the exact reduction
     `streamAlgoToNIHProto` (`C = r * k * S`, `streamAlgoToNIHProto_evalOutDist`) mapping any
     `r`-pass `S`-bit streaming algorithm directly into a `PubCoinProtocol k α`.
2. **Nonnegative Deterministic Linear Sketching `Ω(n)` Lower Bound (`Theorem 20`, Section 2):**
   - `kpw21_theorem20_nonneg_linear_sketch_lb`: proves `n ≤ 4 * r` for every `0 < ε ≤ 1 / 2` and
     `2 ≤ n` via orthonormal projection onto `(ker M)ᗮ`, handling the `w = 0` (`v = e_{i*}`)
     degeneracy by shifting with `e_{j₀}` (`j₀ ≠ i*`).
3. **Repaired `r`-Pass `ε-ℓ_p` Heavy Hitters (`Theorems 21–22`) & `F_p` Estimation (`Theorem 2`,
   Sections 3–4):**
   - Explicit boundary counterexample at `ε = n^{-1/p}` (`kpw21_e6_lp_hh_boundary_counterexample`).
   - Repaired `2 n`-padded reduction (`l = ⌈ε (6 n)^{1/p}⌉`, `k = 2 l`, strict `ε > n^{-1/p}`)
     proving `kpw21_theorem21_lp_heavy_hitters_lb` and deterministic `kpw21_theorem22_det_lp_hh_lb`.
   - Multiplicative `(1 ± ε)` `F_p`-estimation lower bound for `p ≥ 2`
     (`kpw21_theorem2_fp_estimation_lb`).
4. **Repaired Zipfian / Power-Law `ε-ℓ_p` Heavy Hitters (`Theorem 24`, Section 5):**
   - Explicit `2 ^ p > 2` witness (`kpw21_e6_zipf_two_pow_p_witness`) and repaired upper range
     `ε ^ p ≤ (3 + 2 ^ p * (harmSum (p * ζ) n - 1))⁻¹` (`kpw21_theorem24_zipfian_hh_lb`).
-/

set_option autoImplicit false

namespace PNP.KPW21StreamingLowerBoundsCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.KPW21CleanProtocolDisjointnessCore
open PNP.KPW21MostlyDisjDirectSumCore

/-! ## Section 1: Clocked Multi-Pass Streaming Machines & NIH Communication Reduction -/

section StreamingModelAndReduction

/-- Clocked `Type 0` deterministic `S`-bit multi-pass streaming algorithm over item type `Item`
with output type `Out`. -/
structure DetMultiPassStreamAlgo (Item Out : Type) (S : Nat) where
  -- Initial `S`-bit memory state.
  init : Fin S → Bool
  -- Deterministic per-item state transition function.
  step : (Fin S → Bool) → Item → (Fin S → Bool)
  -- Final output decoder from the `S`-bit state.
  decode : (Fin S → Bool) → Out

/-- Run one streaming pass of `A` over item list `σ` starting from state `q`. -/
def DetMultiPassStreamAlgo.runPass {Item Out : Type} {S : Nat}
    (A : DetMultiPassStreamAlgo Item Out S) (q : Fin S → Bool) (σ : List Item) :
    Fin S → Bool :=
  σ.foldl A.step q

/-- Running `runPass` over a concatenated stream composes transitions. -/
theorem DetMultiPassStreamAlgo.runPass_append {Item Out : Type} {S : Nat}
    (A : DetMultiPassStreamAlgo Item Out S) (q : Fin S → Bool) (σ₁ σ₂ : List Item) :
    A.runPass q (σ₁ ++ σ₂) = A.runPass (A.runPass q σ₁) σ₂ := by
  simp [DetMultiPassStreamAlgo.runPass, List.foldl_append]

/-- Run `r` sequential passes of `A` over stream `σ` starting from `A.init`. -/
def DetMultiPassStreamAlgo.runPasses {Item Out : Type} {S : Nat}
    (A : DetMultiPassStreamAlgo Item Out S) : Nat → List Item → (Fin S → Bool)
  | 0, _ => A.init
  | r + 1, σ => A.runPass (A.runPasses r σ) σ

/-- Output of deterministic `r`-pass algorithm `A` on stream `σ`. -/
def DetMultiPassStreamAlgo.eval {Item Out : Type} {S : Nat}
    (A : DetMultiPassStreamAlgo Item Out S) (r : Nat) (σ : List Item) : Out :=
  A.decode (A.runPasses r σ)

/-- Clocked `Type 0` randomized `S`-bit multi-pass streaming algorithm (finite public coin `Coin`
selecting a deterministic `S`-bit streaming machine). -/
structure RandMultiPassStreamAlgo (Item Out : Type) (S : Nat) where
  -- Finite coin space of the randomized streaming algorithm.
  Coin : Type
  -- `Fintype` instance on `Coin`.
  [coinFintype : Fintype Coin]
  -- `Nonempty` instance on `Coin`.
  [coinNonempty : Nonempty Coin]
  -- Probability distribution over coins.
  coinDist : ProbDist Coin
  -- Deterministic `S`-bit streaming machine indexed by each coin outcome.
  algo : Coin → DetMultiPassStreamAlgo Item Out S

attribute [instance] RandMultiPassStreamAlgo.coinFintype RandMultiPassStreamAlgo.coinNonempty

/-- Output distribution of randomized `r`-pass algorithm `A` on stream `σ`. -/
noncomputable def RandMultiPassStreamAlgo.evalDist {Item Out : Type} {S : Nat}
    [Fintype Out] (A : RandMultiPassStreamAlgo Item Out S) (r : Nat) (σ : List Item) :
    ProbDist Out :=
  open Classical in
  mapProbDist (fun c => (A.algo c).eval r σ) A.coinDist

/-- Embed a deterministic `S`-bit streaming algorithm as a 1-coin randomized algorithm. -/
noncomputable def DetMultiPassStreamAlgo.toRand {Item Out : Type} {S : Nat}
    (A : DetMultiPassStreamAlgo Item Out S) : RandMultiPassStreamAlgo Item Out S where
  Coin := PUnit
  coinDist := diracProbDist PUnit.unit
  algo _ := A

/-- Assemble the `k`-player stream `pad ++ chunk 0 (x 0) ++ ... ++ chunk (k - 1) (x (k - 1))`. -/
def assemblePlayerStream {k : Nat} {Item α : Type}
    (pad : List Item) (chunk : Fin k → α → List Item) (x : Fin k → α) : List Item :=
  pad ++ (List.finRange k).flatMap (fun i => chunk i (x i))

-- Helper: state reached by deterministic machine `M` after processing `slot` player turns
-- (i.e. `slot / k` full passes plus players `0 .. (slot % k) - 1`, where player `0` prepends `pad`).
private def streamSlotState {k S : Nat} {Item Out α : Type} [NeZero k]
    (M : DetMultiPassStreamAlgo Item Out S) (pad : List Item)
    (chunk : Fin k → α → List Item) (x : Fin k → α) : Nat → (Fin S → Bool)
  | 0 => M.init
  | slot + 1 =>
      let prev := streamSlotState M pad chunk x slot
      let i : Fin k := ⟨slot % k, Nat.mod_lt slot (NeZero.pos k)⟩
      let q0 := if i.1 = 0 then M.runPass prev pad else prev
      M.runPass q0 (chunk i (x i))

-- Helper: processing players `0 .. m - 1` matches `flatMap` over `(List.finRange k).take m`.
private theorem runPass_take_finRange {k S : Nat} {Item Out α : Type}
    (M : DetMultiPassStreamAlgo Item Out S) (chunk : Fin k → α → List Item) (x : Fin k → α)
    (q : Fin S → Bool) :
    ∀ (m : Nat), m ≤ k →
      ∀ (qStep : Nat → (Fin S → Bool)),
        qStep 0 = q →
        (∀ j (hj : j < k), qStep (j + 1) = M.runPass (qStep j) (chunk ⟨j, hj⟩ (x ⟨j, hj⟩))) →
        qStep m = M.runPass q (((List.finRange k).take m).flatMap (fun i => chunk i (x i)))
  | 0, _, _, h0, _ => by simp [h0, DetMultiPassStreamAlgo.runPass]
  | m + 1, hm, qStep, h0, hstep => by
      have hm' : m < k := Nat.lt_of_succ_le hm
      have ih := runPass_take_finRange M chunk x q m (Nat.le_of_succ_le hm) qStep h0 hstep
      rw [hstep m hm', ih]
      have htake : (List.finRange k).take (m + 1) = (List.finRange k).take m ++ [⟨m, hm'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hm'])]
        simp [List.getElem_finRange]
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        M.runPass_append]

-- Helper: `streamSlotState` after `p * k` turns equals `M.runPasses p (assemblePlayerStream ...)`.
private theorem streamSlotState_mul_k {k S : Nat} {Item Out α : Type} [NeZero k]
    (M : DetMultiPassStreamAlgo Item Out S) (pad : List Item)
    (chunk : Fin k → α → List Item) (x : Fin k → α) :
    ∀ p : Nat,
      streamSlotState M pad chunk x (p * k) = M.runPasses p (assemblePlayerStream pad chunk x)
  | 0 => by simp [streamSlotState, DetMultiPassStreamAlgo.runPasses]
  | p + 1 => by
      have hk : 0 < k := NeZero.pos k
      have ih := streamSlotState_mul_k M pad chunk x p
      -- Define `qStep j` for `j ≤ k` starting from `M.runPass (runPasses p) pad`.
      let qStart := M.runPass (M.runPasses p (assemblePlayerStream pad chunk x)) pad
      let qStep : Nat → (Fin S → Bool) := fun j =>
        if j = 0 then qStart else streamSlotState M pad chunk x (p * k + j)
      have h0 : qStep 0 = qStart := by simp [qStep]
      have hstep : ∀ j (hj : j < k),
          qStep (j + 1) = M.runPass (qStep j) (chunk ⟨j, hj⟩ (x ⟨j, hj⟩)) := by
        intro j hj
        have hmod : (p * k + j) % k = j := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
        cases j with
        | zero =>
            dsimp only [qStep, streamSlotState]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ih]
            have h0m : p * k % k = 0 := Nat.mul_mod_left p k
            simp only [h0m, ↓reduceIte]
            rfl
        | succ j' =>
            dsimp only [qStep]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            change streamSlotState M pad chunk x ((p * k + (j' + 1)) + 1) =
              M.runPass (streamSlotState M pad chunk x (p * k + (j' + 1)))
                (chunk ⟨j' + 1, hj⟩ (x ⟨j' + 1, hj⟩))
            dsimp only [streamSlotState]
            have hne : (p * k + (j' + 1)) % k ≠ 0 := by rw [hmod]; omega
            simp only [hne, ↓reduceIte]
            have hfin : (⟨(p * k + (j' + 1)) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨j' + 1, hj⟩ :=
              Fin.ext hmod
            rw [hfin]
      have hfull := runPass_take_finRange M chunk x qStart k le_rfl qStep h0 hstep
      have htk : (List.finRange k).take k = List.finRange k := List.take_of_length_le (by simp)
      rw [htk] at hfull
      have hne0 : k ≠ 0 := hk.ne'
      have hpk : (p + 1) * k = p * k + k := Nat.succ_mul p k
      rw [hpk]
      have hqeq : qStep k = streamSlotState M pad chunk x (p * k + k) := by
        dsimp only [qStep]; simp [hne0]
      rw [← hqeq, hfull]
      dsimp only [qStart, DetMultiPassStreamAlgo.runPasses, assemblePlayerStream]
      rw [M.runPass_append]

-- Helper: owner of bit `t : Fin (r * k * S)` in the streaming-to-NIH blackboard simulation.
private def streamSimOwner (r k S : Nat) [NeZero k] (t : Fin (r * k * S)) : Fin k :=
  ⟨(t.1 / S) % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- **Exact Streaming-to-NIH Blackboard Protocol Reduction (`streamAlgoToNIHProto`):**
Converts any `r`-pass `S`-bit randomized streaming algorithm `A` (with public coins `A.Coin`) and
Boolean output predicate `decideOut` into an `r * k * S`-bit `k`-player NIH public-coin blackboard
protocol (`PubCoinProtocol k α`). -/
noncomputable def streamAlgoToNIHProto {k S : Nat} {Item Out α : Type} [NeZero k]
    (A : RandMultiPassStreamAlgo Item Out S) (r : Nat) (pad : List Item)
    (chunk : Fin k → α → List Item) (decideOut : Out → Bool) :
    PubCoinProtocol k α where
  C := r * k * S
  PubCoin := A.Coin
  pubDist := A.coinDist
  PrivCoin _ := PUnit
  coinDist _ := diracProbDist PUnit.unit
  owner := streamSimOwner r k S
  step c t a _ prev :=
    if hS : 0 < S then
      let slot : Nat := t.1 / S
      let bit : Fin S := ⟨t.1 % S, Nat.mod_lt t.1 hS⟩
      let prevState : Fin S → Bool :=
        if hslot : slot = 0 then (A.algo c).init
        else fun j : Fin S => prev ⟨(slot - 1) * S + j.1, by
          have hdiv := Nat.div_add_mod t.1 S
          have hj : j.1 < S := j.isLt
          have hs1 : 1 ≤ slot := Nat.pos_of_ne_zero hslot
          have hmul : (slot - 1) * S + S = S * (t.1 / S) := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hs1, mul_comm]
          omega⟩
      let i : Fin k := ⟨slot % k, Nat.mod_lt slot (NeZero.pos k)⟩
      let q0 := if i.1 = 0 then (A.algo c).runPass prevState pad else prevState
      (A.algo c).runPass q0 (chunk i a) bit
    else false
  out c τ :=
    let qFinal : Fin S → Bool :=
      if hr : 0 < r then
        fun j : Fin S => τ ⟨(r * k - 1) * S + j.1, by
          have hrk : 1 ≤ r * k := Nat.mul_pos hr (NeZero.pos k)
          have hmul : (r * k - 1) * S + S = r * k * S := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hrk]
          have hj : j.1 < S := j.isLt
          omega⟩
      else (A.algo c).init
    diracProbDist (decideOut ((A.algo c).decode qFinal))

-- Helper: bit-by-bit evaluation of `streamAlgoToNIHProto` matches `streamSlotState`.
private theorem streamAlgoToNIHProto_evalRun {k S : Nat} {Item Out α : Type} [NeZero k]
    (A : RandMultiPassStreamAlgo Item Out S) (r : Nat) (pad : List Item)
    (chunk : Fin k → α → List Item) (decideOut : Out → Bool)
    (c : A.Coin) (x : Fin k → α) (priv : ∀ _ : Fin k, PUnit) :
    ∀ (t : Fin (r * k * S)),
      ((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.evalRun x priv t =
        streamSlotState (A.algo c) pad chunk x (t.1 / S + 1)
          ⟨t.1 % S, Nat.mod_lt t.1 (by
            by_contra h0; push Not at h0
            have hS0 : S = 0 := Nat.eq_zero_of_le_zero h0
            have hmul : r * k * S = 0 := by rw [hS0, mul_zero]
            have ht := t.isLt; omega)⟩ := by
  have hS_or : S = 0 ∨ 0 < S := Nat.eq_zero_or_pos S
  rcases hS_or with rfl | hS
  · intro t; exfalso; have ht := t.isLt; simp at ht
  · have hpre : ∀ (n : Nat) (hn : n ≤ r * k * S) (t : Fin n),
        ((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.evalPrefix x priv n hn t =
          streamSlotState (A.algo c) pad chunk x (t.1 / S + 1) ⟨t.1 % S, Nat.mod_lt t.1 hS⟩ := by
      intro n
      induction n with
      | zero => intro _ t; exact Fin.elim0 t
      | succ n ih =>
          intro hn t
          induction t using Fin.lastCases with
          | cast t =>
              dsimp only [PrivCoinProtocol.evalPrefix]
              rw [Fin.snoc_castSucc]
              exact ih (Nat.le_of_succ_le hn) t
          | last =>
              dsimp only [PrivCoinProtocol.evalPrefix]
              rw [Fin.snoc_last]
              simp only [Fin.val_last]
              dsimp only [streamAlgoToNIHProto, PubCoinProtocol.fixPub, streamSimOwner]
              simp only [hS, ↓reduceDIte]
              dsimp only [streamSlotState]
              -- Match `prevState` with `streamSlotState ... (n / S)`.
              have hprev_eq : (if hslot : n / S = 0 then (A.algo c).init
                  else fun j : Fin S =>
                    ((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.evalPrefix x priv
                      n (Nat.le_of_succ_le hn) ⟨(n / S - 1) * S + j.1, by
                        have hdiv := Nat.div_add_mod n S
                        have hj : j.1 < S := j.isLt
                        have hs1 : 1 ≤ n / S := Nat.pos_of_ne_zero hslot
                        have hmul : (n / S - 1) * S + S = S * (n / S) := by
                          rw [← Nat.add_one_mul, Nat.sub_add_cancel hs1, mul_comm]
                        omega⟩) =
                  streamSlotState (A.algo c) pad chunk x (n / S) := by
                by_cases hslot : n / S = 0
                · simp only [hslot, ↓reduceDIte, streamSlotState]
                · simp only [hslot, ↓reduceDIte]
                  funext j
                  have hlt : (n / S - 1) * S + j.1 < n := by
                    have hdiv := Nat.div_add_mod n S
                    have hj : j.1 < S := j.isLt
                    have hs1 : 1 ≤ n / S := Nat.pos_of_ne_zero hslot
                    have hmul : (n / S - 1) * S + S = S * (n / S) := by
                      rw [← Nat.add_one_mul, Nat.sub_add_cancel hs1, mul_comm]
                    omega
                  have hih := ih (Nat.le_of_succ_le hn) ⟨(n / S - 1) * S + j.1, hlt⟩
                  rw [hih]
                  have hq : ((n / S - 1) * S + j.1) / S = n / S - 1 := by
                    rw [mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt j.isLt, add_zero]
                  have hr : ((n / S - 1) * S + j.1) % S = j.1 := by
                    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
                  have hs1 : 1 ≤ n / S := Nat.pos_of_ne_zero hslot
                  have hslot_eq : ((n / S - 1) * S + j.1) / S + 1 = n / S := by omega
                  have hfin : ∀ (a : Nat) (b : Fin S), a = n / S → b = j →
                      streamSlotState (A.algo c) pad chunk x a b =
                        streamSlotState (A.algo c) pad chunk x (n / S) j := by
                    rintro _ _ rfl rfl; rfl
                  exact hfin _ _ hslot_eq (Fin.ext hr)
              change (A.algo c).runPass
                  (if (⟨n / S % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k).1 = 0 then
                    (A.algo c).runPass
                      (if hslot : n / S = 0 then (A.algo c).init
                       else fun j : Fin S =>
                         ((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.evalPrefix x
                           priv n (Nat.le_of_succ_le hn) ⟨(n / S - 1) * S + j.1, _⟩) pad
                   else (if hslot : n / S = 0 then (A.algo c).init
                       else fun j : Fin S =>
                         ((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.evalPrefix x
                           priv n (Nat.le_of_succ_le hn) ⟨(n / S - 1) * S + j.1, _⟩))
                  (chunk ⟨n / S % k, Nat.mod_lt _ (NeZero.pos k)⟩
                    (x ⟨n / S % k, Nat.mod_lt _ (NeZero.pos k)⟩))
                  ⟨n % S, Nat.mod_lt n hS⟩ = _
              rw [hprev_eq]
    intro t
    exact hpre (r * k * S) le_rfl t

/-- **Exact Output-Distribution Equivalence (`streamAlgoToNIHProto_evalOutDist`):**
For every `r`-pass randomized streaming algorithm `A`, `evalOutDist (streamAlgoToNIHProto A ...)`
equals the `decideOut`-mapped output distribution of `A` on `assemblePlayerStream pad chunk x`. -/
theorem streamAlgoToNIHProto_evalOutDist {k S : Nat} {Item Out α : Type} [NeZero k] [Fintype Out]
    (A : RandMultiPassStreamAlgo Item Out S) (r : Nat) (pad : List Item)
    (chunk : Fin k → α → List Item) (decideOut : Out → Bool) (x : Fin k → α) :
    evalOutDist (streamAlgoToNIHProto A r pad chunk decideOut) x =
      mapProbDist decideOut (A.evalDist r (assemblePlayerStream pad chunk x)) := by
  classical
  ext b_out
  unfold evalOutDist fullTranscriptDist bindProbDist jointProbDist
    RandMultiPassStreamAlgo.evalDist mapProbDist
  dsimp only
  have hsum_top : (∑ p : (streamAlgoToNIHProto A r pad chunk decideOut).PubCoin ×
        (Fin (streamAlgoToNIHProto A r pad chunk decideOut).C → Bool),
      (streamAlgoToNIHProto A r pad chunk decideOut).pubDist.p p.1 *
        (((streamAlgoToNIHProto A r pad chunk decideOut).fixPub p.1).prot.transcriptDist x).p p.2 *
        ((streamAlgoToNIHProto A r pad chunk decideOut).out p.1 p.2).p b_out) =
      ∑ c : A.Coin, ∑ τ : Fin (r * k * S) → Bool,
        A.coinDist.p c *
          (((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.transcriptDist x).p τ *
          ((streamAlgoToNIHProto A r pad chunk decideOut).out c τ).p b_out := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hsum_top]
  -- Evaluate the inner sum over `τ`: `transcriptDist` is a Dirac mass on the unique deterministic run!
  have hinner : ∀ c : A.Coin,
      (∑ τ : Fin (r * k * S) → Bool,
        A.coinDist.p c *
          (((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.transcriptDist x).p τ *
          ((streamAlgoToNIHProto A r pad chunk decideOut).out c τ).p b_out) =
      if decideOut ((A.algo c).eval r (assemblePlayerStream pad chunk x)) = b_out then
        A.coinDist.p c else 0 := by
    intro c
    let priv0 : ∀ i : Fin k,
        ((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.PrivCoin i :=
      fun _ => PUnit.unit
    let τ0 : Fin (r * k * S) → Bool :=
      ((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.evalRun x priv0
    have htr_dirac : ∀ τ : Fin (r * k * S) → Bool,
        (((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.transcriptDist x).p τ =
          if τ = τ0 then 1 else 0 := by
      intro τ
      unfold PrivCoinProtocol.transcriptDist mapProbDist; dsimp only
      have huniq : ∀ priv : (∀ i : Fin k,
          ((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.PrivCoin i),
          priv = priv0 := fun priv => funext fun i => by cases (priv i : PUnit); rfl
      rw [Finset.sum_eq_single priv0]
      · have hpi1 : (piProbDist
            ((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.PrivCoin
            ((streamAlgoToNIHProto A r pad chunk decideOut).fixPub c).prot.coinDist).p priv0 = 1 := by
          unfold piProbDist; dsimp only [streamAlgoToNIHProto, PubCoinProtocol.fixPub, diracProbDist]
          exact Finset.prod_eq_one fun _ _ => by simp [priv0]
        rw [hpi1]
        change (if τ0 = τ then (1 : ℝ) else 0) = if τ = τ0 then 1 else 0
        by_cases h : τ = τ0 <;> simp [h, eq_comm]
      · intro priv _ hne; exact absurd (huniq priv) hne
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hstate_eq : (if hr : 0 < r then
        fun j : Fin S => τ0 ⟨(r * k - 1) * S + j.1, by
          have hrk : 1 ≤ r * k := Nat.mul_pos hr (NeZero.pos k)
          have hmul : (r * k - 1) * S + S = r * k * S := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hrk]
          have hj : j.1 < S := j.isLt; omega⟩
        else (A.algo c).init) =
        (A.algo c).runPasses r (assemblePlayerStream pad chunk x) := by
      by_cases hr : 0 < r
      · simp only [hr, ↓reduceDIte]
        funext j
        have hS : 0 < S := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        have hev := streamAlgoToNIHProto_evalRun A r pad chunk decideOut c x priv0
          ⟨(r * k - 1) * S + j.1, by
            have hrk : 1 ≤ r * k := Nat.mul_pos hr (NeZero.pos k)
            have hmul : (r * k - 1) * S + S = r * k * S := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hrk]
            have hj : j.1 < S := j.isLt; omega⟩
        dsimp only [τ0]
        rw [hev]
        have hq : ((r * k - 1) * S + j.1) / S = r * k - 1 := by
          rw [mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt j.isLt, add_zero]
        have hrem : ((r * k - 1) * S + j.1) % S = j.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hrk : 1 ≤ r * k := Nat.mul_pos hr (NeZero.pos k)
        have hsl : ((r * k - 1) * S + j.1) / S + 1 = r * k := by omega
        have hfin : ∀ (a : Nat) (b : Fin S), a = r * k → b = j →
            streamSlotState (A.algo c) pad chunk x a b =
              streamSlotState (A.algo c) pad chunk x (r * k) j := by
          rintro _ _ rfl rfl; rfl
        rw [hfin _ _ hsl (Fin.ext hrem), streamSlotState_mul_k]
      · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
        subst hr0; simp [DetMultiPassStreamAlgo.runPasses]
    rw [Finset.sum_eq_single τ0]
    · rw [htr_dirac τ0]; simp only [↓reduceIte, mul_one]
      dsimp only [streamAlgoToNIHProto, diracProbDist, DetMultiPassStreamAlgo.eval]
      rw [hstate_eq]
      by_cases h : decideOut ((A.algo c).decode ((A.algo c).runPasses r
          (assemblePlayerStream pad chunk x))) = b_out
      · simp [h]
      · simp [h, Ne.symm h]
    · intro τ _ hne; rw [htr_dirac τ]; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner]
  -- Collapse RHS double sum over `(o, c)` to single sum over `c`.
  symm
  have hrhs : (∑ o : Out, if decideOut o = b_out then
      ∑ c : A.Coin, if (A.algo c).eval r (assemblePlayerStream pad chunk x) = o then
        A.coinDist.p c else 0 else 0) =
      ∑ c : A.Coin, if decideOut ((A.algo c).eval r (assemblePlayerStream pad chunk x)) = b_out
        then A.coinDist.p c else 0 := by
    have hpush : ∀ o : Out, (if decideOut o = b_out then
        ∑ c : A.Coin, if (A.algo c).eval r (assemblePlayerStream pad chunk x) = o then
          A.coinDist.p c else 0 else 0) =
        ∑ c : A.Coin, if decideOut o = b_out ∧
          (A.algo c).eval r (assemblePlayerStream pad chunk x) = o then A.coinDist.p c else 0 := by
      intro o; by_cases ho : decideOut o = b_out
      · simp [ho]
      · simp [ho]
    simp_rw [hpush]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single ((A.algo c).eval r (assemblePlayerStream pad chunk x))]
    · simp
    · intro o _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact hrhs

/-- **Streaming-to-NIH Promise Transfer (`streamAlgo_to_nih_solves`):**
If `A` solves `(dom, f)` via `decideOut` on `assemblePlayerStream pad chunk x` with error `≤ δ`,
then `streamAlgoToNIHProto A r pad chunk decideOut` solves `(dom, f)` with error `≤ δ` and total
communication `r * k * S`. -/
theorem streamAlgo_to_nih_solves {k S : Nat} {Item Out α : Type} [NeZero k] [Fintype Out]
    (A : RandMultiPassStreamAlgo Item Out S) (r : Nat) (pad : List Item)
    (chunk : Fin k → α → List Item) (decideOut : Out → Bool)
    (dom : (Fin k → α) → Prop) (f : (Fin k → α) → Bool) {δ : ℝ}
    (hA : ∀ x : Fin k → α, dom x →
      1 - δ ≤ probEvent (A.evalDist r (assemblePlayerStream pad chunk x))
        (fun o => decideOut o = f x)) :
    SolvesPromise (streamAlgoToNIHProto A r pad chunk decideOut) dom f δ := by
  classical
  intro x hx
  rw [streamAlgoToNIHProto_evalOutDist]
  have heq : probEvent (mapProbDist decideOut (A.evalDist r (assemblePlayerStream pad chunk x)))
      (fun b => b = f x) =
      probEvent (A.evalDist r (assemblePlayerStream pad chunk x)) (fun o => decideOut o = f x) := by
    unfold probEvent mapProbDist; dsimp only
    rw [Finset.sum_ite_eq' Finset.univ (f x)]; simp
  rw [heq]
  exact hA x hx

end StreamingModelAndReduction

/-! ## Section 2: Nonnegative Deterministic Linear Sketching `Ω(n)` Lower Bound (`Theorem 20`) -/

section Theorem20NonnegLinearSketch

/-- Squared Euclidean (`ℓ_2^2`) norm of a real vector `x : Fin n → ℝ`. -/
def freqL2Sq {n : Nat} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Coordinate `i` is an `ε-ℓ_2`-heavy hitter of `x` (`|x i|^2 ≥ ε^2 * ‖x‖_2^2`). -/
def IsL2HeavyHitter {n : Nat} (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) : Prop :=
  ε ^ 2 * freqL2Sq x ≤ (x i) ^ 2

/-- Deterministic linear sketch `M : ℝ^n → ℝ^r` with decoder `dec : ℝ^r → Finset (Fin n)` solving
`(ε, ε/2)`-gap (or exact `ε`) `ℓ_2`-heavy hitters on all nonzero nonnegative vectors `x ∈ ℝ^n_{≥0}`. -/
structure NonnegDetLinearSketchL2HH (n r : Nat) (ε : ℝ) where
  -- Linear measurement map `M : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)`.
  M : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)
  -- Deterministic heavy-hitter decoder from sketch vector `M x`.
  dec : (Fin r → ℝ) → Finset (Fin n)
  -- Soundness on every nonzero nonnegative vector: outputs all `ε`-HH and only `(ε / 2)`-HH.
  correct : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) → ∀ i : Fin n,
    (IsL2HeavyHitter ε x i → i ∈ dec (M x)) ∧
    (i ∈ dec (M x) → IsL2HeavyHitter (ε / 2) x i)

/-- **`Theorem 20` (Nonnegative Deterministic Linear Sketching `Ω(n)` Lower Bound):**
For every `2 ≤ n`, `0 < ε ≤ 1 / 2`, and EVERY deterministic linear sketch
`S : NonnegDetLinearSketchL2HH n r ε` (even restricted to strictly nonnegative nonzero vectors and
allowing `(ε, ε / 2)` gap slack), the sketch dimension satisfies `n ≤ 4 * r` (i.e. `r ≥ n / 4`).
Handles the `w = 0` (`v = e_{i*}`) degeneracy explicitly by shifting with `e_{j₀}` (`j₀ ≠ i*`). -/
theorem kpw21_theorem20_nonneg_linear_sketch_lb {n r : Nat} {ε : ℝ}
    (hn2 : 2 ≤ n) (hε0 : 0 < ε) (hε12 : ε ≤ 1 / 2)
    (Sk : NonnegDetLinearSketchL2HH n r ε) :
    n ≤ 4 * r := by
  classical
  by_contra hlt
  have h4r_lt : 4 * r < n := Nat.lt_of_not_ge hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Lift `Sk.M` to `EuclideanSpace ℝ (Fin n)` via `WithLp.equiv 2 (Fin n → ℝ)`.
  let E := EuclideanSpace ℝ (Fin n)
  let M_euc : E →ₗ[ℝ] (Fin r → ℝ) :=
    Sk.M.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  let K : Submodule ℝ E := LinearMap.ker M_euc
  let V : Submodule ℝ E := Kᗮ
  -- Bound `finrank ℝ V ≤ r`.
  have hfinV : Module.finrank ℝ V ≤ r := by
    have h1 := LinearMap.finrank_range_add_finrank_ker M_euc
    have h2 := Submodule.finrank_add_finrank_orthogonal K
    have h3 : Module.finrank ℝ (LinearMap.range M_euc) ≤ Module.finrank ℝ (Fin r → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_fin_fun] at h3
    dsimp only [K, V] at h2 ⊢
    omega
  -- Choose an orthonormal basis `b` of `V` and project standard basis vectors `e_i` onto `V`.
  let d : Nat := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin d) ℝ V := stdOrthonormalBasis ℝ V
  let eVec (i : Fin n) : E := EuclideanSpace.single i (1 : ℝ)
  let proj (i : Fin n) : E := ∑ t : Fin d, (inner ℝ (b t : E) (eVec i)) • (b t : E)
  -- Helper: `(b t : E)` coordinates equal `inner ℝ (b t : E) (eVec i)`.
  have hinner_single : ∀ (u : E) (i : Fin n), inner ℝ u (eVec i) = u.ofLp i := by
    intro u i
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  -- Sum of squared norms `∑ i, ‖proj i‖^2 = d ≤ r`.
  have hb_norm : ∀ t : Fin d, ‖(b t : E)‖ = 1 := fun t => b.orthonormal.1 t
  have hb_inner_self : ∀ t : Fin d, inner ℝ (b t : E) (b t : E) = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, hb_norm t, one_pow]
  have hb_orth : ∀ s t : Fin d, s ≠ t → inner ℝ (b s : E) (b t : E) = 0 := fun s t hne =>
    b.orthonormal.2 hne
  have hproj_norm_sq : ∀ i : Fin n, ‖proj i‖ ^ 2 = ∑ t : Fin d, ((b t : E).ofLp i) ^ 2 := by
    intro i
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [proj]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [inner_sum, Finset.sum_eq_single t]
    · rw [inner_smul_left, inner_smul_right, hb_inner_self t, mul_one, RCLike.conj_to_real,
        hinner_single, sq]
    · intro s _ hne
      rw [inner_smul_left, inner_smul_right, hb_orth t s (Ne.symm hne), mul_zero, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsum_proj : ∑ i : Fin n, ‖proj i‖ ^ 2 ≤ (r : ℝ) := by
    calc ∑ i : Fin n, ‖proj i‖ ^ 2
        = ∑ i : Fin n, ∑ t : Fin d, ((b t : E).ofLp i) ^ 2 :=
            Finset.sum_congr rfl fun i _ => hproj_norm_sq i
      _ = ∑ t : Fin d, ∑ i : Fin n, ((b t : E).ofLp i) ^ 2 := Finset.sum_comm
      _ = ∑ t : Fin d, ‖(b t : E)‖ ^ 2 := Finset.sum_congr rfl fun t _ => by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      _ = ∑ _t : Fin d, (1 : ℝ) := Finset.sum_congr rfl fun t _ => by
            rw [hb_norm t, one_pow]
      _ = (d : ℝ) := by simp
      _ ≤ (r : ℝ) := by exact_mod_cast hfinV
  -- Pigeonhole: pick `i*` with `‖proj i*‖^2 ≤ r / n < 1 / 4`.
  have hex_i : ∃ i : Fin n, ‖proj i‖ ^ 2 ≤ (r : ℝ) / (n : ℝ) := by
    by_contra hall; push Not at hall
    have hgt : ∑ _i : Fin n, (r : ℝ) / (n : ℝ) < ∑ i : Fin n, ‖proj i‖ ^ 2 :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        fun i _ => hall i
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne'] at hgt
    linarith
  rcases hex_i with ⟨iStar, hiStar⟩
  -- Define `vE := e_{i*} - proj i*`; show `vE ∈ K` (`M_euc vE = 0`) and `vE ⊥ proj i*`.
  let vE : E := eVec iStar - proj iStar
  have hvE_orth_V : vE ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    -- Expand `u` in the orthonormal basis `b` of `V`.
    have hu_rep : u = ∑ t : Fin d, (inner ℝ (b t : E) u) • (b t : E) := by
      have h := b.sum_repr ⟨u, hu⟩
      have hcoe := congrArg (Subtype.val : V → E) h
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hcoe
      calc u = ∑ t : Fin d, (b.repr ⟨u, hu⟩).ofLp t • (b t : E) := hcoe.symm
        _ = ∑ t : Fin d, (inner ℝ (b t : E) u) • (b t : E) :=
            Finset.sum_congr rfl fun t _ => by rw [b.repr_apply_apply]; rfl
    have hinner_b : ∀ t : Fin d, inner ℝ (b t : E) vE = 0 := by
      intro t
      dsimp only [vE, proj]
      rw [inner_sub_right, inner_sum]
      have hbt : (∑ s : Fin d, inner ℝ (b t : E) (inner ℝ (b s : E) (eVec iStar) • (b s : E))) =
          inner ℝ (b t : E) (eVec iStar) := by
        rw [Finset.sum_eq_single t]
        · rw [inner_smul_right, hb_inner_self t, mul_one]
        · intro s _ hne
          rw [inner_smul_right, hb_orth t s (Ne.symm hne), mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hbt, sub_self]
    rw [hu_rep, sum_inner]
    exact Finset.sum_eq_zero fun t _ => by rw [inner_smul_left, hinner_b t, mul_zero]
  have hvE_ker : vE ∈ K := by
    have hKK : Kᗮᗮ = K := K.orthogonal_orthogonal
    rwa [← hKK]
  have hMv : Sk.M vE.ofLp = 0 := by
    have : M_euc vE = 0 := hvE_ker
    exact this
  -- Orthogonality `inner vE (proj iStar) = 0` gives `vE iStar = ‖vE‖^2 = 1 - ‖proj iStar‖^2`.
  have hproj_mem_V : proj iStar ∈ V :=
    Submodule.sum_mem V fun t _ => Submodule.smul_mem V _ (b t).2
  have hv_orth_p : inner ℝ (proj iStar) vE = 0 := (Submodule.mem_orthogonal V vE).mp hvE_orth_V _ hproj_mem_V
  have hnorm_v_sq : ‖vE‖ ^ 2 = 1 - ‖proj iStar‖ ^ 2 := by
    have he1 : ‖eVec iStar‖ ^ 2 = 1 := by
      dsimp only [eVec]
      rw [PiLp.norm_single]; norm_num
    have hsplit : eVec iStar = proj iStar + vE := by dsimp only [vE]; abel
    have hpyth : ‖eVec iStar‖ ^ 2 = ‖proj iStar‖ ^ 2 + ‖vE‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real, hv_orth_p]; ring
    linarith
  let v : Fin n → ℝ := vE.ofLp
  have hv_l2 : freqL2Sq v = ‖vE‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; unfold freqL2Sq
    refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have hvi_eq : v iStar = ‖vE‖ ^ 2 := by
    have h1 : inner ℝ vE (eVec iStar) = v iStar := hinner_single vE iStar
    have hsplit : eVec iStar = proj iStar + vE := by dsimp only [vE]; abel
    rw [hsplit, inner_add_right, real_inner_comm (proj iStar) vE, hv_orth_p, zero_add,
      real_inner_self_eq_norm_sq] at h1
    exact h1.symm
  have hα_gt : (3 / 4 : ℝ) < v iStar := by
    have h4r_real : (4 : ℝ) * (r : ℝ) < (n : ℝ) := by exact_mod_cast h4r_lt
    have hrn : (r : ℝ) / (n : ℝ) < 1 / 4 := (div_lt_iff₀ hn_pos).mpr (by linarith)
    linarith [hvi_eq, hnorm_v_sq, hiStar]
  have hα_le1 : v iStar ≤ 1 := by
    have : 0 ≤ ‖proj iStar‖ ^ 2 := sq_nonneg _
    linarith [hvi_eq, hnorm_v_sq]
  -- Construct nonnegative nonzero pair `(w, x)` with `x = w + v`, `Sk.M x = Sk.M w`.
  let w0 : Fin n → ℝ := fun j => if j = iStar then 0 else |v j|
  by_cases hw0_pos : ∃ j : Fin n, 0 < w0 j
  · -- Main case: `w := w0`, `x := w0 + v`.
    let x : Fin n → ℝ := fun j => w0 j + v j
    have hw_nn : ∀ j, 0 ≤ w0 j := fun j => by
      dsimp only [w0]; split_ifs
      · exact le_rfl
      · exact abs_nonneg _
    have hx_nn : ∀ j, 0 ≤ x j := fun j => by
      dsimp only [x, w0]; split_ifs with h
      · subst h; linarith
      · linarith [neg_abs_le (v j)]
    have hx_pos : ∃ j, 0 < x j := ⟨iStar, by dsimp only [x, w0]; simp; linarith⟩
    have hMx : Sk.M x = Sk.M w0 := by
      have hx_eq : x = w0 + v := rfl
      rw [hx_eq, map_add, hMv, add_zero]
    -- Show `iStar` IS an `ε`-heavy hitter in `x`, yet NOT an `(ε / 2)`-heavy hitter in `w0`.
    have hx_hh : IsL2HeavyHitter ε x iStar := by
      unfold IsL2HeavyHitter
      have hxi : x iStar = v iStar := by dsimp only [x, w0]; simp
      have hrest_sq : ∑ j ∈ Finset.univ.erase iStar, (v j) ^ 2 = v iStar - (v iStar) ^ 2 := by
        have htot : (v iStar) ^ 2 + ∑ j ∈ Finset.univ.erase iStar, (v j) ^ 2 = freqL2Sq v :=
          Finset.add_sum_erase Finset.univ (fun j => (v j) ^ 2) (Finset.mem_univ iStar)
        linarith [hv_l2, hvi_eq]
      have hx_l2 : freqL2Sq x ≤ v iStar * (4 - 3 * v iStar) := by
        unfold freqL2Sq
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iStar), hxi]
        have hterm : ∑ j ∈ Finset.univ.erase iStar, (x j) ^ 2 ≤
            ∑ j ∈ Finset.univ.erase iStar, 4 * (v j) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hne : j ≠ iStar := (Finset.mem_erase.mp hj).1
          dsimp only [x, w0]; simp only [hne, ↓reduceIte]
          have h1 : |v j| + v j ≤ 2 * |v j| := by linarith [le_abs_self (v j)]
          have h2 : 0 ≤ |v j| + v j := by linarith [neg_abs_le (v j)]
          have hsq := pow_le_pow_left₀ h2 h1 2
          calc (|v j| + v j) ^ 2 ≤ (2 * |v j|) ^ 2 := hsq
            _ = 4 * |v j| ^ 2 := by ring
            _ = 4 * (v j) ^ 2 := by rw [sq_abs]
        rw [← Finset.mul_sum] at hterm
        linarith [hterm, hrest_sq]
      have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
      have hquad : (1 / 4 : ℝ) * (v iStar * (4 - 3 * v iStar)) ≤ (v iStar) ^ 2 := by nlinarith
      have hfx_nn : 0 ≤ freqL2Sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [hxi]
      nlinarith
    have hw_not_hh : ¬IsL2HeavyHitter (ε / 2) w0 iStar := by
      unfold IsL2HeavyHitter
      have hwi : w0 iStar = 0 := by dsimp only [w0]; simp
      rcases hw0_pos with ⟨j0, hj0⟩
      have hfl2_pos : 0 < freqL2Sq w0 := by
        unfold freqL2Sq
        have hge : (w0 j0) ^ 2 ≤ ∑ j : Fin n, (w0 j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (w0 j)) (Finset.mem_univ j0)
        nlinarith [sq_pos_of_pos hj0]
      rw [hwi, zero_pow (by norm_num)]
      have hpos_lhs : 0 < (ε / 2) ^ 2 * freqL2Sq w0 := mul_pos (sq_pos_of_pos (by linarith)) hfl2_pos
      linarith
    have hin : iStar ∈ Sk.dec (Sk.M x) := (Sk.correct x hx_nn hx_pos iStar).1 hx_hh
    rw [hMx] at hin
    exact hw_not_hh ((Sk.correct w0 hw_nn hw0_pos iStar).2 hin)
  · -- Degenerate case (`w0 = 0`, i.e., `v = e_{i*}`): shift by `w := e_{j₀}` for any `j₀ ≠ i*`.
    have hv_zero_off : ∀ j : Fin n, j ≠ iStar → v j = 0 := by
      intro j hne
      have hle : w0 j ≤ 0 := not_lt.mp (fun h => hw0_pos ⟨j, h⟩)
      dsimp only [w0] at hle; simp only [hne, ↓reduceIte] at hle
      exact abs_nonpos_iff.mp hle
    have hvi_one : v iStar = 1 := by
      have hsum : freqL2Sq v = (v iStar) ^ 2 := by
        unfold freqL2Sq
        rw [Finset.sum_eq_single iStar]
        · intro j _ hne; rw [hv_zero_off j hne, zero_pow (by norm_num)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsq : (v iStar) ^ 2 = v iStar := by linarith [hv_l2, hvi_eq, hsum]
      nlinarith
    have hex_j0 : ∃ j0 : Fin n, j0 ≠ iStar := by
      by_cases h0 : (⟨0, by omega⟩ : Fin n) = iStar
      · exact ⟨⟨1, by omega⟩, fun h => by
          have : (1 : Nat) = 0 := congrArg Fin.val (h.trans h0.symm); omega⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases hex_j0 with ⟨j0, hj0_ne⟩
    let w : Fin n → ℝ := fun j => if j = j0 then 1 else 0
    let x : Fin n → ℝ := fun j => w j + v j
    have hw_nn : ∀ j, 0 ≤ w j := fun j => by dsimp only [w]; split_ifs <;> norm_num
    have hw_pos : ∃ j, 0 < w j := ⟨j0, by dsimp only [w]; simp⟩
    have hx_nn : ∀ j, 0 ≤ x j := fun j => by
      dsimp only [x, w]
      by_cases hji : j = iStar
      · subst hji; rw [hvi_one]; split_ifs <;> norm_num
      · rw [hv_zero_off j hji]; split_ifs <;> norm_num
    have hx_pos : ∃ j, 0 < x j := ⟨j0, by
      dsimp only [x, w]; simp only [↓reduceIte, hv_zero_off j0 hj0_ne]; norm_num⟩
    have hMx : Sk.M x = Sk.M w := by
      have hx_eq : x = w + v := rfl
      rw [hx_eq, map_add, hMv, add_zero]
    have hx_hh : IsL2HeavyHitter ε x iStar := by
      unfold IsL2HeavyHitter
      have hxi : x iStar = 1 := by
        dsimp only [x, w]; simp [Ne.symm hj0_ne, hvi_one]
      have hx_l2 : freqL2Sq x = 2 := by
        unfold freqL2Sq
        have hsub : ∑ j : Fin n, (x j) ^ 2 = ∑ j ∈ ({j0, iStar} : Finset (Fin n)), (x j) ^ 2 := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hnot
          have h1 : j ≠ j0 := fun h => hnot (by simp [h])
          have h2 : j ≠ iStar := fun h => hnot (by simp [h])
          dsimp only [x, w]; simp [h1, hv_zero_off j h2]
        rw [hsub, Finset.sum_pair hj0_ne, hxi]
        have hxj0 : x j0 = 1 := by dsimp only [x, w]; simp [hv_zero_off j0 hj0_ne]
        rw [hxj0]; norm_num
      rw [hxi, hx_l2]; nlinarith
    have hw_not_hh : ¬IsL2HeavyHitter (ε / 2) w iStar := by
      unfold IsL2HeavyHitter
      have hwi : w iStar = 0 := by dsimp only [w]; simp [Ne.symm hj0_ne]
      have hw_l2 : freqL2Sq w = 1 := by
        unfold freqL2Sq
        rw [Finset.sum_eq_single j0]
        · dsimp only [w]; simp
        · intro j _ hne; dsimp only [w]; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hwi, hw_l2, zero_pow (by norm_num), mul_one]
      have hpos_e : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (by linarith)
      linarith
    have hin : iStar ∈ Sk.dec (Sk.M x) := (Sk.correct x hx_nn hx_pos iStar).1 hx_hh
    rw [hMx] at hin
    exact hw_not_hh ((Sk.correct w hw_nn hw_pos iStar).2 hin)

end Theorem20NonnegLinearSketch

/-! ## Section 3: Repaired `ε-ℓ_p` Heavy Hitters (`Theorems 21–22`) & `[KPW21-E6]` Boundary Witness -/

section Theorems21And22LpHeavyHitters

/-- Exact frequency count of coordinate `i : Fin N` in an insertion-only stream `σ : List (Fin N)`. -/
def insertCount {N : Nat} (σ : List (Fin N)) (i : Fin N) : Nat :=
  σ.count i

/-- `insertCount` is additive over list concatenation. -/
theorem insertCount_append {N : Nat} (σ₁ σ₂ : List (Fin N)) (i : Fin N) :
    insertCount (σ₁ ++ σ₂) i = insertCount σ₁ i + insertCount σ₂ i :=
  List.count_append

/-- `p`-th frequency moment `F_p(σ) = ∑ i : Fin N, (insertCount σ i : ℝ) ^ p`. -/
noncomputable def fpMoment {N : Nat} (p : ℝ) (σ : List (Fin N)) : ℝ :=
  ∑ i : Fin N, (insertCount σ i : ℝ) ^ p

/-- Coordinate `i : Fin N` is an `ε-ℓ_p`-heavy hitter of insertion stream `σ` (`Def 19`:
`ε^p * F_p(σ) ≤ (count σ i)^p`, equivalent to `ε * ‖f‖_p ≤ f_i` for `ε ≥ 0`, `p > 0`). -/
def IsStreamLpHeavyHitter {N : Nat} (p ε : ℝ) (σ : List (Fin N)) (i : Fin N) : Prop :=
  ε ^ p * fpMoment p σ ≤ (insertCount σ i : ℝ) ^ p

/-- **`[KPW21-E6]` Boundary Counterexample (`ε = n ^ (-(1 / p))`):**
At `ε = n ^ (-(1 / p))`, on the `n`-ones / `n`-zeros NO-instance vector of `KPW '21` `Theorem 21`,
every coordinate with frequency `1` satisfies `ε ^ p * F_p = 1 = 1 ^ p` and is therefore an
`ε-ℓ_p`-heavy hitter under `Def 19` (`≥`), falsifying the printed closed-endpoint claim
`ε ≥ n ^ (-1 / p)` in `KPW '21` L967. -/
theorem kpw21_e6_lp_hh_boundary_counterexample {n : Nat} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    let ε : ℝ := (n : ℝ) ^ (-(1 / p))
    let σ : List (Fin (2 * n)) :=
      (List.finRange n).map (fun j => ⟨j.1, by omega⟩)
    (∀ j : Fin n, IsStreamLpHeavyHitter p ε σ ⟨j.1, by omega⟩) := by
  intro ε σ j
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_pos : 0 < p := by linarith
  have hcnt : ∀ i : Fin (2 * n), insertCount σ i = if i.1 < n then 1 else 0 := by
    intro i
    unfold insertCount σ
    rw [List.count_eq_length_filter]
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceIte]
      have hfilt : (List.map (fun j : Fin n => (⟨j.1, by omega⟩ : Fin (2 * n))) (List.finRange n)).filter
          (· == i) = [i] := by
        rw [List.filter_map]; dsimp only [Function.comp_def]
        have hfn : (List.finRange n).filter (fun j : Fin n => ((⟨j.1, by omega⟩ : Fin (2 * n)) == i)) =
            [⟨i.1, hi⟩] := by
          have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
          have hmem : ∀ a : Fin n, a ∈ (List.finRange n).filter
              (fun j : Fin n => ((⟨j.1, by omega⟩ : Fin (2 * n)) == i)) ↔ a = ⟨i.1, hi⟩ := by
            intro a; simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
            constructor
            · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro h; subst h; rfl
          have hsub := List.Nodup.filter (fun j : Fin n => ((⟨j.1, by omega⟩ : Fin (2 * n)) == i)) hnodup
          cases hl : (List.finRange n).filter
              (fun j : Fin n => ((⟨j.1, by omega⟩ : Fin (2 * n)) == i)) with
          | nil =>
              have := (hmem ⟨i.1, hi⟩).mpr rfl
              rw [hl] at this; simp at this
          | cons a rest =>
              have ha : a = ⟨i.1, hi⟩ := (hmem a).mp (by rw [hl]; simp)
              subst ha
              cases rest with
              | nil => rfl
              | cons b bs =>
                  have hb : b = ⟨i.1, hi⟩ := (hmem b).mp (by rw [hl]; simp)
                  subst hb
                  rw [hl] at hsub
                  exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hsub).1
        rw [hfn]; rfl
      rw [hfilt]; rfl
    · simp only [hi, ↓reduceIte]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a ha
      rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
      simp only [beq_iff_eq]
      intro heq
      have : b.1 = i.1 := congrArg Fin.val heq
      omega
  have hfp : fpMoment p σ = (n : ℝ) := by
    unfold fpMoment
    simp_rw [hcnt]
    have hsplit : (∑ i : Fin (2 * n), ((if i.1 < n then (1 : Nat) else 0 : Nat) : ℝ) ^ p) =
        ∑ i ∈ (Finset.univ : Finset (Fin (2 * n))).filter (fun i => i.1 < n), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < n
      · simp [hi, Real.one_rpow]
      · simp [hi, Real.zero_rpow hp_pos.ne']
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ : Finset (Fin (2 * n))).filter (fun i => i.1 < n)).card = n := by
      have heq : (Finset.univ : Finset (Fin (2 * n))).filter (fun i => i.1 < n) =
          Finset.univ.image (fun j : Fin n => (⟨j.1, by omega⟩ : Fin (2 * n))) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
        · rintro ⟨b, rfl⟩; exact b.isLt
      have hinj : Function.Injective (fun j : Fin n => (⟨j.1, by omega⟩ : Fin (2 * n))) :=
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
      rw [heq, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hcard
  unfold IsStreamLpHeavyHitter
  rw [hfp, hcnt ⟨j.1, by omega⟩]
  simp only [j.isLt, ↓reduceIte, Nat.cast_one, Real.one_rpow]
  have hεp : ε ^ p = (n : ℝ)⁻¹ := by
    dsimp only [ε]
    rw [← Real.rpow_mul hn_pos.le]
    have : -(1 / p) * p = -1 := by field_simp [hp_pos.ne']
    rw [this, Real.rpow_neg_one]
  rw [hεp, inv_mul_cancel₀ hn_pos.ne']

/-- Exact `δ`-error `r`-pass `ε-ℓ_p`-heavy-hitter predicate on insertion-only streams over `Fin N`:
for every stream `σ`, with probability `≥ 1 - δ`, the output set `H : Finset (Fin N)` contains
every `ε-ℓ_p`-heavy hitter and no non-`ε-ℓ_p`-heavy hitter (`Def 19`). -/
def SolvesStreamLpHH {N S : Nat} (A : RandMultiPassStreamAlgo (Fin N) (Finset (Fin N)) S)
    (r : Nat) (p ε δ : ℝ) : Prop :=
  open Classical in
  ∀ σ : List (Fin N),
    1 - δ ≤ probEvent (A.evalDist r σ)
      (fun H => ∀ i : Fin N, i ∈ H ↔ IsStreamLpHeavyHitter p ε σ i)

/-- List of coordinates where a Boolean vector `v : Fin n → Bool` is `true`, injected into `Fin N`. -/
def activeItems {n N : Nat} (hN : n ≤ N) (v : Fin n → Bool) : List (Fin N) :=
  ((List.finRange n).filter (fun j => v j)).map (fun j => ⟨j.1, Nat.lt_of_lt_of_le j.isLt hN⟩)

/-- Exact count of coordinate `i : Fin N` in `activeItems hN v`. -/
theorem insertCount_activeItems {n N : Nat} (hN : n ≤ N) (v : Fin n → Bool) (i : Fin N) :
    insertCount (activeItems hN v) i = if h : i.1 < n then (if v ⟨i.1, h⟩ then 1 else 0) else 0 := by
  unfold insertCount activeItems
  rw [List.count_eq_length_filter, List.filter_map]; dsimp only [Function.comp_def]
  by_cases hi : i.1 < n
  · simp only [hi, ↓reduceDIte]
    have hfilt : ((List.finRange n).filter (fun j => v j)).filter
        (fun j : Fin n => ((⟨j.1, Nat.lt_of_lt_of_le j.isLt hN⟩ : Fin N) == i)) =
        if v ⟨i.1, hi⟩ then [⟨i.1, hi⟩] else [] := by
      have hnd : (((List.finRange n).filter (fun j => v j)).filter
          (fun j : Fin n => ((⟨j.1, Nat.lt_of_lt_of_le j.isLt hN⟩ : Fin N) == i))).Nodup :=
        ((List.nodup_finRange n).filter _).filter _
      by_cases hv : v ⟨i.1, hi⟩ = true
      · simp only [hv, ↓reduceIte]
        have hmem : ∀ a : Fin n, a ∈ ((List.finRange n).filter (fun j => v j)).filter
            (fun j : Fin n => ((⟨j.1, Nat.lt_of_lt_of_le j.isLt hN⟩ : Fin N) == i)) ↔
            a = ⟨i.1, hi⟩ := by
          intro a; simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
          constructor
          · intro h; exact Fin.ext (by simpa using congrArg Fin.val h.2)
          · intro h; subst h; exact ⟨hv, rfl⟩
        cases hl : ((List.finRange n).filter (fun j => v j)).filter
            (fun j : Fin n => ((⟨j.1, Nat.lt_of_lt_of_le j.isLt hN⟩ : Fin N) == i)) with
        | nil => have := (hmem ⟨i.1, hi⟩).mpr rfl; rw [hl] at this; simp at this
        | cons a rest =>
            have ha : a = ⟨i.1, hi⟩ := (hmem a).mp (by rw [hl]; simp)
            subst ha
            cases rest with
            | nil => rfl
            | cons b bs =>
                have hb : b = ⟨i.1, hi⟩ := (hmem b).mp (by rw [hl]; simp)
                subst hb; rw [hl] at hnd
                exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hnd).1
      · have hvf : v ⟨i.1, hi⟩ = false := Bool.eq_false_iff.mpr hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_eq_nil_iff]
        intro a ha
        have hva : v a = true := (List.mem_filter.mp ha).2
        simp only [beq_iff_eq]
        intro heq
        have ha_eq : a = ⟨i.1, hi⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
        subst ha_eq; exact hv hva
    rw [hfilt]; split_ifs <;> rfl
  · simp only [hi, ↓reduceDIte]
    rw [List.length_eq_zero_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro a _
    simp only [beq_iff_eq]
    intro heq
    have : a.1 = i.1 := by simpa using congrArg Fin.val heq
    exact hi (this ▸ a.isLt)

/-- Exact count of coordinate `i : Fin N` in `assemblePlayerStream pad activeItems x`. -/
theorem insertCount_assemble_activeItems {k n N : Nat} (hN : n ≤ N)
    (pad : List (Fin N)) (x : Fin k → Fin n → Bool) (i : Fin N) :
    insertCount (assemblePlayerStream pad (fun _ v => activeItems hN v) x) i =
      insertCount pad i +
        if h : i.1 < n then (Finset.univ.filter (fun p : Fin k => x p ⟨i.1, h⟩ = true)).card
        else 0 := by
  unfold assemblePlayerStream
  rw [insertCount_append]
  congr 1
  -- Count across `flatMap` over `List.finRange k`.
  have hflat : ∀ (L : List (Fin k)),
      insertCount (L.flatMap (fun p => activeItems hN (x p))) i =
        (L.map (fun p => insertCount (activeItems hN (x p)) i)).sum := by
    intro L; induction L with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, insertCount_append, ih]
  rw [hflat]
  have hsum : ((List.finRange k).map (fun p => insertCount (activeItems hN (x p)) i)).sum =
      ∑ p : Fin k, insertCount (activeItems hN (x p)) i := by
    rw [← Fin.sum_univ_def]
  rw [hsum]
  by_cases hi : i.1 < n
  · simp only [hi, ↓reduceDIte]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [insertCount_activeItems]
    simp [hi]
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun p _ => by rw [insertCount_activeItems]; simp [hi]

-- Helper: `2 * n` unit padding items on coordinates `[n, 3 * n)`.
private def padTwoN (n : Nat) : List (Fin (3 * n)) :=
  (List.finRange (2 * n)).map (fun j => ⟨n + j.1, by omega⟩)

private theorem insertCount_padTwoN (n : Nat) (i : Fin (3 * n)) :
    insertCount (padTwoN n) i = if n ≤ i.1 then 1 else 0 := by
  unfold insertCount padTwoN
  rw [List.count_eq_length_filter, List.filter_map]; dsimp only [Function.comp_def]
  by_cases hi : n ≤ i.1
  · simp only [hi, ↓reduceIte]
    have hlt : i.1 - n < 2 * n := by omega
    have hfilt : (List.finRange (2 * n)).filter
        (fun j : Fin (2 * n) => ((⟨n + j.1, by omega⟩ : Fin (3 * n)) == i)) = [⟨i.1 - n, hlt⟩] := by
      have hnd := (List.nodup_finRange (2 * n)).filter
        (fun j : Fin (2 * n) => ((⟨n + j.1, by omega⟩ : Fin (3 * n)) == i))
      have hmem : ∀ a : Fin (2 * n), a ∈ (List.finRange (2 * n)).filter
          (fun j : Fin (2 * n) => ((⟨n + j.1, by omega⟩ : Fin (3 * n)) == i)) ↔
          a = ⟨i.1 - n, hlt⟩ := by
        intro a; simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
        constructor
        · intro h
          have hv : n + a.1 = i.1 := by simpa using congrArg Fin.val h
          exact Fin.ext (by dsimp; omega)
        · intro h; subst h; exact Fin.ext (by dsimp; omega)
      cases hl : (List.finRange (2 * n)).filter
          (fun j : Fin (2 * n) => ((⟨n + j.1, by omega⟩ : Fin (3 * n)) == i)) with
      | nil => have := (hmem ⟨i.1 - n, hlt⟩).mpr rfl; rw [hl] at this; simp at this
      | cons a rest =>
          have ha : a = ⟨i.1 - n, hlt⟩ := (hmem a).mp (by rw [hl]; simp)
          subst ha
          cases rest with
          | nil => rfl
          | cons b bs =>
              have hb : b = ⟨i.1 - n, hlt⟩ := (hmem b).mp (by rw [hl]; simp)
              subst hb; rw [hl] at hnd
              exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hnd).1
    rw [hfilt]; rfl
  · simp only [hi, ↓reduceIte]
    rw [List.length_eq_zero_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro a _; simp only [beq_iff_eq]; intro heq
    have hv : n + a.1 = i.1 := by simpa using congrArg Fin.val heq
    omega

-- Shared core reduction from `MostlyDISJ_{n, l, 2 * l}` to `r`-pass `ε-ℓ_p` heavy hitters on `Fin (3 * n)`.
private theorem lp_hh_reduces_mostlydisj {n S r : Nat} {p ε δ : ℝ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hε_lo : (n : ℝ) ^ (-(1 / p)) < ε) (hε_hi : ε ≤ 1 / 2)
    (A : RandMultiPassStreamAlgo (Fin (3 * n)) (Finset (Fin (3 * n))) S)
    (hA : SolvesStreamLpHH A r p ε δ) :
    let l : Nat := Nat.ceil (ε * (6 * (n : ℝ)) ^ (1 / p))
    haveI : NeZero (2 * l) := ⟨by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h1 : (1 : ℝ) < ε * (6 * (n : ℝ)) ^ (1 / p) := by
        have h6 : (n : ℝ) ^ (1 / p) < (6 * (n : ℝ)) ^ (1 / p) :=
          Real.rpow_lt_rpow hn_pos.le (by linarith) (by positivity)
        have hmul : (n : ℝ) ^ (-(1 / p)) * (n : ℝ) ^ (1 / p) = 1 := by
          rw [← Real.rpow_add hn_pos]; simp
        have hε_pos : 0 < ε := lt_trans (Real.rpow_pos_of_pos hn_pos _) hε_lo
        nlinarith [mul_lt_mul_of_pos_left h6 hε_pos,
          mul_lt_mul_of_pos_right hε_lo (Real.rpow_pos_of_pos hn_pos (1 / p))]
      have hl2 : 2 ≤ l := Nat.lt_ceil.mpr (by simpa using h1)
      omega⟩
    2 ≤ l ∧
    SolvesPromise
      (streamAlgoToNIHProto A r (padTwoN n) (fun _ v => activeItems (by omega : n ≤ 3 * n) v)
        (fun H => decide (∃ j : Fin n, (⟨j.1, by omega⟩ : Fin (3 * n)) ∈ H)))
      (mostlyDisjValid n l (2 * l)) (mostlyDisjFn n l (2 * l)) δ := by
  intro l
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_pos : 0 < p := by linarith
  have hε_pos : 0 < ε := lt_trans (Real.rpow_pos_of_pos hn_pos _) hε_lo
  have hεp_gt : 1 < ε ^ p * (n : ℝ) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hn_pos _).le hε_lo hp_pos
    rw [← Real.rpow_mul hn_pos.le, show -(1 / p) * p = -1 by field_simp [hp_pos.ne'],
      Real.rpow_neg_one] at hpow
    have hmul := mul_lt_mul_of_pos_right hpow hn_pos
    rwa [inv_mul_cancel₀ hn_pos.ne'] at hmul
  have hεp_le : ε ^ p ≤ 1 / 2 := by
    calc ε ^ p ≤ (1 / 2 : ℝ) ^ p := Real.rpow_le_rpow hε_pos.le hε_hi hp_pos.le
      _ ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp
      _ = 1 / 2 := Real.rpow_one _
  have h6gt1 : (1 : ℝ) < ε * (6 * (n : ℝ)) ^ (1 / p) := by
    have h6 : (n : ℝ) ^ (1 / p) < (6 * (n : ℝ)) ^ (1 / p) :=
      Real.rpow_lt_rpow hn_pos.le (by linarith) (by positivity)
    have hmul : (n : ℝ) ^ (-(1 / p)) * (n : ℝ) ^ (1 / p) = 1 := by
      rw [← Real.rpow_add hn_pos]; simp
    nlinarith [mul_lt_mul_of_pos_left h6 hε_pos,
      mul_lt_mul_of_pos_right hε_lo (Real.rpow_pos_of_pos hn_pos (1 / p))]
  have hl2 : 2 ≤ l := Nat.lt_ceil.mpr (by simpa using h6gt1)
  have hnz : NeZero (2 * l) := ⟨by omega⟩
  refine ⟨hl2, ?_⟩
  refine streamAlgo_to_nih_solves A r (padTwoN n) (fun _ v => activeItems (by omega : n ≤ 3 * n) v)
    (fun H => decide (∃ j : Fin n, (⟨j.1, by omega⟩ : Fin (3 * n)) ∈ H))
    (mostlyDisjValid n l (2 * l)) (mostlyDisjFn n l (2 * l)) fun x hx => ?_
  let σ := assemblePlayerStream (padTwoN n) (fun _ v => activeItems (by omega : n ≤ 3 * n) v) x
  have hcnt_eq : ∀ i : Fin (3 * n),
      insertCount σ i = if h : i.1 < n then
        (Finset.univ.filter (fun q : Fin (2 * l) => x q ⟨i.1, h⟩ = true)).card
      else 1 := by
    intro i
    dsimp only [σ]
    rw [insertCount_assemble_activeItems, insertCount_padTwoN]
    by_cases hi : i.1 < n
    · have hnot : ¬(n ≤ i.1) := by omega
      simp [hi, hnot]
    · have hge : n ≤ i.1 := by omega
      simp [hi, hge]
  -- Check that on any `H` matching `IsStreamLpHeavyHitter p ε σ`, `decide (∃ j < n, j ∈ H) = mostlyDisjFn`.
  have hdec : ∀ H : Finset (Fin (3 * n)),
      (∀ i : Fin (3 * n), i ∈ H ↔ IsStreamLpHeavyHitter p ε σ i) →
      decide (∃ j : Fin n, (⟨j.1, by omega⟩ : Fin (3 * n)) ∈ H) = mostlyDisjFn n l (2 * l) x := by
    intro H hH
    rcases hx with hno | ⟨jStar, hj_cnt, hj_other⟩
    · -- NO instance: every active `j < n` has count ≤ 1, while `F_p(σ) ≥ 2 * n`.
      have hfn : mostlyDisjFn n l (2 * l) x = false := by
        unfold mostlyDisjFn; simp only [decide_eq_false_iff_not]; push Not
        intro j; have := hno j; omega
      rw [hfn, decide_eq_false_iff_not]; push Not
      intro j hj_mem
      have hhh := (hH ⟨j.1, by omega⟩).mp hj_mem
      unfold IsStreamLpHeavyHitter at hhh
      have hfp_ge : 2 * (n : ℝ) ≤ fpMoment p σ := by
        unfold fpMoment
        have hpad_sub : (Finset.univ.filter fun i : Fin (3 * n) => n ≤ i.1) ⊆ Finset.univ :=
          Finset.filter_subset _ _
        calc 2 * (n : ℝ)
            = ∑ i ∈ (Finset.univ.filter fun i : Fin (3 * n) => n ≤ i.1), (1 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                have hcard : (Finset.univ.filter fun i : Fin (3 * n) => n ≤ i.1).card = 2 * n := by
                  have himg : (Finset.univ.filter fun i : Fin (3 * n) => n ≤ i.1) =
                      Finset.univ.image (fun m : Fin (2 * n) => (⟨n + m.1, by omega⟩ : Fin (3 * n))) := by
                    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                    constructor
                    · intro hge; exact ⟨⟨i.1 - n, by omega⟩, Fin.ext (by dsimp; omega)⟩
                    · rintro ⟨m, rfl⟩; dsimp; omega
                  rw [himg, Finset.card_image_of_injective _
                    (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
                    Finset.card_univ, Fintype.card_fin]
                exact_mod_cast hcard.symm
          _ = ∑ i ∈ (Finset.univ.filter fun i : Fin (3 * n) => n ≤ i.1),
                (insertCount σ i : ℝ) ^ p := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hge : n ≤ i.1 := (Finset.mem_filter.mp hi).2
                rw [hcnt_eq i]; simp [show ¬(i.1 < n) by omega, Real.one_rpow]
          _ ≤ ∑ i : Fin (3 * n), (insertCount σ i : ℝ) ^ p :=
                Finset.sum_le_sum_of_subset_of_nonneg hpad_sub
                  fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hcj_le : (insertCount σ ⟨j.1, by omega⟩ : ℝ) ^ p ≤ 1 := by
        rw [hcnt_eq ⟨j.1, by omega⟩]; simp only [j.isLt, ↓reduceDIte]
        have h1 : (Finset.univ.filter (fun q : Fin (2 * l) => x q j = true)).card ≤ 1 := hno j
        have h1r : ((Finset.univ.filter (fun q : Fin (2 * l) => x q j = true)).card : ℝ) ≤ 1 := by
          exact_mod_cast h1
        calc ((Finset.univ.filter (fun q : Fin (2 * l) => x q j = true)).card : ℝ) ^ p
            ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow (Nat.cast_nonneg _) h1r hp_pos.le
          _ = 1 := Real.one_rpow p
      have hεp_2n : 2 < ε ^ p * (2 * (n : ℝ)) := by linarith
      have hle_fp := mul_le_mul_of_nonneg_left hfp_ge (Real.rpow_nonneg hε_pos.le p)
      linarith
    · -- YES instance: `jStar` has count `l`, all other coords have count `≤ 1`.
      have hfn : mostlyDisjFn n l (2 * l) x = true := by
        unfold mostlyDisjFn; simp only [decide_eq_true_eq]; exact ⟨jStar, by omega⟩
      rw [hfn, decide_eq_true_eq]
      refine ⟨jStar, (hH ⟨jStar.1, by omega⟩).mpr ?_⟩
      unfold IsStreamLpHeavyHitter
      have hcj : insertCount σ ⟨jStar.1, by omega⟩ = l := by
        rw [hcnt_eq ⟨jStar.1, by omega⟩]; simp only [jStar.isLt, ↓reduceDIte]
        exact hj_cnt
      rw [hcj]
      have hfp_le : fpMoment p σ ≤ (l : ℝ) ^ p + 3 * (n : ℝ) := by
        unfold fpMoment
        let iS : Fin (3 * n) := ⟨jStar.1, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iS), hcj]
        have hrest : ∑ i ∈ Finset.univ.erase iS, (insertCount σ i : ℝ) ^ p ≤ 3 * (n : ℝ) := by
          calc ∑ i ∈ Finset.univ.erase iS, (insertCount σ i : ℝ) ^ p
              ≤ ∑ _i ∈ Finset.univ.erase iS, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hne : i ≠ iS := (Finset.mem_erase.mp hi).1
                  have hci_le1 : insertCount σ i ≤ 1 := by
                    rw [hcnt_eq i]
                    by_cases hlt : i.1 < n
                    · simp only [hlt, ↓reduceDIte]
                      have hne' : (⟨i.1, hlt⟩ : Fin n) ≠ jStar := fun heq =>
                        hne (Fin.ext (by simpa using congrArg Fin.val heq))
                      exact hj_other ⟨i.1, hlt⟩ hne'
                    · simp [hlt]
                  have hci_r : (insertCount σ i : ℝ) ≤ 1 := by exact_mod_cast hci_le1
                  calc (insertCount σ i : ℝ) ^ p ≤ (1 : ℝ) ^ p :=
                          Real.rpow_le_rpow (Nat.cast_nonneg _) hci_r hp_pos.le
                    _ = 1 := Real.one_rpow p
            _ ≤ ∑ _i : Fin (3 * n), (1 : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    fun _ _ _ => zero_le_one
            _ = 3 * (n : ℝ) := by simp
        linarith
      have hlp_ge : 6 * (ε ^ p * (n : ℝ)) ≤ (l : ℝ) ^ p := by
        have hceil : ε * (6 * (n : ℝ)) ^ (1 / p) ≤ (l : ℝ) := Nat.le_ceil _
        calc 6 * (ε ^ p * (n : ℝ))
            = (ε * (6 * (n : ℝ)) ^ (1 / p)) ^ p := by
                rw [Real.mul_rpow hε_pos.le (Real.rpow_nonneg (by positivity) _),
                  ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
                ring
          _ ≤ (l : ℝ) ^ p := Real.rpow_le_rpow (by positivity) hceil hp_pos.le
      have hmul := mul_le_mul_of_nonneg_left hfp_le (Real.rpow_nonneg hε_pos.le p)
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg l) p]
  classical
  calc 1 - δ
      ≤ probEvent (A.evalDist r σ) (fun H => ∀ i : Fin (3 * n), i ∈ H ↔ IsStreamLpHeavyHitter p ε σ i) :=
          hA σ
    _ ≤ probEvent (A.evalDist r σ)
          (fun H => decide (∃ j : Fin n, (⟨j.1, by omega⟩ : Fin (3 * n)) ∈ H) =
            mostlyDisjFn n l (2 * l) x) := by
          unfold probEvent
          refine Finset.sum_le_sum fun H _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (hdec H h1) h2
          · exact (A.evalDist r σ).nonneg H
          · exact le_rfl

/-- **`Theorem 21` (Repaired `r`-Pass `δ`-Error `ε-ℓ_p` Heavy Hitters Lower Bound):**
For every `n ≥ 1`, `r ≥ 1`, `p ≥ 1`, strict `ε ∈ (n ^ (-1 / p), 1 / 2]`, and `0 < δ ≤ 1 / 3`,
every `r`-pass `δ`-error insertion-only streaming algorithm `A` solving `ε-ℓ_p`-heavy hitters on
`Fin (3 * n)` with `S` bits of space satisfies:
`min (n ^ (1 - 1 / p) / (768 * r * ε), n ^ (1 - 2 / p) * log (1 / δ) / (1843200 * r * ε ^ 2)) ≤ S`. -/
theorem kpw21_theorem21_lp_heavy_hitters_lb {n S r : Nat} {p ε δ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hp : 1 ≤ p)
    (hε_lo : (n : ℝ) ^ (-(1 / p)) < ε) (hε_hi : ε ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ13 : δ ≤ 1 / 3)
    (A : RandMultiPassStreamAlgo (Fin (3 * n)) (Finset (Fin (3 * n))) S)
    (hA : SolvesStreamLpHH A r p ε δ) :
    min ((n : ℝ) ^ (1 - 1 / p) / (768 * (r : ℝ) * ε))
        ((n : ℝ) ^ (1 - 2 / p) * Real.log (1 / δ) / (1843200 * (r : ℝ) * ε ^ 2)) ≤ (S : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hp_pos : 0 < p := by linarith
  have hε_pos : 0 < ε := lt_trans (Real.rpow_pos_of_pos hn_pos _) hε_lo
  set l : Nat := Nat.ceil (ε * (6 * (n : ℝ)) ^ (1 / p))
  obtain ⟨hl2, hsol⟩ := lp_hh_reduces_mostlydisj hn hp hε_lo hε_hi A hA
  have hnz : NeZero (2 * l) := ⟨by omega⟩
  have hlb := kpw21_theorem1_half_specialization hl2 hδ0 hδ13 _ hsol
  -- Upper-bound `2 * l ≤ 24 * ε * n ^ (1 / p)`.
  have h6gt1 : (1 : ℝ) < ε * (6 * (n : ℝ)) ^ (1 / p) := by
    have h6 : (n : ℝ) ^ (1 / p) < (6 * (n : ℝ)) ^ (1 / p) :=
      Real.rpow_lt_rpow hn_pos.le (by linarith) (by positivity)
    have hmul : (n : ℝ) ^ (-(1 / p)) * (n : ℝ) ^ (1 / p) = 1 := by
      rw [← Real.rpow_add hn_pos]; simp
    nlinarith [mul_lt_mul_of_pos_left h6 hε_pos,
      mul_lt_mul_of_pos_right hε_lo (Real.rpow_pos_of_pos hn_pos (1 / p))]
  have h6p_le : (6 : ℝ) ^ (1 / p) ≤ 6 := by
    calc (6 : ℝ) ^ (1 / p) ≤ (6 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ hp hp_pos.le)
      _ = 6 := Real.rpow_one 6
  have h2l_le : ((2 * l : Nat) : ℝ) ≤ 24 * ε * (n : ℝ) ^ (1 / p) := by
    have hlt : (l : ℝ) < ε * (6 * (n : ℝ)) ^ (1 / p) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (l : ℝ) ≤ 2 * (ε * (6 * (n : ℝ)) ^ (1 / p)) := by linarith
    have hmul : (6 * (n : ℝ)) ^ (1 / p) = (6 : ℝ) ^ (1 / p) * (n : ℝ) ^ (1 / p) :=
      Real.mul_rpow (by norm_num) hn_pos.le
    rw [hmul] at h2
    have hle6 : ε * ((6 : ℝ) ^ (1 / p) * (n : ℝ) ^ (1 / p)) ≤ 6 * ε * (n : ℝ) ^ (1 / p) := by
      have : 0 ≤ ε * (n : ℝ) ^ (1 / p) := mul_nonneg hε_pos.le (Real.rpow_nonneg hn_pos.le _)
      nlinarith
    push_cast; linarith
  have h2l_pos : (0 : ℝ) < ((2 * l : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * l)
  have hC : ((streamAlgoToNIHProto (k := 2 * l) A r (padTwoN n)
      (fun _ v => activeItems (by omega : n ≤ 3 * n) v)
      (fun H => decide (∃ j : Fin n, (⟨j.1, by omega⟩ : Fin (3 * n)) ∈ H))).C : ℝ) =
      (r : ℝ) * ((2 * l : Nat) : ℝ) * (S : ℝ) := by
    dsimp only [streamAlgoToNIHProto]; rw [Nat.cast_mul, Nat.cast_mul]
  rw [hC] at hlb
  have h1 : (n : ℝ) ^ (1 - 1 / p) / (768 * (r : ℝ) * ε) ≤
      (n : ℝ) / 32 / ((r : ℝ) * ((2 * l : Nat) : ℝ)) := by
    have hnum : (n : ℝ) ^ (1 - 1 / p) = (n : ℝ) / (n : ℝ) ^ (1 / p) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
    rw [hnum, div_div, div_div]
    refine div_le_div_of_nonneg_left hn_pos.le (by positivity) ?_
    have : 32 * (r : ℝ) * ((2 * l : Nat) : ℝ) ≤ 32 * (r : ℝ) * (24 * ε * (n : ℝ) ^ (1 / p)) :=
      mul_le_mul_of_nonneg_left h2l_le (by positivity)
    linarith
  have h2 : (n : ℝ) ^ (1 - 2 / p) * Real.log (1 / δ) / (1843200 * (r : ℝ) * ε ^ 2) ≤
      ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
        ((r : ℝ) * ((2 * l : Nat) : ℝ)) := by
    have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
    have hnum : (n : ℝ) ^ (1 - 2 / p) = (n : ℝ) / ((n : ℝ) ^ (1 / p)) ^ 2 := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one, ← Real.rpow_natCast ((n : ℝ) ^ (1 / p)) 2,
        ← Real.rpow_mul hn_pos.le]
      congr 2; push_cast; ring
    have hsq : ((2 * l : Nat) : ℝ) ^ 2 ≤ (24 * ε * (n : ℝ) ^ (1 / p)) ^ 2 :=
      pow_le_pow_left₀ h2l_pos.le h2l_le 2
    have hden : 3200 * (r : ℝ) * ((2 * l : Nat) : ℝ) ^ 2 ≤
        1843200 * (r : ℝ) * ε ^ 2 * ((n : ℝ) ^ (1 / p)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 3200 * (r : ℝ))
      calc 3200 * (r : ℝ) * ((2 * l : Nat) : ℝ) ^ 2
          ≤ 3200 * (r : ℝ) * (24 * ε * (n : ℝ) ^ (1 / p)) ^ 2 := this
        _ = 1843200 * (r : ℝ) * ε ^ 2 * ((n : ℝ) ^ (1 / p)) ^ 2 := by ring
    have hrhs_eq : ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
        ((r : ℝ) * ((2 * l : Nat) : ℝ)) =
        (n : ℝ) * Real.log (1 / δ) / (3200 * (r : ℝ) * ((2 * l : Nat) : ℝ) ^ 2) := by
      field_simp [h2l_pos.ne', hr_pos.ne']
    have hlhs_eq : (n : ℝ) ^ (1 - 2 / p) * Real.log (1 / δ) / (1843200 * (r : ℝ) * ε ^ 2) =
        (n : ℝ) * Real.log (1 / δ) / (1843200 * (r : ℝ) * ε ^ 2 * ((n : ℝ) ^ (1 / p)) ^ 2) := by
      rw [hnum]
      have hnp : (n : ℝ) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hr_pos.ne', hε_pos.ne', hnp]
    rw [hrhs_eq, hlhs_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hdiv : min ((n : ℝ) / 32)
        ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
      ((r : ℝ) * ((2 * l : Nat) : ℝ)) ≤ (S : ℝ) :=
    (div_le_iff₀ (mul_pos hr_pos h2l_pos)).mpr (by rw [mul_comm (S : ℝ)]; exact hlb)
  calc min ((n : ℝ) ^ (1 - 1 / p) / (768 * (r : ℝ) * ε))
        ((n : ℝ) ^ (1 - 2 / p) * Real.log (1 / δ) / (1843200 * (r : ℝ) * ε ^ 2))
      ≤ min ((n : ℝ) / 32 / ((r : ℝ) * ((2 * l : Nat) : ℝ)))
          (((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
            ((r : ℝ) * ((2 * l : Nat) : ℝ))) := min_le_min h1 h2
    _ = min ((n : ℝ) / 32)
          ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
          ((r : ℝ) * ((2 * l : Nat) : ℝ)) :=
            min_div_div_right (by positivity : (0 : ℝ) ≤ (r : ℝ) * ((2 * l : Nat) : ℝ)) _ _
    _ ≤ (S : ℝ) := hdiv

/-- **`Theorem 22` (Repaired Deterministic `r`-Pass `ε-ℓ_p` Heavy Hitters Lower Bound):**
For every `n ≥ 1`, `r ≥ 1`, `p ≥ 1`, and strict `ε ∈ (n ^ (-1 / p), 1 / 2]`, every deterministic
`r`-pass insertion-only streaming algorithm `A` solving `ε-ℓ_p`-heavy hitters on `Fin (3 * n)` with
`S` bits of space satisfies `n ^ (1 - 1 / p) / (768 * r * ε) ≤ S` (and `√n / (768 * r * ε) ≤ S`
at `p = 2`). -/
theorem kpw21_theorem22_det_lp_hh_lb {n S r : Nat} {p ε : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hp : 1 ≤ p)
    (hε_lo : (n : ℝ) ^ (-(1 / p)) < ε) (hε_hi : ε ≤ 1 / 2)
    (A : DetMultiPassStreamAlgo (Fin (3 * n)) (Finset (Fin (3 * n))) S)
    (hA : ∀ σ : List (Fin (3 * n)), ∀ i : Fin (3 * n),
      i ∈ A.eval r σ ↔ IsStreamLpHeavyHitter p ε σ i) :
    (n : ℝ) ^ (1 - 1 / p) / (768 * (r : ℝ) * ε) ≤ (S : ℝ) := by
  have hAr : SolvesStreamLpHH A.toRand r p ε 0 := by
    intro σ
    classical
    have hev : probEvent (A.toRand.evalDist r σ)
        (fun H => ∀ i : Fin (3 * n), i ∈ H ↔ IsStreamLpHeavyHitter p ε σ i) = 1 := by
      unfold probEvent RandMultiPassStreamAlgo.evalDist DetMultiPassStreamAlgo.toRand
        mapProbDist diracProbDist
      dsimp only
      rw [Finset.sum_eq_single (A.eval r σ)]
      · simp [hA σ]
      · intro H _ hne
        simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hp_pos : 0 < p := by linarith
  have hε_pos : 0 < ε := lt_trans (Real.rpow_pos_of_pos hn_pos _) hε_lo
  set l : Nat := Nat.ceil (ε * (6 * (n : ℝ)) ^ (1 / p))
  obtain ⟨hl2, hsol⟩ := lp_hh_reduces_mostlydisj hn hp hε_lo hε_hi A.toRand hAr
  have hnz : NeZero (2 * l) := ⟨by omega⟩
  have hlb := kpw21_theorem1_deterministic_lb hl2 (by omega : l < 2 * l) _ hsol
  have h1c : (1 - (l : ℝ) / ((2 * l : Nat) : ℝ)) ^ 2 / 8 = 1 / 32 := by
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    push_cast; field_simp [hl_pos.ne']; ring
  rw [h1c] at hlb
  have h6gt1 : (1 : ℝ) < ε * (6 * (n : ℝ)) ^ (1 / p) := by
    have h6 : (n : ℝ) ^ (1 / p) < (6 * (n : ℝ)) ^ (1 / p) :=
      Real.rpow_lt_rpow hn_pos.le (by linarith) (by positivity)
    have hmul : (n : ℝ) ^ (-(1 / p)) * (n : ℝ) ^ (1 / p) = 1 := by
      rw [← Real.rpow_add hn_pos]; simp
    nlinarith [mul_lt_mul_of_pos_left h6 hε_pos,
      mul_lt_mul_of_pos_right hε_lo (Real.rpow_pos_of_pos hn_pos (1 / p))]
  have h6p_le : (6 : ℝ) ^ (1 / p) ≤ 6 := by
    calc (6 : ℝ) ^ (1 / p) ≤ (6 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ hp hp_pos.le)
      _ = 6 := Real.rpow_one 6
  have h2l_le : ((2 * l : Nat) : ℝ) ≤ 24 * ε * (n : ℝ) ^ (1 / p) := by
    have hlt : (l : ℝ) < ε * (6 * (n : ℝ)) ^ (1 / p) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (l : ℝ) ≤ 2 * (ε * (6 * (n : ℝ)) ^ (1 / p)) := by linarith
    rw [Real.mul_rpow (by norm_num) hn_pos.le] at h2
    have hle6 : ε * ((6 : ℝ) ^ (1 / p) * (n : ℝ) ^ (1 / p)) ≤ 6 * ε * (n : ℝ) ^ (1 / p) := by
      have : 0 ≤ ε * (n : ℝ) ^ (1 / p) := mul_nonneg hε_pos.le (Real.rpow_nonneg hn_pos.le _)
      nlinarith
    push_cast; linarith
  have h2l_pos : (0 : ℝ) < ((2 * l : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * l)
  have hC : ((streamAlgoToNIHProto (k := 2 * l) A.toRand r (padTwoN n)
      (fun _ v => activeItems (by omega : n ≤ 3 * n) v)
      (fun H => decide (∃ j : Fin n, (⟨j.1, by omega⟩ : Fin (3 * n)) ∈ H))).C : ℝ) =
      (r : ℝ) * ((2 * l : Nat) : ℝ) * (S : ℝ) := by
    dsimp only [streamAlgoToNIHProto]; rw [Nat.cast_mul, Nat.cast_mul]
  rw [hC] at hlb
  have hnum : (n : ℝ) ^ (1 - 1 / p) = (n : ℝ) / (n : ℝ) ^ (1 / p) := by
    rw [Real.rpow_sub hn_pos, Real.rpow_one]
  rw [hnum, div_div, div_le_iff₀ (by positivity)]
  have hstep : (n : ℝ) ≤ 32 * ((r : ℝ) * ((2 * l : Nat) : ℝ) * (S : ℝ)) := by linarith
  have hmul : 32 * ((r : ℝ) * ((2 * l : Nat) : ℝ) * (S : ℝ)) ≤
      (S : ℝ) * ((n : ℝ) ^ (1 / p) * (768 * (r : ℝ) * ε)) := by
    have hS0 : 0 ≤ (S : ℝ) := Nat.cast_nonneg S
    have := mul_le_mul_of_nonneg_left h2l_le (mul_nonneg (by positivity : (0 : ℝ) ≤ 32 * (r : ℝ)) hS0)
    linarith
  linarith

end Theorems21And22LpHeavyHitters

/-! ## Section 4: `Theorem 2` — Multiplicative `(1 ± ε)` `F_p`-Estimation Lower Bound (`p ≥ 2`) -/

section Theorem2FpEstimation

/-- `r`-pass `δ`-error multiplicative `(1 ± ε)` `F_p`-estimation predicate on insertion-only streams
over `Fin n` (with finite output type `Out` decoded to `ℝ` via `val : Out → ℝ`). -/
def SolvesStreamFpEst {n S : Nat} {Out : Type} [Fintype Out]
    (A : RandMultiPassStreamAlgo (Fin n) Out S) (val : Out → ℝ)
    (r : Nat) (p ε δ : ℝ) : Prop :=
  open Classical in
  ∀ σ : List (Fin n),
    1 - δ ≤ probEvent (A.evalDist r σ)
      (fun o => (1 - ε) * fpMoment p σ ≤ val o ∧ val o ≤ (1 + ε) * fpMoment p σ)

/-- **`Theorem 2` (Multiplicative `(1 ± ε)` `F_p`-Moment Estimation Lower Bound, `p ≥ 2`):**
For every `n ≥ 1`, `r ≥ 1`, `p ≥ 2`, `0 < ε < 1`, `0 < δ ≤ 1 / 3`, and
`M = (1 + ε) / (1 - ε) + 1`, every `r`-pass `δ`-error insertion-only streaming algorithm `A`
approximating `F_p` within `1 ± ε` using `S` bits of space satisfies:
`min (n^(1 - 1/p) / (128 * r * M^(1/p)), n^(1 - 2/p) * log(1/δ) / (51200 * r * M^(2/p))) ≤ S`. -/
theorem kpw21_theorem2_fp_estimation_lb {n S r : Nat} {Out : Type} [Fintype Out]
    {p ε δ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hp : 2 ≤ p)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ13 : δ ≤ 1 / 3)
    (A : RandMultiPassStreamAlgo (Fin n) Out S) (val : Out → ℝ)
    (hA : SolvesStreamFpEst A val r p ε δ) :
    let M : ℝ := (1 + ε) / (1 - ε) + 1
    min ((n : ℝ) ^ (1 - 1 / p) / (128 * (r : ℝ) * M ^ (1 / p)))
        ((n : ℝ) ^ (1 - 2 / p) * Real.log (1 / δ) / (51200 * (r : ℝ) * M ^ (2 / p))) ≤
      (S : ℝ) := by
  intro M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hp_pos : 0 < p := by linarith
  have h1mε : 0 < 1 - ε := by linarith
  have hM_gt1 : 1 < M := by
    dsimp only [M]
    have : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) h1mε
    linarith
  have hMn_gt1 : 1 < M * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hroot_gt1 : 1 < (M * (n : ℝ)) ^ (1 / p) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / p) := (Real.one_rpow _).symm
      _ < (M * (n : ℝ)) ^ (1 / p) := Real.rpow_lt_rpow zero_le_one hMn_gt1 (by positivity)
  set l : Nat := Nat.ceil ((M * (n : ℝ)) ^ (1 / p))
  have hl2 : 2 ≤ l := Nat.lt_ceil.mpr (by simpa using hroot_gt1)
  have : NeZero (2 * l) := ⟨by omega⟩
  -- Reduce `MostlyDISJ_{n, l, 2 * l}` to `A` by thresholding `val o > (1 + ε) * n`.
  let dec : Out → Bool := fun o => decide ((1 + ε) * (n : ℝ) < val o)
  have hsol : SolvesPromise
      (streamAlgoToNIHProto A r [] (fun _ v => activeItems le_rfl v) dec)
      (mostlyDisjValid n l (2 * l)) (mostlyDisjFn n l (2 * l)) δ := by
    refine streamAlgo_to_nih_solves A r [] (fun _ v => activeItems le_rfl v) dec
      (mostlyDisjValid n l (2 * l)) (mostlyDisjFn n l (2 * l)) fun x hx => ?_
    let σ := assemblePlayerStream ([] : List (Fin n)) (fun _ v => activeItems le_rfl v) x
    have hcnt : ∀ j : Fin n, insertCount σ j =
        (Finset.univ.filter (fun q : Fin (2 * l) => x q j = true)).card := fun j => by
      dsimp only [σ]
      rw [insertCount_assemble_activeItems]
      simp [insertCount, j.isLt]
    have himp : ∀ o : Out,
        ((1 - ε) * fpMoment p σ ≤ val o ∧ val o ≤ (1 + ε) * fpMoment p σ) →
        dec o = mostlyDisjFn n l (2 * l) x := by
      intro o ⟨hlo, hhi⟩
      rcases hx with hno | ⟨jStar, hj_cnt, _⟩
      · -- NO case: `fpMoment p σ ≤ n`, so `val o ≤ (1 + ε) * n`.
        have hfp_le : fpMoment p σ ≤ (n : ℝ) := by
          unfold fpMoment
          calc ∑ j : Fin n, (insertCount σ j : ℝ) ^ p
              ≤ ∑ _j : Fin n, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [hcnt j]
                  have h1 : ((Finset.univ.filter (fun q : Fin (2 * l) => x q j = true)).card : ℝ) ≤ 1 := by
                    exact_mod_cast hno j
                  calc _ ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hp_pos.le
                    _ = 1 := Real.one_rpow p
            _ = (n : ℝ) := by simp
        have hfn : mostlyDisjFn n l (2 * l) x = false := by
          unfold mostlyDisjFn; simp only [decide_eq_false_iff_not]; push Not
          intro j; have := hno j; omega
        rw [hfn]; dsimp only [dec]; simp only [decide_eq_false_iff_not]
        nlinarith
      · -- YES case: `fpMoment p σ ≥ l^p ≥ M * n`, so `val o ≥ (1 - ε) * M * n > (1 + ε) * n`.
        have hlp_ge : M * (n : ℝ) ≤ (l : ℝ) ^ p := by
          have hc : (M * (n : ℝ)) ^ (1 / p) ≤ (l : ℝ) := Nat.le_ceil _
          calc M * (n : ℝ) = ((M * (n : ℝ)) ^ (1 / p)) ^ p := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
            _ ≤ (l : ℝ) ^ p := Real.rpow_le_rpow (by positivity) hc hp_pos.le
        have hfp_ge : M * (n : ℝ) ≤ fpMoment p σ := by
          unfold fpMoment
          have hsingle : (insertCount σ jStar : ℝ) ^ p ≤ ∑ j : Fin n, (insertCount σ j : ℝ) ^ p :=
            Finset.single_le_sum (fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.mem_univ jStar)
          unfold boolWeight at hj_cnt
          rw [hcnt jStar, hj_cnt] at hsingle
          exact hlp_ge.trans hsingle
        have hval_gt : (1 + ε) * (n : ℝ) < val o := by
          have h1 : (1 - ε) * (M * (n : ℝ)) = (1 + ε + (1 - ε)) * (n : ℝ) := by
            dsimp only [M]; field_simp [h1mε.ne']
          nlinarith
        have hfn : mostlyDisjFn n l (2 * l) x = true := by
          unfold mostlyDisjFn; simp only [decide_eq_true_eq]; exact ⟨jStar, by omega⟩
        rw [hfn]; dsimp only [dec]; simp only [decide_eq_true_eq]; exact hval_gt
    classical
    calc 1 - δ
        ≤ probEvent (A.evalDist r σ)
            (fun o => (1 - ε) * fpMoment p σ ≤ val o ∧ val o ≤ (1 + ε) * fpMoment p σ) := hA σ
      _ ≤ probEvent (A.evalDist r σ) (fun o => dec o = mostlyDisjFn n l (2 * l) x) := by
            unfold probEvent
            refine Finset.sum_le_sum fun o _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd (himp o h1) h2
            · exact (A.evalDist r σ).nonneg o
            · exact le_rfl
  have hlb := kpw21_theorem1_half_specialization hl2 hδ0 hδ13 _ hsol
  have h2l_le : ((2 * l : Nat) : ℝ) ≤ 4 * (M * (n : ℝ)) ^ (1 / p) := by
    have hlt : (l : ℝ) < (M * (n : ℝ)) ^ (1 / p) + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast; linarith
  have h2l_pos : (0 : ℝ) < ((2 * l : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * l)
  have hC : ((streamAlgoToNIHProto (k := 2 * l) A r [] (fun _ v => activeItems le_rfl v) dec).C : ℝ) =
      (r : ℝ) * ((2 * l : Nat) : ℝ) * (S : ℝ) := by
    dsimp only [streamAlgoToNIHProto]; rw [Nat.cast_mul, Nat.cast_mul]
  rw [hC] at hlb
  have hMn_split : (M * (n : ℝ)) ^ (1 / p) = M ^ (1 / p) * (n : ℝ) ^ (1 / p) :=
    Real.mul_rpow (by linarith) hn_pos.le
  have h1 : (n : ℝ) ^ (1 - 1 / p) / (128 * (r : ℝ) * M ^ (1 / p)) ≤
      (n : ℝ) / 32 / ((r : ℝ) * ((2 * l : Nat) : ℝ)) := by
    have hnum : (n : ℝ) ^ (1 - 1 / p) = (n : ℝ) / (n : ℝ) ^ (1 / p) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
    rw [hnum, div_div, div_div]
    refine div_le_div_of_nonneg_left hn_pos.le (by positivity) ?_
    have : 32 * (r : ℝ) * ((2 * l : Nat) : ℝ) ≤ 32 * (r : ℝ) * (4 * (M ^ (1 / p) * (n : ℝ) ^ (1 / p))) := by
      rw [← hMn_split]; exact mul_le_mul_of_nonneg_left h2l_le (by positivity)
    linarith
  have h2 : (n : ℝ) ^ (1 - 2 / p) * Real.log (1 / δ) / (51200 * (r : ℝ) * M ^ (2 / p)) ≤
      ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
        ((r : ℝ) * ((2 * l : Nat) : ℝ)) := by
    have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
    have hM_pos : 0 < M := by linarith
    have hnum : (n : ℝ) ^ (1 - 2 / p) = (n : ℝ) / ((n : ℝ) ^ (1 / p)) ^ 2 := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one, ← Real.rpow_natCast ((n : ℝ) ^ (1 / p)) 2,
        ← Real.rpow_mul hn_pos.le]
      congr 2; push_cast; ring
    have hM2p : M ^ (2 / p) = (M ^ (1 / p)) ^ 2 := by
      rw [← Real.rpow_natCast (M ^ (1 / p)) 2, ← Real.rpow_mul hM_pos.le]
      congr 1; push_cast; ring
    have hsq : ((2 * l : Nat) : ℝ) ^ 2 ≤ (4 * (M ^ (1 / p) * (n : ℝ) ^ (1 / p))) ^ 2 := by
      rw [← hMn_split]; exact pow_le_pow_left₀ h2l_pos.le h2l_le 2
    have hden : 3200 * (r : ℝ) * ((2 * l : Nat) : ℝ) ^ 2 ≤
        51200 * (r : ℝ) * (M ^ (1 / p)) ^ 2 * ((n : ℝ) ^ (1 / p)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 3200 * (r : ℝ))
      calc 3200 * (r : ℝ) * ((2 * l : Nat) : ℝ) ^ 2
          ≤ 3200 * (r : ℝ) * (4 * (M ^ (1 / p) * (n : ℝ) ^ (1 / p))) ^ 2 := this
        _ = 51200 * (r : ℝ) * (M ^ (1 / p)) ^ 2 * ((n : ℝ) ^ (1 / p)) ^ 2 := by ring
    have hrhs_eq : ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
        ((r : ℝ) * ((2 * l : Nat) : ℝ)) =
        (n : ℝ) * Real.log (1 / δ) / (3200 * (r : ℝ) * ((2 * l : Nat) : ℝ) ^ 2) := by
      field_simp [h2l_pos.ne', hr_pos.ne']
    have hlhs_eq : (n : ℝ) ^ (1 - 2 / p) * Real.log (1 / δ) / (51200 * (r : ℝ) * M ^ (2 / p)) =
        (n : ℝ) * Real.log (1 / δ) /
          (51200 * (r : ℝ) * (M ^ (1 / p)) ^ 2 * ((n : ℝ) ^ (1 / p)) ^ 2) := by
      rw [hnum, hM2p]
      have hnp : (n : ℝ) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      have hmp : M ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
      field_simp [hr_pos.ne', hnp, hmp]
    rw [hrhs_eq, hlhs_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hdiv : min ((n : ℝ) / 32)
        ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
      ((r : ℝ) * ((2 * l : Nat) : ℝ)) ≤ (S : ℝ) :=
    (div_le_iff₀ (mul_pos hr_pos h2l_pos)).mpr (by rw [mul_comm (S : ℝ)]; exact hlb)
  calc min ((n : ℝ) ^ (1 - 1 / p) / (128 * (r : ℝ) * M ^ (1 / p)))
        ((n : ℝ) ^ (1 - 2 / p) * Real.log (1 / δ) / (51200 * (r : ℝ) * M ^ (2 / p)))
      ≤ min ((n : ℝ) / 32 / ((r : ℝ) * ((2 * l : Nat) : ℝ)))
          (((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
            ((r : ℝ) * ((2 * l : Nat) : ℝ))) := min_le_min h1 h2
    _ = min ((n : ℝ) / 32)
          ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
          ((r : ℝ) * ((2 * l : Nat) : ℝ)) :=
            min_div_div_right (by positivity : (0 : ℝ) ≤ (r : ℝ) * ((2 * l : Nat) : ℝ)) _ _
    _ ≤ (S : ℝ) := hdiv

end Theorem2FpEstimation

/-! ## Section 5: Repaired Zipfian / Power-Law Heavy Hitters (`Theorem 24`) -/

section Theorem24Zipfian

/-- Truncated generalized harmonic sum `H_s^{(n)} = ∑_{j=1}^n j^{-s}`. -/
noncomputable def harmSum (s : ℝ) (n : Nat) : ℝ :=
  ∑ j : Fin n, ((j.1 + 1 : ℝ)) ^ (-s)

/-- **`[KPW21-E6]` Zipfian `2 ^ p` Factor Witness:**
For `p = 2` and `ζ = 1`, raising the Zipfian padding frequency `2 * n ^ ζ * j ^ (-ζ)` to the
`p`-th power yields `2 ^ p = 4` times `n ^ (p * ζ) * j ^ (-p * ζ)` (strictly exceeding the
printed factor `2` in `KPW '21` L1064). -/
theorem kpw21_e6_zipf_two_pow_p_witness (n : Nat) :
    let p : ℝ := 2
    let ζ : ℝ := 1
    (2 * (n : ℝ) ^ ζ * (2 : ℝ) ^ (-ζ)) ^ p = (2 : ℝ) ^ p * (n : ℝ) ^ (p * ζ) * (2 : ℝ) ^ (-(p * ζ)) ∧
    (2 : ℝ) < (2 : ℝ) ^ p := by
  dsimp only
  refine ⟨?_, by norm_num⟩
  norm_num; ring

/-- Power-law padding multiplicity at padding index `j : Fin n` (`pad 0 = ⌈n^ζ⌉`,
`pad j = ⌊2 * n^ζ / (j + 1)^ζ⌋` for `j ≥ 1`). -/
noncomputable def zipfPadFreq (n : Nat) (ζ : ℝ) (j : Fin n) : Nat :=
  if j.1 = 0 then Nat.ceil ((n : ℝ) ^ ζ)
  else Nat.floor (2 * (n : ℝ) ^ ζ / ((j.1 + 1 : ℝ)) ^ ζ)

/-- Explicit power-law padding stream on coordinates `[n, 2 * n)` of `Fin (2 * n)`. -/
noncomputable def zipfPadStream (n : Nat) (ζ : ℝ) : List (Fin (2 * n)) :=
  (List.finRange n).flatMap (fun j => List.replicate (zipfPadFreq n ζ j) ⟨n + j.1, by omega⟩)

-- Exact frequency count of `i : Fin (2 * n)` in `zipfPadStream n ζ`.
private theorem insertCount_zipfPadStream (n : Nat) (ζ : ℝ) (i : Fin (2 * n)) :
    insertCount (zipfPadStream n ζ) i =
      if h : n ≤ i.1 then zipfPadFreq n ζ ⟨i.1 - n, by omega⟩ else 0 := by
  unfold insertCount zipfPadStream
  have hflat : ∀ L : List (Fin n),
      (L.flatMap (fun j => List.replicate (zipfPadFreq n ζ j) (⟨n + j.1, by omega⟩ : Fin (2 * n)))).count i =
        (L.map (fun j => (List.replicate (zipfPadFreq n ζ j) (⟨n + j.1, by omega⟩ : Fin (2 * n))).count i)).sum := by
    intro L; induction L with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, List.count_append, ih]
  rw [hflat, ← Fin.sum_univ_def]
  by_cases hi : n ≤ i.1
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨i.1 - n, by omega⟩ : Fin n)]
    · have heq : (⟨n + (i.1 - n), by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp; omega)
      rw [heq, List.count_replicate_self]
    · intro j _ hne
      have hne' : (⟨n + j.1, by omega⟩ : Fin (2 * n)) ≠ i := fun h => by
        have hv : n + j.1 = i.1 := by simpa using congrArg Fin.val h
        exact hne (Fin.ext (by dsimp; omega))
      rw [List.count_replicate]; simp [hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne' : (⟨n + j.1, by omega⟩ : Fin (2 * n)) ≠ i := fun h => by
      have hv : n + j.1 = i.1 := by simpa using congrArg Fin.val h
      exact hi (by omega)
    rw [List.count_replicate]; simp [hne']

/-- **`Theorem 24` (Repaired Zipfian / Power-Law `ε-ℓ_p` Heavy Hitters Lower Bound):**
For every `n ≥ 2`, `r ≥ 1`, `p ≥ 1`, `ζ ∈ (1 / p, 1]`, `0 < δ ≤ 1 / 3`, and every `ε` satisfying
strict `(n : ℝ) ^ (-ζ) < ε` and the repaired `2 ^ p` upper range
`ε ^ p ≤ (3 + (2 : ℝ) ^ p * (harmSum (p * ζ) n - 1))⁻¹`, every `r`-pass `δ`-error streaming
algorithm solving `ε-ℓ_p`-heavy hitters on `Fin (2 * n)` (even restricted to power-law vectors
satisfying `zipfPadFreq n ζ j ≤ 2 * l / (j + 1)^ζ`) satisfies:
`min (n ^ (1 - ζ) / (128 * r), n ^ (1 - 2 * ζ) * log (1 / δ) / (51200 * r)) ≤ S`. -/
theorem kpw21_theorem24_zipfian_hh_lb {n S r : Nat} {p ζ ε δ : ℝ}
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hp : 1 ≤ p)
    (hζ_lo : 1 / p < ζ) (_hζ_hi : ζ ≤ 1)
    (hε_lo : (n : ℝ) ^ (-ζ) < ε)
    (hε_hi : ε ^ p ≤ (3 + (2 : ℝ) ^ p * (harmSum (p * ζ) n - 1))⁻¹)
    (hδ0 : 0 < δ) (hδ13 : δ ≤ 1 / 3)
    (A : RandMultiPassStreamAlgo (Fin (2 * n)) (Finset (Fin (2 * n))) S)
    (hA : SolvesStreamLpHH A r p ε δ) :
    min ((n : ℝ) ^ (1 - ζ) / (128 * (r : ℝ)))
        ((n : ℝ) ^ (1 - 2 * ζ) * Real.log (1 / δ) / (51200 * (r : ℝ))) ≤ (S : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hp_pos : 0 < p := by linarith
  have hζ_pos : 0 < ζ := lt_trans (by positivity) hζ_lo
  have hε_pos : 0 < ε := lt_trans (Real.rpow_pos_of_pos hn_pos _) hε_lo
  have hpζ_gt1 : 1 < p * ζ := by rw [div_lt_iff₀ hp_pos] at hζ_lo; linarith
  have hnz_gt1 : 1 < (n : ℝ) ^ ζ := by
    calc (1 : ℝ) = (1 : ℝ) ^ ζ := (Real.one_rpow ζ).symm
      _ < (n : ℝ) ^ ζ := Real.rpow_lt_rpow zero_le_one hn_gt1 hζ_pos
  set l : Nat := Nat.ceil ((n : ℝ) ^ ζ)
  have hl2 : 2 ≤ l := Nat.lt_ceil.mpr (by simpa using hnz_gt1)
  have : NeZero (2 * l) := ⟨by omega⟩
  have hεp_gt : 1 < ε ^ p * (n : ℝ) ^ (p * ζ) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hn_pos _).le hε_lo hp_pos
    rw [← Real.rpow_mul hn_pos.le] at hpow
    have hmul := mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hn_pos (p * ζ))
    rw [← Real.rpow_add hn_pos] at hmul
    have hzero : -ζ * p + p * ζ = 0 := by ring
    rwa [hzero, Real.rpow_zero] at hmul
  have hharm_ge1 : 1 ≤ harmSum (p * ζ) n := by
    unfold harmSum
    let j0 : Fin n := ⟨0, by omega⟩
    have h0 : (((j0.1 + 1 : ℝ))) ^ (-(p * ζ)) ≤
        ∑ j : Fin n, ((j.1 + 1 : ℝ)) ^ (-(p * ζ)) :=
      Finset.single_le_sum (f := fun j : Fin n => ((j.1 + 1 : ℝ)) ^ (-(p * ζ)))
        (fun j _ => Real.rpow_nonneg (by positivity) _) (Finset.mem_univ j0)
    dsimp only [j0] at h0
    simpa [Real.one_rpow] using h0
  -- Reduce `MostlyDISJ_{n, l, 2 * l}` via `zipfPadStream n ζ`.
  let dec : Finset (Fin (2 * n)) → Bool :=
    fun H => decide (∃ j : Fin n, (⟨j.1, by omega⟩ : Fin (2 * n)) ∈ H)
  have hsol : SolvesPromise
      (streamAlgoToNIHProto A r (zipfPadStream n ζ)
        (fun _ v => activeItems (by omega : n ≤ 2 * n) v) dec)
      (mostlyDisjValid n l (2 * l)) (mostlyDisjFn n l (2 * l)) δ := by
    refine streamAlgo_to_nih_solves A r (zipfPadStream n ζ)
      (fun _ v => activeItems (by omega : n ≤ 2 * n) v) dec
      (mostlyDisjValid n l (2 * l)) (mostlyDisjFn n l (2 * l)) fun x hx => ?_
    let σ := assemblePlayerStream (zipfPadStream n ζ)
      (fun _ v => activeItems (by omega : n ≤ 2 * n) v) x
    have hcnt_eq : ∀ i : Fin (2 * n),
        insertCount σ i = if h : i.1 < n then
          (Finset.univ.filter (fun q : Fin (2 * l) => x q ⟨i.1, h⟩ = true)).card
        else zipfPadFreq n ζ ⟨i.1 - n, by omega⟩ := by
      intro i; dsimp only [σ]
      rw [insertCount_assemble_activeItems, insertCount_zipfPadStream]
      by_cases hi : i.1 < n
      · have hnot : ¬(n ≤ i.1) := by omega
        simp [hi, hnot]
      · have hge : n ≤ i.1 := by omega
        simp [hi, hge]
    have hdec : ∀ H : Finset (Fin (2 * n)),
        (∀ i : Fin (2 * n), i ∈ H ↔ IsStreamLpHeavyHitter p ε σ i) →
        dec H = mostlyDisjFn n l (2 * l) x := by
      intro H hH
      rcases hx with hno | ⟨jStar, hj_cnt, hj_other⟩
      · -- NO case: padding coord `n + 0` has count `l ≥ n ^ ζ`, so `F_p(σ) ≥ n ^ (p * ζ)`.
        have hfn : mostlyDisjFn n l (2 * l) x = false := by
          unfold mostlyDisjFn; simp only [decide_eq_false_iff_not]; push Not
          intro j; have := hno j; omega
        rw [hfn]; dsimp only [dec]; simp only [decide_eq_false_iff_not]; push Not
        intro j hj_mem
        have hhh := (hH ⟨j.1, by omega⟩).mp hj_mem
        unfold IsStreamLpHeavyHitter at hhh
        have hfp_ge : (n : ℝ) ^ (p * ζ) ≤ fpMoment p σ := by
          unfold fpMoment
          let i0 : Fin (2 * n) := ⟨n, by omega⟩
          have hs := Finset.single_le_sum (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg (insertCount σ i)) p)
            (Finset.mem_univ i0)
          have hc0 : insertCount σ i0 = l := by
            rw [hcnt_eq i0]; dsimp only [i0, zipfPadFreq, l]; simp
          rw [hc0] at hs
          have hlp : (n : ℝ) ^ (p * ζ) ≤ (l : ℝ) ^ p := by
            calc (n : ℝ) ^ (p * ζ) = ((n : ℝ) ^ ζ) ^ p := by
                  rw [← Real.rpow_mul hn_pos.le, mul_comm]
              _ ≤ (l : ℝ) ^ p := Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hp_pos.le
          exact hlp.trans hs
        have hcj_le : (insertCount σ ⟨j.1, by omega⟩ : ℝ) ^ p ≤ 1 := by
          rw [hcnt_eq ⟨j.1, by omega⟩]; simp only [j.isLt, ↓reduceDIte]
          have h1r : ((Finset.univ.filter (fun q : Fin (2 * l) => x q j = true)).card : ℝ) ≤ 1 := by
            exact_mod_cast hno j
          calc _ ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow (Nat.cast_nonneg _) h1r hp_pos.le
            _ = 1 := Real.one_rpow p
        have hmul := mul_le_mul_of_nonneg_left hfp_ge (Real.rpow_nonneg hε_pos.le p)
        linarith
      · -- YES case: `F_p(σ) ≤ (3 + 2 ^ p * (harmSum (p * ζ) n - 1)) * l ^ p`.
        have hfn : mostlyDisjFn n l (2 * l) x = true := by
          unfold mostlyDisjFn; simp only [decide_eq_true_eq]; exact ⟨jStar, by omega⟩
        rw [hfn]; dsimp only [dec]; simp only [decide_eq_true_eq]
        refine ⟨jStar, (hH ⟨jStar.1, by omega⟩).mpr ?_⟩
        unfold IsStreamLpHeavyHitter
        have hcj : insertCount σ ⟨jStar.1, by omega⟩ = l := by
          rw [hcnt_eq ⟨jStar.1, by omega⟩]; simp only [jStar.isLt, ↓reduceDIte]
          exact hj_cnt
        rw [hcj]
        have hlp_ge_npζ : (n : ℝ) ^ (p * ζ) ≤ (l : ℝ) ^ p := by
          calc (n : ℝ) ^ (p * ζ) = ((n : ℝ) ^ ζ) ^ p := by
                rw [← Real.rpow_mul hn_pos.le, mul_comm]
            _ ≤ (l : ℝ) ^ p := Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hp_pos.le
        have hn_le_lp : (n : ℝ) ≤ (l : ℝ) ^ p := by
          calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (n : ℝ) ^ (p * ζ) := Real.rpow_le_rpow_of_exponent_le hn_gt1.le hpζ_gt1.le
            _ ≤ (l : ℝ) ^ p := hlp_ge_npζ
        -- Split `fpMoment p σ` into active `[0, n)` and padding `[n, 2 * n)`.
        have hsplit_fp : fpMoment p σ =
            (∑ j : Fin n, (insertCount σ ⟨j.1, by omega⟩ : ℝ) ^ p) +
            (∑ j : Fin n, (zipfPadFreq n ζ j : ℝ) ^ p) := by
          unfold fpMoment
          let e : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
            { toFun := fun i => if h : i.1 < n then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - n, by omega⟩
              invFun := fun s => match s with
                | Sum.inl j => ⟨j.1, by omega⟩
                | Sum.inr j => ⟨n + j.1, by omega⟩
              left_inv := fun i => by
                dsimp only; split_ifs with h
                · rfl
                · exact Fin.ext (by dsimp; omega)
              right_inv := fun s => by
                cases s with
                | inl j => simp [j.isLt]
                | inr j =>
                    have hnot : ¬(n + j.1 < n) := by omega
                    simp only [hnot, ↓reduceDIte]
                    exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
          have heq_sum := Fintype.sum_equiv e (fun i : Fin (2 * n) => (insertCount σ i : ℝ) ^ p)
            (fun s => match s with
              | Sum.inl j => (insertCount σ ⟨j.1, by omega⟩ : ℝ) ^ p
              | Sum.inr j => (zipfPadFreq n ζ j : ℝ) ^ p) (fun i => by
            by_cases h : i.1 < n
            · have he : e i = Sum.inl ⟨i.1, h⟩ := by dsimp only [e]; simp [h]
              rw [he]
            · have he : e i = Sum.inr ⟨i.1 - n, by omega⟩ := by dsimp only [e]; simp [h]
              rw [he, hcnt_eq i]; simp [h])
          rw [heq_sum, Fintype.sum_sum_type]
        have hact_le : (∑ j : Fin n, (insertCount σ ⟨j.1, by omega⟩ : ℝ) ^ p) ≤
            (l : ℝ) ^ p + (n : ℝ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jStar), hcj]
          have hr : ∑ j ∈ Finset.univ.erase jStar, (insertCount σ ⟨j.1, by omega⟩ : ℝ) ^ p ≤
              (n : ℝ) := by
            calc ∑ j ∈ Finset.univ.erase jStar, (insertCount σ ⟨j.1, by omega⟩ : ℝ) ^ p
                ≤ ∑ _j ∈ Finset.univ.erase jStar, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun j hj => ?_
                    have hne : j ≠ jStar := (Finset.mem_erase.mp hj).1
                    rw [hcnt_eq ⟨j.1, by omega⟩]; simp only [j.isLt, ↓reduceDIte]
                    have h1r : ((Finset.univ.filter (fun q : Fin (2 * l) => x q j = true)).card : ℝ) ≤ 1 := by
                      exact_mod_cast hj_other j hne
                    calc _ ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow (Nat.cast_nonneg _) h1r hp_pos.le
                      _ = 1 := Real.one_rpow p
              _ ≤ ∑ _j : Fin n, (1 : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                      fun _ _ _ => zero_le_one
              _ = (n : ℝ) := by simp
          linarith
        have hpad_le : (∑ j : Fin n, (zipfPadFreq n ζ j : ℝ) ^ p) ≤
            (l : ℝ) ^ p + (2 : ℝ) ^ p * (harmSum (p * ζ) n - 1) * (l : ℝ) ^ p := by
          let j0 : Fin n := ⟨0, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
          have hz0 : (zipfPadFreq n ζ j0 : ℝ) ^ p = (l : ℝ) ^ p := by
            dsimp only [zipfPadFreq, j0, l]; simp
          rw [hz0]
          have hsum_er : ∑ j ∈ Finset.univ.erase j0, ((j.1 + 1 : ℝ)) ^ (-(p * ζ)) =
              harmSum (p * ζ) n - 1 := by
            unfold harmSum
            have hadd := Finset.add_sum_erase Finset.univ
              (fun j : Fin n => ((j.1 + 1 : ℝ)) ^ (-(p * ζ))) (Finset.mem_univ j0)
            have h0v : (((j0.1 + 1 : ℝ)) ^ (-(p * ζ))) = 1 := by dsimp only [j0]; simp
            linarith
          have hrest : ∑ j ∈ Finset.univ.erase j0, (zipfPadFreq n ζ j : ℝ) ^ p ≤
              (2 : ℝ) ^ p * (harmSum (p * ζ) n - 1) * (l : ℝ) ^ p := by
            rw [← hsum_er, mul_assoc, mul_comm (∑ j ∈ Finset.univ.erase j0, _) ((l : ℝ) ^ p),
              ← mul_assoc, Finset.mul_sum]
            refine Finset.sum_le_sum fun j hj => ?_
            have hne : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hfl : (zipfPadFreq n ζ j : ℝ) ≤ 2 * (n : ℝ) ^ ζ / ((j.1 + 1 : ℝ)) ^ ζ := by
              dsimp only [zipfPadFreq]; simp only [hne, ↓reduceIte]
              exact Nat.floor_le (by positivity)
            have hjp : 0 < ((j.1 + 1 : ℝ)) := by positivity
            calc (zipfPadFreq n ζ j : ℝ) ^ p
                ≤ (2 * (n : ℝ) ^ ζ / ((j.1 + 1 : ℝ)) ^ ζ) ^ p :=
                    Real.rpow_le_rpow (Nat.cast_nonneg _) hfl hp_pos.le
              _ = (2 : ℝ) ^ p * ((n : ℝ) ^ ζ) ^ p / (((j.1 + 1 : ℝ)) ^ ζ) ^ p := by
                    rw [Real.div_rpow (by positivity) (by positivity),
                      Real.mul_rpow (by norm_num) (by positivity)]
              _ = (2 : ℝ) ^ p * (n : ℝ) ^ (p * ζ) * ((j.1 + 1 : ℝ)) ^ (-(p * ζ)) := by
                    rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hjp.le, mul_comm ζ p,
                      div_eq_mul_inv, ← Real.rpow_neg hjp.le]
              _ ≤ (2 : ℝ) ^ p * (l : ℝ) ^ p * ((j.1 + 1 : ℝ)) ^ (-(p * ζ)) := by
                    refine mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hlp_ge_npζ (by positivity))
                      (Real.rpow_nonneg hjp.le _)
          linarith
        have hfp_le : fpMoment p σ ≤ (3 + (2 : ℝ) ^ p * (harmSum (p * ζ) n - 1)) * (l : ℝ) ^ p := by
          rw [hsplit_fp]; linarith
        have hdenom_pos : 0 < 3 + (2 : ℝ) ^ p * (harmSum (p * ζ) n - 1) := by
          have : 0 ≤ (2 : ℝ) ^ p * (harmSum (p * ζ) n - 1) :=
            mul_nonneg (by positivity) (by linarith)
          linarith
        calc ε ^ p * fpMoment p σ
            ≤ (3 + (2 : ℝ) ^ p * (harmSum (p * ζ) n - 1))⁻¹ *
                ((3 + (2 : ℝ) ^ p * (harmSum (p * ζ) n - 1)) * (l : ℝ) ^ p) :=
                mul_le_mul hε_hi hfp_le (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
                  (by positivity)
          _ = (l : ℝ) ^ p := by rw [← mul_assoc, inv_mul_cancel₀ hdenom_pos.ne', one_mul]
    classical
    calc 1 - δ
        ≤ probEvent (A.evalDist r σ)
            (fun H => ∀ i : Fin (2 * n), i ∈ H ↔ IsStreamLpHeavyHitter p ε σ i) := hA σ
      _ ≤ probEvent (A.evalDist r σ) (fun H => dec H = mostlyDisjFn n l (2 * l) x) := by
            unfold probEvent
            refine Finset.sum_le_sum fun H _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd (hdec H h1) h2
            · exact (A.evalDist r σ).nonneg H
            · exact le_rfl
  have hlb := kpw21_theorem1_half_specialization hl2 hδ0 hδ13 _ hsol
  have h2l_le : ((2 * l : Nat) : ℝ) ≤ 4 * (n : ℝ) ^ ζ := by
    have hlt : (l : ℝ) < (n : ℝ) ^ ζ + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast; linarith
  have h2l_pos : (0 : ℝ) < ((2 * l : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * l)
  have hC : ((streamAlgoToNIHProto (k := 2 * l) A r (zipfPadStream n ζ)
      (fun _ v => activeItems (by omega : n ≤ 2 * n) v) dec).C : ℝ) =
      (r : ℝ) * ((2 * l : Nat) : ℝ) * (S : ℝ) := by
    dsimp only [streamAlgoToNIHProto]; rw [Nat.cast_mul, Nat.cast_mul]
  rw [hC] at hlb
  have h1 : (n : ℝ) ^ (1 - ζ) / (128 * (r : ℝ)) ≤
      (n : ℝ) / 32 / ((r : ℝ) * ((2 * l : Nat) : ℝ)) := by
    have hnum : (n : ℝ) ^ (1 - ζ) = (n : ℝ) / (n : ℝ) ^ ζ := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
    rw [hnum, div_div, div_div]
    refine div_le_div_of_nonneg_left hn_pos.le (by positivity) ?_
    have := mul_le_mul_of_nonneg_left h2l_le (by positivity : (0 : ℝ) ≤ 32 * (r : ℝ))
    linarith
  have h2 : (n : ℝ) ^ (1 - 2 * ζ) * Real.log (1 / δ) / (51200 * (r : ℝ)) ≤
      ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
        ((r : ℝ) * ((2 * l : Nat) : ℝ)) := by
    have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
    have hnum : (n : ℝ) ^ (1 - 2 * ζ) = (n : ℝ) / ((n : ℝ) ^ ζ) ^ 2 := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one, ← Real.rpow_natCast ((n : ℝ) ^ ζ) 2,
        ← Real.rpow_mul hn_pos.le]
      congr 2; push_cast; ring
    have hsq : ((2 * l : Nat) : ℝ) ^ 2 ≤ (4 * (n : ℝ) ^ ζ) ^ 2 :=
      pow_le_pow_left₀ h2l_pos.le h2l_le 2
    have hden : 3200 * (r : ℝ) * ((2 * l : Nat) : ℝ) ^ 2 ≤
        51200 * (r : ℝ) * ((n : ℝ) ^ ζ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 3200 * (r : ℝ))
      calc 3200 * (r : ℝ) * ((2 * l : Nat) : ℝ) ^ 2
          ≤ 3200 * (r : ℝ) * (4 * (n : ℝ) ^ ζ) ^ 2 := this
        _ = 51200 * (r : ℝ) * ((n : ℝ) ^ ζ) ^ 2 := by ring
    have hrhs_eq : ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
        ((r : ℝ) * ((2 * l : Nat) : ℝ)) =
        (n : ℝ) * Real.log (1 / δ) / (3200 * (r : ℝ) * ((2 * l : Nat) : ℝ) ^ 2) := by
      field_simp [h2l_pos.ne', hr_pos.ne']
    have hlhs_eq : (n : ℝ) ^ (1 - 2 * ζ) * Real.log (1 / δ) / (51200 * (r : ℝ)) =
        (n : ℝ) * Real.log (1 / δ) / (51200 * (r : ℝ) * ((n : ℝ) ^ ζ) ^ 2) := by
      rw [hnum]
      have hnz_ne : (n : ℝ) ^ ζ ≠ 0 := (Real.rpow_pos_of_pos hn_pos ζ).ne'
      field_simp [hr_pos.ne', hnz_ne]
    rw [hrhs_eq, hlhs_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hdiv : min ((n : ℝ) / 32)
        ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
      ((r : ℝ) * ((2 * l : Nat) : ℝ)) ≤ (S : ℝ) :=
    (div_le_iff₀ (mul_pos hr_pos h2l_pos)).mpr (by rw [mul_comm (S : ℝ)]; exact hlb)
  calc min ((n : ℝ) ^ (1 - ζ) / (128 * (r : ℝ)))
        ((n : ℝ) ^ (1 - 2 * ζ) * Real.log (1 / δ) / (51200 * (r : ℝ)))
      ≤ min ((n : ℝ) / 32 / ((r : ℝ) * ((2 * l : Nat) : ℝ)))
          (((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
            ((r : ℝ) * ((2 * l : Nat) : ℝ))) := min_le_min h1 h2
    _ = min ((n : ℝ) / 32)
          ((n : ℝ) * Real.log (1 / δ) / (3200 * ((2 * l : Nat) : ℝ))) /
          ((r : ℝ) * ((2 * l : Nat) : ℝ)) :=
            min_div_div_right (by positivity : (0 : ℝ) ≤ (r : ℝ) * ((2 * l : Nat) : ℝ)) _ _
    _ ≤ (S : ℝ) := hdiv

end Theorem24Zipfian

end PNP.KPW21StreamingLowerBoundsCore
