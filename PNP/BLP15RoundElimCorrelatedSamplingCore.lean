/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MNSW98RoundEliminationCore
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.RandomizedQueryAndCommCore
import Mathlib.Data.Fintype.Sum

/-!
# BLP15 Round Elimination & Finite-Grid 3-Way Dartboard Correlated Sampling Core

This module formalizes the bounded-round communication model, Proposition 11 (expected squared
total-variation Pinsker bound), a zero-black-box finite-grid 3-way dartboard correlated sampler
replacing continuous correlated sampling (Holenstein, 2009), and Appendix A Lemma 1 (coupled round
elimination) of:

- **Paul Beame, Vincent Liew, and Mihai Pătraşcu**, *"Finding the Median (Obliviously) with Bounded
  Space"*, *ICALP 2015*, LNCS 9134, `https://doi.org/10.1007/978-3-662-47672-7_9`,
  `https://arxiv.org/abs/1505.00090` (`arXiv:1505.00090v1`, May 2015).

## Contents

1. **Bounded-Round Communication Protocols & `RandomizedQueryAndCommCore` Bridge (`Section 1`):**
   - Alternating-speaker protocols `RoundCommProtocol X Y Z s ms` with exact per-message bit budgets
     `ms : List Nat`, speaker-swap symmetry `RoundCommProtocol.swap`, lossless compilation
     `toDetComm` into `DetCommProtocol X Y Z` (`ccCost = ms.sum`), randomized protocol bridge to
     `RandCommProtocol`, and finite Yao minimax (`roundComm_yao_minimax`) via `finite_yao_minimax`.
2. **Proposition 11 & Conditional Mutual Information Lemmas (`Section 2`):**
   - Proves `proposition11_pinsker_cond_tv_sq_le` (`𝔼_{b} TV(A|B=b, A)² ≤ (ln 2 / 2) · I(A; B)`)
     directly from `MNSW98RoundEliminationCore.pinsker_ineq`, together with exact `Fin (2 ^ m)`
     entropy bounds (`entropy2_fin_pow_le`, `mutualInfo2_le_bits`).
3. **Zero-Black-Box Finite-Grid 3-Way Dartboard Correlated Sampling (`Section 3`):**
   - Implements an oblivious finite public-coin rejection sampler `dartSampler G L defaultω P` over
     the finite grid `Ω × Fin G` with horizon `L` (`0` `MeasureTheory`), proving marginal fidelity
     (`dartSampler_tvDist_le`: `≤ |Ω| / G + (1 - 1 / |Ω|)^L`), 3-way agreement
     (`dartSampler_three_way_disagree_le`: `≤ 2(ε_X + ε_Y) + 2|Ω| / G + (1 - 1 / |Ω|)^L`),
     combined coupling (`dartSampler_coupling_expect_le`), and explicit finite parameter selection
     for arbitrary rational slack `η > 0` (`exists_dartGrid_params`).
4. **Appendix A Lemma 1: Coupled Round Elimination (`Section 4`):**
   - Proves the `MW^{-i}` conditional information chain (repairing the `MY^{-1}` typo in the
     paper's Appendix A), exact `wA * wB` conditional completion factorization, and both
     Alice-first (`lemma1_round_elim_alice`) and Bob-first (`lemma1_round_elim_bob`) round
     elimination under strict `m₁ < δ² k / (8 ln 2)` with explicit slack absorption.
-/

set_option autoImplicit false

namespace PNP.BLP15RoundElimCorrelatedSamplingCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
  (ProbDist probEvent expect mapProbDist diracProbDist unifProbDist)
open PNP.KLNRSLDPtoSQEquivalenceCore (prodProbDist)
open PNP.BassilySmithShuffleSeparationCore (prodSeqProbDist)
open PNP.MNSW98RoundEliminationCore
  (IsDist tvDist tvDist_nonneg tvDist_comm tvDist_eq_sum_pos sum_mul_sub_le_tvDist
    klDiv pinsker_ineq weighted_sq_le exists_le_of_weighted_sum_le)
open PNP.Dinur23HellingerAndMissingElementCore
  (piProbDist fstMarginal sndMarginal swapProbDist jointProbDist fstMarginal_jointProbDist
    sndMarginal_jointProbDist condFst entropy2 entropy2_nonneg entropy2_le_logb2_card
    mutualInfo2 mutualInfo2_nonneg mutualInfo2_le_entropy2_fst mutualInfo2_le_entropy2_snd
    mutualInfo2_prodProbDist mutualInfo2_chainRule mutualInfo2_prodSeq_ge_sum
    mutualInfo2_mapProbDist_equiv condMutualInfo2 condMutualInfo2_nonneg marg13 coordJoint)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.RandomizedQueryAndCommCore
  (FinDist InputDist RandCommProtocol detCommDistErr finite_yao_minimax)

/-! ## Section 1: Bounded-Round Communication Protocols & `RandomizedQueryAndCommCore` Bridge -/

section BoundedRoundProtocols

/-- Active speaker in a two-party alternating-round communication protocol. -/
inductive Speaker where
  | alice
  | bob
  deriving DecidableEq, Repr

/-- Switch the active speaker between Alice and Bob. -/
def Speaker.flip : Speaker → Speaker
  | .alice => .bob
  | .bob => .alice

/-- Flipping a speaker twice is the identity. -/
@[simp] theorem Speaker.flip_flip (s : Speaker) : s.flip.flip = s := by
  cases s <;> rfl

/-- Deterministic two-party communication protocol with explicit alternating speaker `s` and
per-message bit budgets `ms : List Nat`. A `0`-message protocol (`ms = []`) outputs a fixed value
known to both players without communication. -/
inductive RoundCommProtocol (X Y Z : Type) : Speaker → List Nat → Type where
  | leaf (s : Speaker) (out : Z) : RoundCommProtocol X Y Z s []
  | aliceSend (m : Nat) (ms : List Nat) (msg : X → Fin (2 ^ m))
      (cont : Fin (2 ^ m) → RoundCommProtocol X Y Z .bob ms) :
      RoundCommProtocol X Y Z .alice (m :: ms)
  | bobSend (m : Nat) (ms : List Nat) (msg : Y → Fin (2 ^ m))
      (cont : Fin (2 ^ m) → RoundCommProtocol X Y Z .alice ms) :
      RoundCommProtocol X Y Z .bob (m :: ms)

/-- Evaluate a `RoundCommProtocol` on inputs `(x, y)`. -/
def RoundCommProtocol.eval {X Y Z : Type} :
    {s : Speaker} → {ms : List Nat} → RoundCommProtocol X Y Z s ms → X → Y → Z
  | _, _, .leaf _ out, _, _ => out
  | _, _, .aliceSend _ _ msg cont, x, y => (cont (msg x)).eval x y
  | _, _, .bobSend _ _ msg cont, x, y => (cont (msg y)).eval x y

/-- Swap the roles of Alice and Bob in a `RoundCommProtocol`. -/
def RoundCommProtocol.swap {X Y Z : Type} :
    {s : Speaker} → {ms : List Nat} → RoundCommProtocol X Y Z s ms →
      RoundCommProtocol Y X Z s.flip ms
  | _, _, .leaf s out => .leaf s.flip out
  | _, _, .aliceSend m ms msg cont => .bobSend m ms msg (fun b => (cont b).swap)
  | _, _, .bobSend m ms msg cont => .aliceSend m ms msg (fun b => (cont b).swap)

/-- Swapping Alice and Bob preserves evaluation with swapped inputs. -/
theorem RoundCommProtocol.swap_eval {X Y Z : Type} {s : Speaker} {ms : List Nat}
    (π : RoundCommProtocol X Y Z s ms) (x : X) (y : Y) :
    π.swap.eval y x = π.eval x y := by
  induction π with
  | leaf _ _ => rfl
  | aliceSend _ _ msg cont ih => exact ih (msg x)
  | bobSend _ _ msg cont ih => exact ih (msg y)

/-- Compile a `k`-bit message for speaker `s` into a depth-`k` binary `DetCommProtocol` tree. -/
def compileSpeakerBits {X Y Z : Type} (s : Speaker) :
    (k : Nat) → (match s with | .alice => X → Fin (2 ^ k) | .bob => Y → Fin (2 ^ k)) →
    (Fin (2 ^ k) → DetCommProtocol X Y Z) → DetCommProtocol X Y Z
  | 0, _, cont => cont ⟨0, by decide⟩
  | k + 1, f, cont =>
      match s, f with
      | .alice, f =>
          .alice (fun x => (f x).val % 2 == 1)
            (compileSpeakerBits .alice k (fun x => ⟨(f x).val / 2, by
                have h : (f x).val < 2 ^ k * 2 := by simpa [Nat.pow_succ] using (f x).isLt
                omega⟩)
              (fun q => cont ⟨2 * q.val, by have h := q.isLt; rw [Nat.pow_succ]; omega⟩))
            (compileSpeakerBits .alice k (fun x => ⟨(f x).val / 2, by
                have h : (f x).val < 2 ^ k * 2 := by simpa [Nat.pow_succ] using (f x).isLt
                omega⟩)
              (fun q => cont ⟨2 * q.val + 1, by have h := q.isLt; rw [Nat.pow_succ]; omega⟩))
      | .bob, g =>
          .bob (fun y => (g y).val % 2 == 1)
            (compileSpeakerBits .bob k (fun y => ⟨(g y).val / 2, by
                have h : (g y).val < 2 ^ k * 2 := by simpa [Nat.pow_succ] using (g y).isLt
                omega⟩)
              (fun q => cont ⟨2 * q.val, by have h := q.isLt; rw [Nat.pow_succ]; omega⟩))
            (compileSpeakerBits .bob k (fun y => ⟨(g y).val / 2, by
                have h : (g y).val < 2 ^ k * 2 := by simpa [Nat.pow_succ] using (g y).isLt
                omega⟩)
              (fun q => cont ⟨2 * q.val + 1, by have h := q.isLt; rw [Nat.pow_succ]; omega⟩))

/-- `compileSpeakerBits` evaluates identically to `cont` applied to the speaker's message. -/
theorem compileSpeakerBits_eval {X Y Z : Type} (s : Speaker) (k : Nat)
    (f : match s with | .alice => X → Fin (2 ^ k) | .bob => Y → Fin (2 ^ k))
    (cont : Fin (2 ^ k) → DetCommProtocol X Y Z) (x : X) (y : Y) :
    (compileSpeakerBits s k f cont).eval x y =
      (cont (match s, f with | .alice, fa => fa x | .bob, fb => fb y)).eval x y := by
  induction k with
  | zero =>
      cases s with
      | alice =>
          have h0 : f x = ⟨0, by decide⟩ := by ext; have h := (f x).isLt; omega
          dsimp only [compileSpeakerBits]; rw [h0]
      | bob =>
          have h0 : f y = ⟨0, by decide⟩ := by ext; have h := (f y).isLt; omega
          dsimp only [compileSpeakerBits]; rw [h0]
  | succ k ih =>
      cases s with
      | alice =>
          dsimp only [compileSpeakerBits, DetCommProtocol.eval]
          by_cases hodd : (f x).val % 2 = 1
          · simp only [hodd, beq_self_eq_true, ↓reduceIte]; rw [ih]
            have hfin : (⟨2 * ((f x).val / 2) + 1, by have h := (f x).isLt; omega⟩ :
                Fin (2 ^ (k + 1))) = f x := Fin.ext (by dsimp only; omega)
            rw [hfin]
          · have heven : (f x).val % 2 = 0 := by omega
            simp only [heven, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true,
              ↓reduceIte]
            rw [ih]
            have hfin : (⟨2 * ((f x).val / 2), by have h := (f x).isLt; omega⟩ :
                Fin (2 ^ (k + 1))) = f x := Fin.ext (by dsimp only; omega)
            rw [hfin]
      | bob =>
          dsimp only [compileSpeakerBits, DetCommProtocol.eval]
          by_cases hodd : (f y).val % 2 = 1
          · simp only [hodd, beq_self_eq_true, ↓reduceIte]; rw [ih]
            have hfin : (⟨2 * ((f y).val / 2) + 1, by have h := (f y).isLt; omega⟩ :
                Fin (2 ^ (k + 1))) = f y := Fin.ext (by dsimp only; omega)
            rw [hfin]
          · have heven : (f y).val % 2 = 0 := by omega
            simp only [heven, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true,
              ↓reduceIte]
            rw [ih]
            have hfin : (⟨2 * ((f y).val / 2), by have h := (f y).isLt; omega⟩ :
                Fin (2 ^ (k + 1))) = f y := Fin.ext (by dsimp only; omega)
            rw [hfin]

/-- `compileSpeakerBits` adds at most `k` bits to worst-case communication cost. -/
theorem compileSpeakerBits_ccCost_le {X Y Z : Type} (s : Speaker) (k : Nat)
    (f : match s with | .alice => X → Fin (2 ^ k) | .bob => Y → Fin (2 ^ k))
    (cont : Fin (2 ^ k) → DetCommProtocol X Y Z) (c : Nat)
    (hcont : ∀ m, (cont m).ccCost ≤ c) :
    (compileSpeakerBits s k f cont).ccCost ≤ k + c := by
  induction k with
  | zero => simpa [compileSpeakerBits] using hcont ⟨0, by decide⟩
  | succ k ih =>
      cases s <;>
        (dsimp only [compileSpeakerBits, DetCommProtocol.ccCost]
         calc max _ _ + 1 ≤ (k + c) + 1 :=
               Nat.add_le_add_right (max_le (ih _ _ fun _ => hcont _) (ih _ _ fun _ => hcont _)) 1
           _ = k + 1 + c := by omega)

/-- Compile a bounded-round `RoundCommProtocol X Y Z s ms` into a bit-by-bit
`DetCommProtocol X Y Z` with communication cost at most `ms.sum`. -/
def RoundCommProtocol.toDetComm {X Y Z : Type} :
    {s : Speaker} → {ms : List Nat} → RoundCommProtocol X Y Z s ms → DetCommProtocol X Y Z
  | _, _, .leaf _ out => .leaf out
  | _, _, .aliceSend m _ msg cont => compileSpeakerBits .alice m msg (fun b => (cont b).toDetComm)
  | _, _, .bobSend m _ msg cont => compileSpeakerBits .bob m msg (fun b => (cont b).toDetComm)

/-- `toDetComm` preserves protocol evaluation identically on all inputs. -/
theorem RoundCommProtocol.toDetComm_eval {X Y Z : Type} {s : Speaker} {ms : List Nat}
    (π : RoundCommProtocol X Y Z s ms) (x : X) (y : Y) :
    π.toDetComm.eval x y = π.eval x y := by
  induction π with
  | leaf _ _ => rfl
  | aliceSend m _ msg cont ih =>
      dsimp only [toDetComm, eval]
      rw [compileSpeakerBits_eval .alice m msg _ x y]
      exact ih (msg x)
  | bobSend m _ msg cont ih =>
      dsimp only [toDetComm, eval]
      rw [compileSpeakerBits_eval .bob m msg _ x y]
      exact ih (msg y)

/-- `toDetComm` has worst-case binary communication cost at most `ms.sum`. -/
theorem RoundCommProtocol.toDetComm_ccCost_le {X Y Z : Type} {s : Speaker} {ms : List Nat}
    (π : RoundCommProtocol X Y Z s ms) :
    π.toDetComm.ccCost ≤ ms.sum := by
  induction π with
  | leaf _ _ => simp [toDetComm, DetCommProtocol.ccCost]
  | aliceSend m ms msg cont ih =>
      simp only [toDetComm, List.sum_cons]
      exact compileSpeakerBits_ccCost_le .alice m msg (fun b => (cont b).toDetComm) ms.sum ih
  | bobSend m ms msg cont ih =>
      simp only [toDetComm, List.sum_cons]
      exact compileSpeakerBits_ccCost_le .bob m msg (fun b => (cont b).toDetComm) ms.sum ih

/-- Distributional error of a bounded-round deterministic protocol `π` on function `f` under
joint distribution `D : ProbDist (X × Y)`. -/
noncomputable def RoundCommProtocol.distErr {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq Z] {s : Speaker} {ms : List Nat} (π : RoundCommProtocol X Y Z s ms)
    (f : X → Y → Z) (D : ProbDist (X × Y)) : ℝ :=
  expect D (fun xy => if π.eval xy.1 xy.2 = f xy.1 xy.2 then 0 else 1)

/-- Convert a `ProbDist ι` into a `RandomizedQueryAndCommCore.InputDist ι`. -/
def probDistToInputDist {ι : Type} [Fintype ι] (D : ProbDist ι) : InputDist ι where
  prob := D.p
  nonneg := D.nonneg
  sum_one := D.sum_one

/-- Convert a `RandomizedQueryAndCommCore.InputDist ι` into a `ProbDist ι`. -/
def inputDistToProbDist {ι : Type} [Fintype ι] (ν : InputDist ι) : ProbDist ι where
  p := ν.prob
  nonneg := ν.nonneg
  sum_one := ν.sum_one

/-- `RoundCommProtocol.distErr` coincides with `detCommDistErr` after compiling via `toDetComm`. -/
theorem RoundCommProtocol.distErr_eq_detCommDistErr {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq Z] {s : Speaker} {ms : List Nat} (π : RoundCommProtocol X Y Z s ms)
    (f : X → Y → Z) (D : ProbDist (X × Y)) :
    π.distErr f D = detCommDistErr π.toDetComm f (probDistToInputDist D) := by
  classical
  unfold distErr expect detCommDistErr InputDist.expect probDistToInputDist
  dsimp only
  refine Finset.sum_congr rfl fun xy _ => ?_
  by_cases h : π.eval xy.1 xy.2 = f xy.1 xy.2 <;> simp [h, π.toDetComm_eval]

/-- Public-coin randomized bounded-round communication protocol: a finite distribution over
`RoundCommProtocol X Y Z s ms`. -/
abbrev RandRoundCommProtocol (X Y Z : Type) (s : Speaker) (ms : List Nat) :=
  FinDist (RoundCommProtocol X Y Z s ms)

/-- Compile a `RandRoundCommProtocol` into a `RandCommProtocol` with worst-case cost `≤ ms.sum`. -/
def randRoundToRandComm {X Y Z : Type} {s : Speaker} {ms : List Nat}
    (P : RandRoundCommProtocol X Y Z s ms) : RandCommProtocol X Y Z :=
  P.map RoundCommProtocol.toDetComm

/-- `randRoundToRandComm` preserves worst-case error probability and bounds total cost by `ms.sum`. -/
theorem randRoundToRandComm_spec {X Y Z : Type} [DecidableEq Z] {s : Speaker} {ms : List Nat}
    (P : RandRoundCommProtocol X Y Z s ms) (f : X → Y → Z) :
    (randRoundToRandComm P).cost ≤ ms.sum ∧
    ∀ x y, (randRoundToRandComm P).fnErrProb f x y =
      P.expect (fun π => if π.eval x y = f x y then 0 else 1) := by
  classical
  refine ⟨RandCommProtocol.cost_le_of_all _ _ fun e he => ?_, fun x y => ?_⟩
  · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    exact e₀.2.toDetComm_ccCost_le
  · dsimp only [RandCommProtocol.fnErrProb, randRoundToRandComm]
    rw [FinDist.expect_map]
    congr 1
    funext π
    by_cases h : π.eval x y = f x y <;> simp [h, π.toDetComm_eval]

/-- Existence of a canonical default protocol in `RoundCommProtocol X Y Z s ms` whenever `Z` is
nonempty. -/
noncomputable def defaultRoundComm {X Y Z : Type} [Nonempty Z] :
    (s : Speaker) → (ms : List Nat) → RoundCommProtocol X Y Z s ms
  | s, [] => .leaf s (Classical.arbitrary Z)
  | .alice, m :: ms => .aliceSend m ms (fun _ => ⟨0, Nat.two_pow_pos m⟩)
      (fun _ => defaultRoundComm .bob ms)
  | .bob, m :: ms => .bobSend m ms (fun _ => ⟨0, Nat.two_pow_pos m⟩)
      (fun _ => defaultRoundComm .alice ms)

/-- **Yao Minimax Principle for Bounded-Round Protocols (`roundComm_yao_minimax`):**
A public-coin randomized bounded-round protocol with schedule `(s, ms)` computes `f` with worst-case
error `≤ ε` if and only if for every input distribution `D : ProbDist (X × Y)` there exists a
deterministic protocol with schedule `(s, ms)` achieving distributional error `≤ ε` under `D`. -/
theorem roundComm_yao_minimax {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (s : Speaker) (ms : List Nat)
    (f : X → Y → Z) (ε : ℝ) :
    (∃ P : RandRoundCommProtocol X Y Z s ms,
      ∀ x y, P.expect (fun π => if π.eval x y = f x y then 0 else 1) ≤ ε) ↔
    (∀ D : ProbDist (X × Y), ∃ π : RoundCommProtocol X Y Z s ms, π.distErr f D ≤ ε) := by
  classical
  have : Nonempty (RoundCommProtocol X Y Z s ms) := ⟨defaultRoundComm s ms⟩
  let cost : RoundCommProtocol X Y Z s ms → X × Y → ℝ :=
    fun π xy => if π.eval xy.1 xy.2 = f xy.1 xy.2 then 0 else 1
  have hfin : (Set.range cost).Finite := by
    have hsub : Set.range cost ⊆ Set.range (fun b : X × Y → Bool => fun xy => if b xy then (0 : ℝ) else 1) := by
      rintro _ ⟨π, rfl⟩
      refine ⟨fun xy => decide (π.eval xy.1 xy.2 = f xy.1 xy.2), ?_⟩
      funext xy
      dsimp only [cost]
      by_cases h : π.eval xy.1 xy.2 = f xy.1 xy.2 <;> simp [h]
    exact (Set.finite_range _).subset hsub
  have hmin := finite_yao_minimax cost hfin ε
  constructor
  · rintro ⟨P, hP⟩ D
    obtain ⟨π, hπ⟩ := hmin.mp ⟨P, fun xy => hP xy.1 xy.2⟩ (probDistToInputDist D)
    exact ⟨π, hπ⟩
  · intro hdet
    obtain ⟨P, hP⟩ := hmin.mpr fun ν => by
      obtain ⟨π, hπ⟩ := hdet (inputDistToProbDist ν)
      exact ⟨π, hπ⟩
    exact ⟨P, fun x y => hP (x, y)⟩

/-- The `k`-fold block-selection communication problem `f^[k]` from BLP15 Section 3:
Alice receives `x : Fin k → X`, Bob receives `(y : Fin k → Y, j : Fin k)`, and they compute
`f (x j) (y j)`. -/
def blockGameFn {X Y Z : Type} (f : X → Y → Z) (k : Nat) :
    (Fin k → X) → ((Fin k → Y) × Fin k) → Z :=
  fun x yj => f (x yj.2) (yj.1 yj.2)

/-- The `k`-fold product input distribution `D^[k]` for `f^[k]`: `k` independent pairs
`(X_i, Y_i) ∼ D` together with an independent uniform index `j ∼ Unif(Fin k)`. -/
noncomputable def blockGameDist {X Y : Type} [Fintype X] [Fintype Y]
    (D : ProbDist (X × Y)) (k : Nat) [NeZero k] :
    ProbDist ((Fin k → X) × ((Fin k → Y) × Fin k)) where
  p xyj := (∏ i : Fin k, D.p (xyj.1 i, xyj.2.1 i)) * (k : ℝ)⁻¹
  nonneg xyj := mul_nonneg (Finset.prod_nonneg fun i _ => D.nonneg _)
    (inv_nonneg.mpr (Nat.cast_nonneg k))
  sum_one := by
    classical
    have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    let e : ((Fin k → X) × (Fin k → Y)) ≃ (Fin k → X × Y) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_prod_type]
    have hswap : ∑ x : Fin k → X, ∑ yj : (Fin k → Y) × Fin k,
        (∏ i : Fin k, D.p (x i, yj.1 i)) * (k : ℝ)⁻¹ =
        ∑ j : Fin k, (k : ℝ)⁻¹ * ∑ xy : (Fin k → X) × (Fin k → Y),
          ∏ i : Fin k, D.p (xy.1 i, xy.2 i) := by
      have h1 : ∑ x : Fin k → X, ∑ yj : (Fin k → Y) × Fin k,
          (∏ i : Fin k, D.p (x i, yj.1 i)) * (k : ℝ)⁻¹ =
          ∑ x : Fin k → X, ∑ y : Fin k → Y, ∑ _j : Fin k,
            (∏ i : Fin k, D.p (x i, y i)) * (k : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
      rw [h1]
      have h2 : ∑ x : Fin k → X, ∑ y : Fin k → Y, ∑ _j : Fin k,
          (∏ i : Fin k, D.p (x i, y i)) * (k : ℝ)⁻¹ =
          ∑ _j : Fin k, ∑ x : Fin k → X, ∑ y : Fin k → Y,
            (∏ i : Fin k, D.p (x i, y i)) * (k : ℝ)⁻¹ := by
        calc ∑ x : Fin k → X, ∑ y : Fin k → Y, ∑ _j : Fin k,
              (∏ i : Fin k, D.p (x i, y i)) * (k : ℝ)⁻¹
            = ∑ x : Fin k → X, ∑ _j : Fin k, ∑ y : Fin k → Y,
              (∏ i : Fin k, D.p (x i, y i)) * (k : ℝ)⁻¹ :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ _j : Fin k, ∑ x : Fin k → X, ∑ y : Fin k → Y,
              (∏ i : Fin k, D.p (x i, y i)) * (k : ℝ)⁻¹ := Finset.sum_comm
      rw [h2]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [hswap]
    have hprod : ∑ xy : (Fin k → X) × (Fin k → Y), ∏ i : Fin k, D.p (xy.1 i, xy.2 i) = 1 := by
      rw [Fintype.sum_equiv e (fun xy => ∏ i : Fin k, D.p (xy.1 i, xy.2 i))
        (fun f => ∏ i : Fin k, D.p (f i)) (fun _ => rfl)]
      rw [← Fintype.prod_sum (fun (_ : Fin k) (p : X × Y) => D.p p)]
      simp [D.sum_one]
    simp [hprod, hkpos]

end BoundedRoundProtocols

/-! ## Section 2: Proposition 11 (Pinsker Expectation Bound) & Entropy Bounds -/

section Proposition11AndInfo

/-- Every `ProbDist` satisfies `MNSW98RoundEliminationCore.IsDist`. -/
theorem probDist_isDist {α : Type} [Fintype α] (P : ProbDist α) : IsDist P.p :=
  ⟨P.nonneg, P.sum_one⟩

/-- Base-2 mutual information `I(A; B)` equals the expected natural-log KL divergence
`𝔼_{b ∼ B} KL(A|B=b ‖ A)` divided by `Real.log 2`. -/
theorem mutualInfo2_eq_expect_klDiv_div_log2 {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (J : ProbDist (α × β)) :
    mutualInfo2 J =
      (∑ b : β, (sndMarginal J).p b * klDiv (condFst J b).p (fstMarginal J).p) / Real.log 2 := by
  unfold mutualInfo2 klDiv
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : 0 < (sndMarginal J).p b
  · rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcond : (condFst J b).p a = J.p (a, b) / (sndMarginal J).p b := by
      simp [condFst, hb]
    rw [hcond, Real.logb]
    rcases (J.nonneg (a, b)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have ha : 0 < (fstMarginal J).p a :=
        lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun b' _ => J.nonneg (a, b')) (Finset.mem_univ b))
      have harg : J.p (a, b) / ((fstMarginal J).p a * (sndMarginal J).p b) =
          J.p (a, b) / (sndMarginal J).p b / (fstMarginal J).p a := by
        field_simp [ha.ne', hb.ne']
      rw [harg]
      field_simp [hb.ne']
  · have hb0 : (sndMarginal J).p b = 0 :=
      le_antisymm (le_of_not_gt hb) ((sndMarginal J).nonneg b)
    rw [hb0, zero_mul, zero_div]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hab0 : J.p (a, b) = 0 := by
      have hle : J.p (a, b) ≤ (sndMarginal J).p b :=
        Finset.single_le_sum (fun a' _ => J.nonneg (a', b)) (Finset.mem_univ a)
      linarith [J.nonneg (a, b)]
    simp [hab0]

/-- **BLP15 Proposition 11 (`proposition11_pinsker_cond_tv_sq_le`):**
For any joint distribution `J : ProbDist (α × β)` on finite types (`Nonempty α`),
`∑ b, P_B(b) · TV(P_{A|B=b}, P_A)² ≤ (ln 2 / 2) · I(A; B)`. -/
theorem proposition11_pinsker_cond_tv_sq_le {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (J : ProbDist (α × β)) :
    ∑ b : β, (sndMarginal J).p b * tvDist (condFst J b).p (fstMarginal J).p ^ 2 ≤
      (Real.log 2 / 2) * mutualInfo2 J := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mutualInfo2_eq_expect_klDiv_div_log2 J]
  have hrhs : (Real.log 2 / 2) *
      ((∑ b : β, (sndMarginal J).p b * klDiv (condFst J b).p (fstMarginal J).p) / Real.log 2) =
      ∑ b : β, (sndMarginal J).p b * (klDiv (condFst J b).p (fstMarginal J).p / 2) := by
    have h1 : (Real.log 2 / 2) *
        ((∑ b : β, (sndMarginal J).p b * klDiv (condFst J b).p (fstMarginal J).p) / Real.log 2) =
        (∑ b : β, (sndMarginal J).p b * klDiv (condFst J b).p (fstMarginal J).p) / 2 := by
      field_simp [hlog2.ne']
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hrhs]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : 0 < (sndMarginal J).p b
  · have hpq : ∀ a, 0 < (condFst J b).p a → 0 < (fstMarginal J).p a := by
      intro a ha
      have hcond : (condFst J b).p a = J.p (a, b) / (sndMarginal J).p b := by simp [condFst, hb]
      rw [hcond] at ha
      have hjpos : 0 < J.p (a, b) := by
        by_contra hle
        have h0 : J.p (a, b) = 0 := le_antisymm (le_of_not_gt hle) (J.nonneg (a, b))
        simp [h0] at ha
      exact lt_of_lt_of_le hjpos
        (Finset.single_le_sum (fun b' _ => J.nonneg (a, b')) (Finset.mem_univ b))
    have hpin := pinsker_ineq (probDist_isDist (condFst J b)) (probDist_isDist (fstMarginal J)) hpq
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  · have hb0 : (sndMarginal J).p b = 0 :=
      le_antisymm (le_of_not_gt hb) ((sndMarginal J).nonneg b)
    simp [hb0]

/-- Base-2 Shannon entropy on `Fin (2 ^ m)` is at most `m` bits. -/
theorem entropy2_fin_pow_le (m : Nat) (P : ProbDist (Fin (2 ^ m))) :
    entropy2 P ≤ (m : ℝ) := by
  calc entropy2 P ≤ Real.logb 2 (Fintype.card (Fin (2 ^ m))) := entropy2_le_logb2_card P
    _ = Real.logb 2 ((2 : ℝ) ^ m) := by simp
    _ = (m : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Mutual information with an `m`-bit message `Fin (2 ^ m)` is at most `m` bits. -/
theorem mutualInfo2_le_bits {α : Type} [Fintype α] (m : Nat)
    (J : ProbDist (α × Fin (2 ^ m))) :
    mutualInfo2 J ≤ (m : ℝ) :=
  le_trans (mutualInfo2_le_entropy2_snd J) (entropy2_fin_pow_le m (sndMarginal J))

end Proposition11AndInfo

/-! ## Section 3: Zero-Black-Box Finite-Grid 3-Way Dartboard Correlated Sampling -/

section FiniteGridDartboard

/-- Integer grid height `⌈G · P(ω)⌉₊` for outcome `ω` on a `Fin G` vertical dartboard grid. -/
noncomputable def dartHeight {Ω : Type} [Fintype Ω] (G : Nat) (P : ProbDist Ω) (ω : Ω) : Nat :=
  Nat.ceil ((G : ℝ) * P.p ω)

/-- `dartHeight G P ω` never exceeds `G`. -/
theorem dartHeight_le {Ω : Type} [Fintype Ω] (G : Nat) (P : ProbDist Ω) (ω : Ω) :
    dartHeight G P ω ≤ G := by
  unfold dartHeight
  exact Nat.ceil_le.mpr (by nlinarith [P.le_one ω])

/-- Exact characterization of darts `(ω, g)` lying strictly under the grid graph of `P`:
`g.val < dartHeight G P ω ↔ (g.val : ℝ) < G * P.p ω`. -/
theorem dartHeight_lt_iff {Ω : Type} [Fintype Ω] (G : Nat) (P : ProbDist Ω) (ω : Ω) (g : Fin G) :
    g.val < dartHeight G P ω ↔ (g.val : ℝ) < (G : ℝ) * P.p ω :=
  Nat.lt_ceil

/-- Lower and upper bounds on `(dartHeight G P ω : ℝ)`. -/
theorem dartHeight_bounds {Ω : Type} [Fintype Ω] (G : Nat) (P : ProbDist Ω) (ω : Ω) :
    (G : ℝ) * P.p ω ≤ (dartHeight G P ω : ℝ) ∧
    (dartHeight G P ω : ℝ) < (G : ℝ) * P.p ω + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg G) (P.nonneg ω))⟩

/-- Total grid area `A(P) = ∑ ω, dartHeight G P ω` under the graph of `P`. -/
noncomputable def dartArea {Ω : Type} [Fintype Ω] (G : Nat) (P : ProbDist Ω) : Nat :=
  ∑ ω : Ω, dartHeight G P ω

/-- `dartArea G P` satisfies `G ≤ dartArea G P ≤ G + |Ω|`. -/
theorem dartArea_bounds {Ω : Type} [Fintype Ω] (G : Nat) (P : ProbDist Ω) :
    (G : ℝ) ≤ (dartArea G P : ℝ) ∧ (dartArea G P : ℝ) ≤ (G : ℝ) + (Fintype.card Ω : ℝ) := by
  unfold dartArea
  rw [Nat.cast_sum]
  constructor
  · calc (G : ℝ) = (G : ℝ) * ∑ ω : Ω, P.p ω := by rw [P.sum_one, mul_one]
      _ = ∑ ω : Ω, (G : ℝ) * P.p ω := Finset.mul_sum _ _ _
      _ ≤ ∑ ω : Ω, (dartHeight G P ω : ℝ) :=
          Finset.sum_le_sum fun ω _ => (dartHeight_bounds G P ω).1
  · calc ∑ ω : Ω, (dartHeight G P ω : ℝ)
        ≤ ∑ ω : Ω, ((G : ℝ) * P.p ω + 1) :=
          Finset.sum_le_sum fun ω _ => le_of_lt (dartHeight_bounds G P ω).2
      _ = (G : ℝ) * ∑ ω : Ω, P.p ω + ∑ _ω : Ω, (1 : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (G : ℝ) + (Fintype.card Ω : ℝ) := by simp [P.sum_one]

/-- Number of grid cells in `Ω × Fin G` satisfying `g.val < h ω` equals `∑ ω, h ω`. -/
theorem card_underHeight {Ω : Type} [Fintype Ω] (G : Nat) (h : Ω → Nat)
    (hle : ∀ ω, h ω ≤ G) :
    (Finset.univ.filter (fun d : Ω × Fin G => d.2.val < h d.1)).card = ∑ ω : Ω, h ω := by
  classical
  have h1 : (Finset.univ.filter (fun d : Ω × Fin G => d.2.val < h d.1)).card =
      ∑ ω : Ω, (Finset.univ.filter (fun g : Fin G => g.val < h ω)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [h1]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hbij : (Finset.univ.filter (fun g : Fin G => g.val < h ω)).card =
      (Finset.range (h ω)).card := by
    refine Finset.card_bij (fun g _ => g.val) ?_ ?_ ?_
    · intro g hg
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hg).2
    · intro g₁ _ g₂ _ heq
      exact Fin.ext heq
    · intro k hk
      have hkl : k < h ω := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hkl (hle ω)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Acceptance predicate for a single grid dart `d = (ω, g) ∈ Ω × Fin G` under distribution `P`. -/
noncomputable def dartAccept {Ω : Type} [Fintype Ω] (G : Nat) (P : ProbDist Ω) (d : Ω × Fin G) :
    Bool :=
  decide (d.2.val < dartHeight G P d.1)

/-- Oblivious finite-horizon dartboard sampler: inspects `L` darts sequentially and returns the
`ω`-coordinate of the first dart accepted under `P`, or `defaultω` if no dart is accepted. -/
noncomputable def dartSampler {Ω : Type} [Fintype Ω] (G : Nat) (defaultω : Ω) (P : ProbDist Ω) :
    (L : Nat) → (Fin L → Ω × Fin G) → Ω
  | 0, _ => defaultω
  | L + 1, r =>
      if dartAccept G P (r 0) then (r 0).1
      else dartSampler G defaultω P L (fun i => r i.succ)

/-- Uniform public-coin distribution over `L` independent uniform darts in `Ω × Fin G`. -/
noncomputable def dartCoinDist (Ω : Type) [Fintype Ω] [Nonempty Ω] (G L : Nat) [NeZero G] :
    ProbDist (Fin L → Ω × Fin G) :=
  unifProbDist (Fin L → Ω × Fin G)

/-- Split an expectation over `Fin (L + 1) → α` uniformly into the head `α` and tail `Fin L → α`. -/
theorem unif_fin_succ_expect {α : Type} [Fintype α] [Nonempty α] (L : Nat)
    (g : (Fin (L + 1) → α) → ℝ) :
    expect (unifProbDist (Fin (L + 1) → α)) g =
      expect (unifProbDist α) (fun a =>
        expect (unifProbDist (Fin L → α)) (fun t => g (Fin.cons a t))) := by
  let e : (Fin (L + 1) → α) ≃ α × (Fin L → α) :=
    { toFun := fun f => (f 0, fun i => f i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun f => by funext i; cases i using Fin.cases <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  unfold expect unifProbDist
  dsimp only
  have hcard : (Fintype.card (Fin (L + 1) → α) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card (Fin L → α) : ℝ) := by
    simp [pow_succ']
  rw [hcard]
  rw [Fintype.sum_equiv e (fun f => ((Fintype.card α : ℝ) * (Fintype.card (Fin L → α) : ℝ))⁻¹ * g f)
    (fun p => ((Fintype.card α : ℝ) * (Fintype.card (Fin L → α) : ℝ))⁻¹ * g (Fin.cons p.1 p.2))
    (fun f => by rw [show Fin.cons (e f).1 (e f).2 = f from e.left_inv f])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_inv, mul_assoc]

/-- Exact recursive marginal probability of `dartSampler G defaultω P L` outputting `ω`. -/
theorem dartSampler_prob_eq {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (G : Nat) [NeZero G] (defaultω : Ω) (P : ProbDist Ω) (L : Nat) (ω : Ω) :
    let a : ℝ := (dartArea G P : ℝ) / ((Fintype.card Ω : ℝ) * (G : ℝ))
    let q : ℝ := (dartHeight G P ω : ℝ) / (dartArea G P : ℝ)
    probEvent (dartCoinDist Ω G L) (fun r => dartSampler G defaultω P L r = ω) =
      (1 - (1 - a) ^ L) * q + (1 - a) ^ L * (if defaultω = ω then 1 else 0) := by
  classical
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (NeZero.pos G)
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hApos : (0 : ℝ) < (dartArea G P : ℝ) := lt_of_lt_of_le hGpos (dartArea_bounds G P).1
  induction L with
  | zero =>
      dsimp only [dartCoinDist, probEvent, expect, unifProbDist, dartSampler]
      simp only [pow_zero, sub_self, zero_mul, zero_add, one_mul]
      simp
  | succ L ih =>
      dsimp only [dartCoinDist] at ih ⊢
      have hpe : probEvent (unifProbDist (Fin (L + 1) → Ω × Fin G))
            (fun r => dartSampler G defaultω P (L + 1) r = ω) =
          expect (unifProbDist (Fin (L + 1) → Ω × Fin G))
            (fun r => if dartSampler G defaultω P (L + 1) r = ω then (1 : ℝ) else 0) := by
        unfold probEvent expect
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : dartSampler G defaultω P (L + 1) r = ω <;> simp [hr]
      rw [hpe, unif_fin_succ_expect]
      have hstep : ∀ d : Ω × Fin G,
          expect (unifProbDist (Fin L → Ω × Fin G))
            (fun t => if dartSampler G defaultω P (L + 1) (Fin.cons d t) = ω then (1 : ℝ) else 0) =
          if dartAccept G P d then (if d.1 = ω then 1 else 0)
          else probEvent (unifProbDist (Fin L → Ω × Fin G))
            (fun t => dartSampler G defaultω P L t = ω) := by
        intro d
        dsimp only [dartSampler]
        simp only [Fin.cons_zero, Fin.cons_succ]
        by_cases hd : dartAccept G P d = true
        · simp only [hd, ↓reduceIte]
          unfold expect
          rw [← Finset.sum_mul, (unifProbDist (Fin L → Ω × Fin G)).sum_one, one_mul]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          unfold expect probEvent
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : dartSampler G defaultω P L t = ω <;> simp [ht]
      simp_rw [hstep, ih]
      unfold expect unifProbDist
      dsimp only
      have hcardD : (Fintype.card (Ω × Fin G) : ℝ) = (Fintype.card Ω : ℝ) * (G : ℝ) := by
        simp [Fintype.card_prod, Fintype.card_fin]
      rw [hcardD, ← Finset.mul_sum]
      set R := (1 - (1 - (dartArea G P : ℝ) / ((Fintype.card Ω : ℝ) * (G : ℝ))) ^ L) *
          ((dartHeight G P ω : ℝ) / (dartArea G P : ℝ)) +
          (1 - (dartArea G P : ℝ) / ((Fintype.card Ω : ℝ) * (G : ℝ))) ^ L *
            (if defaultω = ω then (1 : ℝ) else 0)
      have hsplit : ∑ d : Ω × Fin G,
            (if dartAccept G P d = true then (if d.1 = ω then (1 : ℝ) else 0) else R) =
          (dartHeight G P ω : ℝ) + (((Fintype.card Ω : ℝ) * (G : ℝ)) - (dartArea G P : ℝ)) * R := by
        have h1 : ∑ d : Ω × Fin G,
              (if dartAccept G P d = true then (if d.1 = ω then (1 : ℝ) else 0) else 0) =
            (dartHeight G P ω : ℝ) := by
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single ω]
          · simp only [↓reduceIte, dartAccept, decide_eq_true_eq]
            have hcnt : (∑ g : Fin G, if g.val < dartHeight G P ω then (1 : ℝ) else 0) =
                ((Finset.univ.filter (fun g : Fin G => g.val < dartHeight G P ω)).card : ℝ) := by
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
              simp
            rw [hcnt]
            have hbij : (Finset.univ.filter (fun g : Fin G => g.val < dartHeight G P ω)).card =
                dartHeight G P ω := by
              have hle := dartHeight_le G P ω
              have hb : (Finset.univ.filter (fun g : Fin G => g.val < dartHeight G P ω)).card =
                  (Finset.range (dartHeight G P ω)).card := by
                refine Finset.card_bij (fun g _ => g.val) ?_ ?_ ?_
                · intro g hg; exact Finset.mem_range.mpr (Finset.mem_filter.mp hg).2
                · intro g₁ _ g₂ _ heq; exact Fin.ext heq
                · intro k hk
                  have hkl := Finset.mem_range.mp hk
                  exact ⟨⟨k, lt_of_lt_of_le hkl hle⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl⟩, rfl⟩
              rw [hb, Finset.card_range]
            rw [hbij]
          · intro ω' _ hne
            exact Finset.sum_eq_zero fun g _ => by simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        have h2 : ∑ d : Ω × Fin G, (if dartAccept G P d = true then (0 : ℝ) else R) =
            (((Fintype.card Ω : ℝ) * (G : ℝ)) - (dartArea G P : ℝ)) * R := by
          have hacc : ∑ d : Ω × Fin G, (if dartAccept G P d = true then (1 : ℝ) else 0) =
              (dartArea G P : ℝ) := by
            have hc := card_underHeight G (dartHeight G P) (dartHeight_le G P)
            have hsum : ∑ d : Ω × Fin G, (if dartAccept G P d = true then (1 : ℝ) else 0) =
                ((Finset.univ.filter (fun d : Ω × Fin G => d.2.val < dartHeight G P d.1)).card : ℝ) := by
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
              simp [dartAccept]
            rw [hsum, hc]
            rfl
          have hcomp : ∑ d : Ω × Fin G, (if dartAccept G P d = true then (0 : ℝ) else (1 : ℝ)) =
              (Fintype.card Ω : ℝ) * (G : ℝ) - (dartArea G P : ℝ) := by
            have htot : ∑ d : Ω × Fin G,
                ((if dartAccept G P d = true then (1 : ℝ) else 0) +
                 (if dartAccept G P d = true then (0 : ℝ) else 1)) =
                (Fintype.card Ω : ℝ) * (G : ℝ) := by
              have hpt : ∀ d : Ω × Fin G,
                  (if dartAccept G P d = true then (1 : ℝ) else 0) +
                  (if dartAccept G P d = true then (0 : ℝ) else 1) = 1 := by
                intro d; split_ifs <;> norm_num
              simp_rw [hpt]
              simp [Fintype.card_prod, Fintype.card_fin]
            rw [Finset.sum_add_distrib, hacc] at htot
            linarith
          have hmul : ∑ d : Ω × Fin G, (if dartAccept G P d = true then (0 : ℝ) else R) =
              (∑ d : Ω × Fin G, if dartAccept G P d = true then (0 : ℝ) else (1 : ℝ)) * R := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
          rw [hmul, hcomp]
        have hadd : ∑ d : Ω × Fin G,
              (if dartAccept G P d = true then (if d.1 = ω then (1 : ℝ) else 0) else R) =
            (∑ d : Ω × Fin G, if dartAccept G P d = true then (if d.1 = ω then (1 : ℝ) else 0) else 0) +
            (∑ d : Ω × Fin G, if dartAccept G P d = true then (0 : ℝ) else R) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
        rw [hadd, h1, h2]
      rw [hsplit]
      have hNG : (Fintype.card Ω : ℝ) * (G : ℝ) ≠ 0 := (mul_pos hNpos hGpos).ne'
      set a : ℝ := (dartArea G P : ℝ) / ((Fintype.card Ω : ℝ) * (G : ℝ))
      set q : ℝ := (dartHeight G P ω : ℝ) / (dartArea G P : ℝ)
      have hstep_eq : ((Fintype.card Ω : ℝ) * (G : ℝ))⁻¹ *
          ((dartHeight G P ω : ℝ) + ((Fintype.card Ω : ℝ) * (G : ℝ) - (dartArea G P : ℝ)) * R) =
          a * q + (1 - a) * R := by
        dsimp only [a, q]
        field_simp [hNG, hApos.ne']
      rw [hstep_eq]
      dsimp only [R]
      change a * q + (1 - a) * ((1 - (1 - a) ^ L) * q + (1 - a) ^ L * (if defaultω = ω then 1 else 0)) =
        (1 - (1 - a) ^ (L + 1)) * q + (1 - a) ^ (L + 1) * (if defaultω = ω then 1 else 0)
      ring

/-- Marginal fidelity of `dartSampler`: the law of `dartSampler G defaultω P L` is within total
variation distance `|Ω| / G + (1 - 1 / |Ω|) ^ L` of `P`. -/
theorem dartSampler_tvDist_le {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (G : Nat) [NeZero G] (defaultω : Ω) (P : ProbDist Ω) (L : Nat) :
    tvDist (mapProbDist (dartSampler G defaultω P L) (dartCoinDist Ω G L)).p P.p ≤
      (Fintype.card Ω : ℝ) / (G : ℝ) + (1 - 1 / (Fintype.card Ω : ℝ)) ^ L := by
  classical
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (NeZero.pos G)
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_ge : (G : ℝ) ≤ (dartArea G P : ℝ) := (dartArea_bounds G P).1
  have hApos : (0 : ℝ) < (dartArea G P : ℝ) := lt_of_lt_of_le hGpos hA_ge
  have hA_le : (dartArea G P : ℝ) ≤ (Fintype.card Ω : ℝ) * (G : ℝ) := by
    unfold dartArea
    rw [Nat.cast_sum]
    calc ∑ ω : Ω, (dartHeight G P ω : ℝ)
        ≤ ∑ _ω : Ω, (G : ℝ) := Finset.sum_le_sum fun ω _ => by exact_mod_cast dartHeight_le G P ω
      _ = (Fintype.card Ω : ℝ) * (G : ℝ) := by simp
  let a : ℝ := (dartArea G P : ℝ) / ((Fintype.card Ω : ℝ) * (G : ℝ))
  have ha_ge : 1 / (Fintype.card Ω : ℝ) ≤ a := by
    dsimp only [a]
    rw [div_le_div_iff₀ hNpos (mul_pos hNpos hGpos)]
    nlinarith
  have ha_le1 : a ≤ 1 := (div_le_one (mul_pos hNpos hGpos)).mpr hA_le
  have h1a_nn : 0 ≤ 1 - a := by linarith
  have h1a_le : 1 - a ≤ 1 - 1 / (Fintype.card Ω : ℝ) := by linarith
  have hpow_le : (1 - a) ^ L ≤ (1 - 1 / (Fintype.card Ω : ℝ)) ^ L :=
    pow_le_pow_left₀ h1a_nn h1a_le L
  have hpow_le1 : (1 - a) ^ L ≤ 1 := pow_le_one₀ h1a_nn (by linarith [div_pos hApos (mul_pos hNpos hGpos)])
  rw [tvDist_eq_sum_pos (probDist_isDist _) (probDist_isDist _)]
  have hmap_eq : ∀ ω : Ω,
      (mapProbDist (dartSampler G defaultω P L) (dartCoinDist Ω G L)).p ω =
        (1 - (1 - a) ^ L) * ((dartHeight G P ω : ℝ) / (dartArea G P : ℝ)) +
        (1 - a) ^ L * (if defaultω = ω then 1 else 0) := fun ω => by
    have hp := dartSampler_prob_eq G defaultω P L ω
    dsimp only at hp
    rw [← hp]
    unfold mapProbDist probEvent
    rfl
  calc ∑ ω : Ω, max ((mapProbDist (dartSampler G defaultω P L) (dartCoinDist Ω G L)).p ω - P.p ω) 0
      ≤ ∑ ω : Ω, (1 / (G : ℝ) + (1 - a) ^ L * (if defaultω = ω then 1 else 0)) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [hmap_eq ω]
        have hq_le : (dartHeight G P ω : ℝ) / (dartArea G P : ℝ) ≤ P.p ω + 1 / (G : ℝ) := by
          have h1 : (dartHeight G P ω : ℝ) / (dartArea G P : ℝ) ≤ (dartHeight G P ω : ℝ) / (G : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hGpos hA_ge
          have h2 : (dartHeight G P ω : ℝ) / (G : ℝ) ≤ P.p ω + 1 / (G : ℝ) := by
            rw [le_iff_lt_or_eq]; left
            have hb := (dartHeight_bounds G P ω).2
            rw [div_lt_iff₀ hGpos]
            have h3 : (P.p ω + 1 / (G : ℝ)) * (G : ℝ) = (G : ℝ) * P.p ω + 1 := by
              field_simp [hGpos.ne']
            linarith
          exact le_trans h1 h2
        have hq_nn : 0 ≤ (dartHeight G P ω : ℝ) / (dartArea G P : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) hApos.le
        have hterm1 : (1 - (1 - a) ^ L) * ((dartHeight G P ω : ℝ) / (dartArea G P : ℝ)) ≤
            P.p ω + 1 / (G : ℝ) := by
          calc (1 - (1 - a) ^ L) * ((dartHeight G P ω : ℝ) / (dartArea G P : ℝ))
              ≤ 1 * ((dartHeight G P ω : ℝ) / (dartArea G P : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith [pow_nonneg h1a_nn L]) hq_nn
            _ = (dartHeight G P ω : ℝ) / (dartArea G P : ℝ) := one_mul _
            _ ≤ P.p ω + 1 / (G : ℝ) := hq_le
        refine max_le (by linarith) ?_
        have h2nn : 0 ≤ (1 - a) ^ L * (if defaultω = ω then (1 : ℝ) else 0) := by
          apply mul_nonneg (pow_nonneg h1a_nn L)
          split_ifs <;> norm_num
        linarith [div_nonneg zero_le_one hGpos.le]
    _ = (Fintype.card Ω : ℝ) / (G : ℝ) + (1 - a) ^ L := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        have hdir : (∑ ω : Ω, if defaultω = ω then (1 : ℝ) else 0) = 1 := by simp
        rw [hdir, mul_one, mul_one_div]
    _ ≤ (Fintype.card Ω : ℝ) / (G : ℝ) + (1 - 1 / (Fintype.card Ω : ℝ)) ^ L := by linarith

/-- Recursive first-hit predicate: within `L` darts, the first dart landing below height `hMax`
also lands below height `hMin`. -/
def firstHitGood {Ω : Type} (G : Nat) (hMin hMax : Ω → Nat) :
    (L : Nat) → (Fin L → Ω × Fin G) → Bool
  | 0, _ => false
  | L + 1, r =>
      decide ((r 0).2.val < hMin (r 0).1) ||
      (!decide ((r 0).2.val < hMax (r 0).1) && firstHitGood G hMin hMax L (fun i => r i.succ))

/-- Geometric-series formula for the probability that within `L` independent uniform darts in
`Ω × Fin G`, the first dart hitting `U_max` (of height `hMax`) lands inside `U_min` (of height
`hMin ≤ hMax`). -/
theorem firstHit_min_in_max_prob {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (G : Nat) [NeZero G] (hMin hMax : Ω → Nat)
    (hMin_le : ∀ ω, hMin ω ≤ hMax ω) (hMax_le : ∀ ω, hMax ω ≤ G)
    (hMax_pos : 0 < ∑ ω : Ω, hMax ω) (L : Nat) :
    let pMax : ℝ := ((∑ ω : Ω, hMax ω : Nat) : ℝ) / ((Fintype.card Ω : ℝ) * (G : ℝ))
    let pMin : ℝ := ((∑ ω : Ω, hMin ω : Nat) : ℝ) / ((Fintype.card Ω : ℝ) * (G : ℝ))
    probEvent (dartCoinDist Ω G L) (fun r => firstHitGood G hMin hMax L r = true) =
      (pMin / pMax) * (1 - (1 - pMax) ^ L) := by
  classical
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (NeZero.pos G)
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNGpos : (0 : ℝ) < (Fintype.card Ω : ℝ) * (G : ℝ) := mul_pos hNpos hGpos
  have hAmax_pos : (0 : ℝ) < ((∑ ω : Ω, hMax ω : Nat) : ℝ) := Nat.cast_pos.mpr hMax_pos
  have hpMax_pos : (0 : ℝ) < ((∑ ω : Ω, hMax ω : Nat) : ℝ) / ((Fintype.card Ω : ℝ) * (G : ℝ)) :=
    div_pos hAmax_pos hNGpos
  induction L with
  | zero =>
      dsimp only [dartCoinDist, probEvent, firstHitGood]
      simp
  | succ L ih =>
      dsimp only at ih ⊢
      have hpe : probEvent (dartCoinDist Ω G (L + 1)) (fun r => firstHitGood G hMin hMax (L + 1) r = true) =
          expect (unifProbDist (Fin (L + 1) → Ω × Fin G))
            (fun r => if firstHitGood G hMin hMax (L + 1) r = true then (1 : ℝ) else 0) := by
        unfold dartCoinDist probEvent expect
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : firstHitGood G hMin hMax (L + 1) r = true <;> simp [hr]
      rw [hpe, unif_fin_succ_expect]
      have hinner : ∀ d : Ω × Fin G,
          expect (unifProbDist (Fin L → Ω × Fin G))
            (fun t => if firstHitGood G hMin hMax (L + 1) (Fin.cons d t) = true then (1 : ℝ) else 0) =
          if d.2.val < hMin d.1 then 1
          else if ¬(d.2.val < hMax d.1) then
            probEvent (dartCoinDist Ω G L) (fun t => firstHitGood G hMin hMax L t = true)
          else 0 := by
        intro d
        dsimp only [firstHitGood]
        simp only [Fin.cons_zero, Fin.cons_succ]
        by_cases hm : d.2.val < hMin d.1
        · simp only [hm, decide_true, Bool.true_or, ↓reduceIte]
          unfold expect
          rw [← Finset.sum_mul, (unifProbDist (Fin L → Ω × Fin G)).sum_one, one_mul]
        · simp only [hm, decide_false, Bool.false_or, ↓reduceIte]
          by_cases hM : d.2.val < hMax d.1
          · simp only [hM, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
              not_true_eq_false, ↓reduceIte]
            unfold expect
            simp
          · simp only [hM, decide_false, Bool.not_false, Bool.true_and, not_false_eq_true,
              ↓reduceIte]
            unfold dartCoinDist expect probEvent
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : firstHitGood G hMin hMax L t = true <;> simp [ht]
      simp_rw [hinner, ih]
      unfold expect unifProbDist
      dsimp only
      have hcardD : (Fintype.card (Ω × Fin G) : ℝ) = (Fintype.card Ω : ℝ) * (G : ℝ) := by
        simp [Fintype.card_prod, Fintype.card_fin]
      rw [hcardD, ← Finset.mul_sum]
      set pMax : ℝ := ((∑ ω : Ω, hMax ω : Nat) : ℝ) / ((Fintype.card Ω : ℝ) * (G : ℝ))
      set pMin : ℝ := ((∑ ω : Ω, hMin ω : Nat) : ℝ) / ((Fintype.card Ω : ℝ) * (G : ℝ))
      set R : ℝ := (pMin / pMax) * (1 - (1 - pMax) ^ L)
      have hmin_cnt : (∑ d : Ω × Fin G, if d.2.val < hMin d.1 then (1 : ℝ) else 0) =
          ((∑ ω : Ω, hMin ω : Nat) : ℝ) := by
        have hc := card_underHeight G hMin (fun ω => le_trans (hMin_le ω) (hMax_le ω))
        have hsum : (∑ d : Ω × Fin G, if d.2.val < hMin d.1 then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun d : Ω × Fin G => d.2.val < hMin d.1)).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          simp
        rw [hsum, hc]
      have hmax_cnt : (∑ d : Ω × Fin G, if d.2.val < hMax d.1 then (1 : ℝ) else 0) =
          ((∑ ω : Ω, hMax ω : Nat) : ℝ) := by
        have hc := card_underHeight G hMax hMax_le
        have hsum : (∑ d : Ω × Fin G, if d.2.val < hMax d.1 then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun d : Ω × Fin G => d.2.val < hMax d.1)).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          simp
        rw [hsum, hc]
      have hpt : ∀ d : Ω × Fin G,
          (if d.2.val < hMin d.1 then (1 : ℝ) else if ¬(d.2.val < hMax d.1) then R else 0) =
          (if d.2.val < hMin d.1 then (1 : ℝ) else 0) +
          (1 - (if d.2.val < hMax d.1 then (1 : ℝ) else 0)) * R := by
        intro d
        by_cases hm : d.2.val < hMin d.1
        · have hM : d.2.val < hMax d.1 := lt_of_lt_of_le hm (hMin_le d.1)
          simp [hm, hM]
        · by_cases hM : d.2.val < hMax d.1
          · simp [hm, hM]
          · simp [hm, hM]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, hmin_cnt, ← Finset.sum_mul, Finset.sum_sub_distrib, hmax_cnt]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardD]
      have h1 : ((Fintype.card Ω : ℝ) * (G : ℝ))⁻¹ *
          (((∑ ω : Ω, hMin ω : Nat) : ℝ) +
           ((Fintype.card Ω : ℝ) * (G : ℝ) - ((∑ ω : Ω, hMax ω : Nat) : ℝ)) * R) =
          pMin + (1 - pMax) * R := by
        dsimp only [pMin, pMax]
        field_simp [hNGpos.ne']
      rw [h1]
      dsimp only [R]
      have hgoal : pMin + (1 - pMax) * ((pMin / pMax) * (1 - (1 - pMax) ^ L)) =
          (pMin / pMax) * (1 - (1 - pMax) ^ (L + 1)) := by
        field_simp [hpMax_pos.ne']
        ring
      exact hgoal

/-- Elementary three-number spread bound: `max a (max b c) - min a (min b c) ≤ |a - c| + |b - c|`. -/
theorem max3_sub_min3_le (a b c : ℝ) :
    max a (max b c) - min a (min b c) ≤ |a - c| + |b - c| := by
  have h1 : max a (max b c) - c ≤ max (a - c) 0 + max (b - c) 0 := by
    have ha : a - c ≤ max (a - c) 0 + max (b - c) 0 := by linarith [le_max_left (a - c) 0, le_max_right (b - c) 0]
    have hb : b - c ≤ max (a - c) 0 + max (b - c) 0 := by linarith [le_max_right (a - c) 0, le_max_left (b - c) 0]
    have hc : (0 : ℝ) ≤ max (a - c) 0 + max (b - c) 0 := by linarith [le_max_right (a - c) 0, le_max_right (b - c) 0]
    have hmax : max a (max b c) ≤ c + (max (a - c) 0 + max (b - c) 0) :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  have h2 : c - min a (min b c) ≤ max (c - a) 0 + max (c - b) 0 := by
    have ha : c - a ≤ max (c - a) 0 + max (c - b) 0 := by linarith [le_max_left (c - a) 0, le_max_right (c - b) 0]
    have hb : c - b ≤ max (c - a) 0 + max (c - b) 0 := by linarith [le_max_right (c - a) 0, le_max_left (c - b) 0]
    have hc : (0 : ℝ) ≤ max (c - a) 0 + max (c - b) 0 := by linarith [le_max_right (c - a) 0, le_max_right (c - b) 0]
    have hmin : c - (max (c - a) 0 + max (c - b) 0) ≤ min a (min b c) :=
      le_min (by linarith) (le_min (by linarith) (by linarith))
    linarith
  have habs : ∀ u : ℝ, max u 0 + max (-u) 0 = |u| := by
    intro u
    rcases le_total 0 u with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
  have hca : max (a - c) 0 + max (c - a) 0 = |a - c| := by
    simpa [neg_sub] using habs (a - c)
  have hcb : max (b - c) 0 + max (c - b) 0 = |b - c| := by
    simpa [neg_sub] using habs (b - c)
  linarith

/-- **3-Way Finite-Grid Dartboard Agreement Bound (`dartSampler_three_way_disagree_le`):**
For any three distributions `P_A, P_B, P_star` on a finite nonempty `Ω`, running the oblivious
`dartSampler G defaultω · L` on shared uniform darts yields simultaneous agreement
`S_A = S_star ∧ S_B = S_star` except with probability at most
`2 * (TV(P_A, P_star) + TV(P_B, P_star)) + 2 * |Ω| / G + (1 - 1 / |Ω|) ^ L`. -/
theorem dartSampler_three_way_disagree_le {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (G : Nat) [NeZero G] (defaultω : Ω) (P_A P_B P_star : ProbDist Ω) (L : Nat) :
    probEvent (dartCoinDist Ω G L)
      (fun r => ¬(dartSampler G defaultω P_A L r = dartSampler G defaultω P_star L r ∧
                  dartSampler G defaultω P_B L r = dartSampler G defaultω P_star L r)) ≤
      2 * (tvDist P_A.p P_star.p + tvDist P_B.p P_star.p) +
        2 * (Fintype.card Ω : ℝ) / (G : ℝ) + (1 - 1 / (Fintype.card Ω : ℝ)) ^ L := by
  classical
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (NeZero.pos G)
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNGpos : (0 : ℝ) < (Fintype.card Ω : ℝ) * (G : ℝ) := mul_pos hNpos hGpos
  let hA := dartHeight G P_A
  let hB := dartHeight G P_B
  let hS := dartHeight G P_star
  let hMin : Ω → Nat := fun ω => min (hA ω) (min (hB ω) (hS ω))
  let hMax : Ω → Nat := fun ω => max (hA ω) (max (hB ω) (hS ω))
  have hMin_le : ∀ ω, hMin ω ≤ hMax ω := fun ω =>
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hMax_le : ∀ ω, hMax ω ≤ G := fun ω =>
    max_le (dartHeight_le G P_A ω) (max_le (dartHeight_le G P_B ω) (dartHeight_le G P_star ω))
  have hAstar_le_max : dartArea G P_star ≤ ∑ ω : Ω, hMax ω :=
    Finset.sum_le_sum fun ω _ => le_trans (le_max_right _ _) (le_max_right _ _)
  have hMax_ge_G : (G : ℝ) ≤ ((∑ ω : Ω, hMax ω : Nat) : ℝ) :=
    le_trans (dartArea_bounds G P_star).1 (by exact_mod_cast hAstar_le_max)
  have hMax_pos : 0 < ∑ ω : Ω, hMax ω := by
    have : (0 : ℝ) < ((∑ ω : Ω, hMax ω : Nat) : ℝ) := lt_of_lt_of_le hGpos hMax_ge_G
    exact_mod_cast this
  have hgood_agree : ∀ (L' : Nat) (r : Fin L' → Ω × Fin G), firstHitGood G hMin hMax L' r = true →
      dartSampler G defaultω P_A L' r = dartSampler G defaultω P_star L' r ∧
      dartSampler G defaultω P_B L' r = dartSampler G defaultω P_star L' r := by
    intro L'
    induction L' with
    | zero => intro r h; simp [firstHitGood] at h
    | succ L' ih =>
        intro r h
        dsimp only [firstHitGood] at h
        rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at h
        rcases h with hlt | ⟨hge, htail⟩
        · have hltA : dartAccept G P_A (r 0) = true :=
            decide_eq_true (lt_of_lt_of_le hlt (min_le_left _ _))
          have hltB : dartAccept G P_B (r 0) = true :=
            decide_eq_true (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _)))
          have hltS : dartAccept G P_star (r 0) = true :=
            decide_eq_true (lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _)))
          simp [dartSampler, hltA, hltB, hltS]
        · have hfA : dartAccept G P_A (r 0) = false :=
            decide_eq_false (fun h => hge (lt_of_lt_of_le h (le_max_left _ _)))
          have hfB : dartAccept G P_B (r 0) = false :=
            decide_eq_false (fun h => hge (lt_of_lt_of_le h (le_trans (le_max_left _ _) (le_max_right _ _))))
          have hfS : dartAccept G P_star (r 0) = false :=
            decide_eq_false (fun h => hge (lt_of_lt_of_le h (le_trans (le_max_right _ _) (le_max_right _ _))))
          simp only [dartSampler, hfA, hfB, hfS, Bool.false_eq_true, ↓reduceIte]
          exact ih (fun i => r i.succ) htail
  have hdis_le : probEvent (dartCoinDist Ω G L)
        (fun r => ¬(dartSampler G defaultω P_A L r = dartSampler G defaultω P_star L r ∧
                    dartSampler G defaultω P_B L r = dartSampler G defaultω P_star L r)) ≤
      1 - probEvent (dartCoinDist Ω G L) (fun r => firstHitGood G hMin hMax L r = true) := by
    have hcomp : probEvent (dartCoinDist Ω G L) (fun r => firstHitGood G hMin hMax L r = true) +
        probEvent (dartCoinDist Ω G L)
          (fun r => ¬(dartSampler G defaultω P_A L r = dartSampler G defaultω P_star L r ∧
                      dartSampler G defaultω P_B L r = dartSampler G defaultω P_star L r)) ≤ 1 := by
      unfold probEvent
      rw [← Finset.sum_add_distrib, ← (dartCoinDist Ω G L).sum_one]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hg : firstHitGood G hMin hMax L r = true
      · have ha := hgood_agree L r hg
        simp [hg, ha]
      · by_cases hd : ¬(dartSampler G defaultω P_A L r = dartSampler G defaultω P_star L r ∧
                        dartSampler G defaultω P_B L r = dartSampler G defaultω P_star L r)
        · simp [hg, hd]
        · simp [hg, hd, (dartCoinDist Ω G L).nonneg r]
    linarith
  have hprob := firstHit_min_in_max_prob G hMin hMax hMin_le hMax_le hMax_pos L
  dsimp only at hprob
  set sumMax : ℝ := ((∑ ω : Ω, hMax ω : Nat) : ℝ)
  set sumMin : ℝ := ((∑ ω : Ω, hMin ω : Nat) : ℝ)
  set pMax : ℝ := sumMax / ((Fintype.card Ω : ℝ) * (G : ℝ))
  set pMin : ℝ := sumMin / ((Fintype.card Ω : ℝ) * (G : ℝ))
  have hsumMax_pos : 0 < sumMax := lt_of_lt_of_le hGpos hMax_ge_G
  have hsumMin_le : sumMin ≤ sumMax := by
    dsimp only [sumMin, sumMax]
    exact_mod_cast (Finset.sum_le_sum fun ω _ => hMin_le ω)
  have hsumMin_nn : 0 ≤ sumMin := Nat.cast_nonneg _
  have hpMax_le1 : pMax ≤ 1 := by
    dsimp only [pMax]
    rw [div_le_one hNGpos]
    calc sumMax = ∑ ω : Ω, (hMax ω : ℝ) := by simp [sumMax]
      _ ≤ ∑ _ω : Ω, (G : ℝ) := Finset.sum_le_sum fun ω _ => by exact_mod_cast hMax_le ω
      _ = (Fintype.card Ω : ℝ) * (G : ℝ) := by simp
  have hpMax_ge : 1 / (Fintype.card Ω : ℝ) ≤ pMax := by
    dsimp only [pMax]
    rw [div_le_div_iff₀ hNpos hNGpos]
    nlinarith
  have hpow_le : (1 - pMax) ^ L ≤ (1 - 1 / (Fintype.card Ω : ℝ)) ^ L :=
    pow_le_pow_left₀ (by linarith) (by linarith) L
  have hratio : pMin / pMax = sumMin / sumMax := by
    dsimp only [pMin, pMax]
    field_simp [hNGpos.ne', hsumMax_pos.ne']
  have h1sub : 1 - (pMin / pMax) * (1 - (1 - pMax) ^ L) ≤
      (sumMax - sumMin) / sumMax + (1 - pMax) ^ L := by
    rw [hratio]
    have hq1 : sumMin / sumMax ≤ 1 := (div_le_one hsumMax_pos).mpr hsumMin_le
    have hpow_nn : 0 ≤ (1 - pMax) ^ L := pow_nonneg (by linarith) L
    have heq : 1 - sumMin / sumMax * (1 - (1 - pMax) ^ L) =
        (sumMax - sumMin) / sumMax + (sumMin / sumMax) * (1 - pMax) ^ L := by
      field_simp [hsumMax_pos.ne']
      ring
    rw [heq]
    nlinarith
  have hdiff : sumMax - sumMin ≤
      2 * (G : ℝ) * (tvDist P_A.p P_star.p + tvDist P_B.p P_star.p) + 2 * (Fintype.card Ω : ℝ) := by
    have hpt : ∀ ω : Ω, (hMax ω : ℝ) - (hMin ω : ℝ) ≤
        (G : ℝ) * |P_A.p ω - P_star.p ω| + (G : ℝ) * |P_B.p ω - P_star.p ω| + 2 := by
      intro ω
      have hmaxR : (hMax ω : ℝ) = max (hA ω : ℝ) (max (hB ω : ℝ) (hS ω : ℝ)) := by
        simp [hMax, Nat.cast_max]
      have hminR : (hMin ω : ℝ) = min (hA ω : ℝ) (min (hB ω : ℝ) (hS ω : ℝ)) := by
        simp [hMin, Nat.cast_min]
      rw [hmaxR, hminR]
      have h3 := max3_sub_min3_le (hA ω : ℝ) (hB ω : ℝ) (hS ω : ℝ)
      have hAS : |(hA ω : ℝ) - (hS ω : ℝ)| ≤ (G : ℝ) * |P_A.p ω - P_star.p ω| + 1 := by
        have bA := dartHeight_bounds G P_A ω
        have bS := dartHeight_bounds G P_star ω
        rw [abs_le]
        have hGe : (G : ℝ) * |P_A.p ω - P_star.p ω| = |(G : ℝ) * P_A.p ω - (G : ℝ) * P_star.p ω| := by
          rw [← mul_sub, abs_mul, abs_of_pos hGpos]
        rw [hGe]
        have h1 : (G : ℝ) * P_A.p ω - (G : ℝ) * P_star.p ω ≤
            |(G : ℝ) * P_A.p ω - (G : ℝ) * P_star.p ω| := le_abs_self _
        have h2 : -((G : ℝ) * P_A.p ω - (G : ℝ) * P_star.p ω) ≤
            |(G : ℝ) * P_A.p ω - (G : ℝ) * P_star.p ω| := neg_le_abs _
        constructor <;> linarith [bA.1, bA.2, bS.1, bS.2]
      have hBS : |(hB ω : ℝ) - (hS ω : ℝ)| ≤ (G : ℝ) * |P_B.p ω - P_star.p ω| + 1 := by
        have bB := dartHeight_bounds G P_B ω
        have bS := dartHeight_bounds G P_star ω
        rw [abs_le]
        have hGe : (G : ℝ) * |P_B.p ω - P_star.p ω| = |(G : ℝ) * P_B.p ω - (G : ℝ) * P_star.p ω| := by
          rw [← mul_sub, abs_mul, abs_of_pos hGpos]
        rw [hGe]
        have h1 : (G : ℝ) * P_B.p ω - (G : ℝ) * P_star.p ω ≤
            |(G : ℝ) * P_B.p ω - (G : ℝ) * P_star.p ω| := le_abs_self _
        have h2 : -((G : ℝ) * P_B.p ω - (G : ℝ) * P_star.p ω) ≤
            |(G : ℝ) * P_B.p ω - (G : ℝ) * P_star.p ω| := neg_le_abs _
        constructor <;> linarith [bB.1, bB.2, bS.1, bS.2]
      linarith
    calc sumMax - sumMin
        = ∑ ω : Ω, ((hMax ω : ℝ) - (hMin ω : ℝ)) := by
            simp only [sumMax, sumMin, Nat.cast_sum, Finset.sum_sub_distrib]
      _ ≤ ∑ ω : Ω, ((G : ℝ) * |P_A.p ω - P_star.p ω| + (G : ℝ) * |P_B.p ω - P_star.p ω| + 2) :=
          Finset.sum_le_sum fun ω _ => hpt ω
      _ = (G : ℝ) * (∑ ω : Ω, |P_A.p ω - P_star.p ω|) +
          (G : ℝ) * (∑ ω : Ω, |P_B.p ω - P_star.p ω|) + 2 * (Fintype.card Ω : ℝ) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
      _ = 2 * (G : ℝ) * (tvDist P_A.p P_star.p + tvDist P_B.p P_star.p) +
          2 * (Fintype.card Ω : ℝ) := by
          unfold tvDist
          ring
  have hdiv : (sumMax - sumMin) / sumMax ≤
      2 * (tvDist P_A.p P_star.p + tvDist P_B.p P_star.p) + 2 * (Fintype.card Ω : ℝ) / (G : ℝ) := by
    have hnn : 0 ≤ sumMax - sumMin := by linarith
    calc (sumMax - sumMin) / sumMax
        ≤ (sumMax - sumMin) / (G : ℝ) := div_le_div_of_nonneg_left hnn hGpos hMax_ge_G
      _ ≤ (2 * (G : ℝ) * (tvDist P_A.p P_star.p + tvDist P_B.p P_star.p) +
            2 * (Fintype.card Ω : ℝ)) / (G : ℝ) := div_le_div_of_nonneg_right hdiff hGpos.le
      _ = 2 * (tvDist P_A.p P_star.p + tvDist P_B.p P_star.p) +
            2 * (Fintype.card Ω : ℝ) / (G : ℝ) := by
          field_simp [hGpos.ne']
  have hgood_eq : probEvent (dartCoinDist Ω G L) (fun r => firstHitGood G hMin hMax L r = true) =
      (pMin / pMax) * (1 - (1 - pMax) ^ L) := hprob
  linarith

/-- **Combined Coupling Expectation Bound (`dartSampler_coupling_expect_le`):**
For any bounded payoff `g : Ω × Ω → [0, 1]` and any three distributions `P_A, P_B, P_star`,
evaluating `g (S_A r, S_B r)` over shared grid darts differs from `𝔼_{ω ∼ P_star} [g (ω, ω)]`
by at most `2 * (TV(P_A, P_star) + TV(P_B, P_star)) + 3 * |Ω| / G + 2 * (1 - 1 / |Ω|) ^ L`. -/
theorem dartSampler_coupling_expect_le {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (G : Nat) [NeZero G] (defaultω : Ω) (P_A P_B P_star : ProbDist Ω) (L : Nat)
    (g : Ω × Ω → ℝ) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1) :
    expect (dartCoinDist Ω G L)
      (fun r => g (dartSampler G defaultω P_A L r, dartSampler G defaultω P_B L r)) ≤
      expect P_star (fun ω => g (ω, ω)) +
        2 * (tvDist P_A.p P_star.p + tvDist P_B.p P_star.p) +
        3 * (Fintype.card Ω : ℝ) / (G : ℝ) + 2 * (1 - 1 / (Fintype.card Ω : ℝ)) ^ L := by
  classical
  let SA := dartSampler G defaultω P_A L
  let SB := dartSampler G defaultω P_B L
  let SS := dartSampler G defaultω P_star L
  let C := dartCoinDist Ω G L
  have h1 : expect C (fun r => g (SA r, SB r)) ≤
      expect C (fun r => g (SS r, SS r)) +
      probEvent C (fun r => ¬(SA r = SS r ∧ SB r = SS r)) := by
    unfold expect probEvent
    dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases h : SA r = SS r ∧ SB r = SS r
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      have hgA : g (SA r, SB r) ≤ 1 := hg1 _
      have hgS : 0 ≤ g (SS r, SS r) := hg0 _
      nlinarith [C.nonneg r]
  have h2 : expect C (fun r => g (SS r, SS r)) =
      expect (mapProbDist SS C) (fun ω => g (ω, ω)) := by
    unfold expect mapProbDist
    dsimp only
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (SS r)]
    · simp
    · intro ω _ hne; simp [hne.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have h3 : expect (mapProbDist SS C) (fun ω => g (ω, ω)) - expect P_star (fun ω => g (ω, ω)) ≤
      tvDist (mapProbDist SS C).p P_star.p := by
    have hsub : expect (mapProbDist SS C) (fun ω => g (ω, ω)) - expect P_star (fun ω => g (ω, ω)) =
        ∑ ω : Ω, ((mapProbDist SS C).p ω - P_star.p ω) * g (ω, ω) := by
      unfold expect
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hsub]
    exact sum_mul_sub_le_tvDist (probDist_isDist _) (probDist_isDist _)
      (fun ω => g (ω, ω)) (fun ω => hg0 (ω, ω)) (fun ω => hg1 (ω, ω))
  have hdis := dartSampler_three_way_disagree_le G defaultω P_A P_B P_star L
  have htv := dartSampler_tvDist_le G defaultω P_star L
  have hring : 3 * (Fintype.card Ω : ℝ) / (G : ℝ) =
      2 * (Fintype.card Ω : ℝ) / (G : ℝ) + (Fintype.card Ω : ℝ) / (G : ℝ) := by ring
  dsimp only [SA, SB, SS, C] at h1 h2 h3
  linarith

/-- Explicit finite grid parameters `(G, L)` achieving arbitrary positive slack `η > 0` for the
3-way finite-grid dartboard sampler on any finite nonempty domain `Ω`. -/
theorem exists_dartGrid_params (Ω : Type) [Fintype Ω] [Nonempty Ω] {η : ℝ} (hη : 0 < η) :
    ∃ (G L : Nat) (_ : NeZero G),
      3 * (Fintype.card Ω : ℝ) / (G : ℝ) + 2 * (1 - 1 / (Fintype.card Ω : ℝ)) ^ L ≤ η := by
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let G : Nat := Nat.ceil (6 * (Fintype.card Ω : ℝ) / η) + 1
  have : NeZero G := ⟨Nat.succ_ne_zero _⟩
  have hG_ge : 6 * (Fintype.card Ω : ℝ) / η ≤ (G : ℝ) := by
    have h1 : 6 * (Fintype.card Ω : ℝ) / η ≤ (Nat.ceil (6 * (Fintype.card Ω : ℝ) / η) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (6 * (Fintype.card Ω : ℝ) / η) : ℝ) ≤ (G : ℝ) := by
      dsimp only [G]; push_cast; linarith
    linarith
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (NeZero.pos G)
  have hterm1 : 3 * (Fintype.card Ω : ℝ) / (G : ℝ) ≤ η / 2 := by
    rw [div_le_iff₀ hGpos]
    have hmul : 6 * (Fintype.card Ω : ℝ) ≤ (G : ℝ) * η := (div_le_iff₀ hη).mp hG_ge
    linarith
  let L : Nat := Nat.ceil ((Fintype.card Ω : ℝ) * Real.log (4 / η)) + 1
  have hL_ge : (Fintype.card Ω : ℝ) * Real.log (4 / η) ≤ (L : ℝ) := by
    have h1 : (Fintype.card Ω : ℝ) * Real.log (4 / η) ≤
        (Nat.ceil ((Fintype.card Ω : ℝ) * Real.log (4 / η)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((Fintype.card Ω : ℝ) * Real.log (4 / η)) : ℝ) ≤ (L : ℝ) := by
      dsimp only [L]; push_cast; linarith
    linarith
  have hbase_nn : 0 ≤ 1 - 1 / (Fintype.card Ω : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
    have : 1 / (Fintype.card Ω : ℝ) ≤ 1 := (div_le_one hNpos).mpr hN1
    linarith
  have hbase_exp : 1 - 1 / (Fintype.card Ω : ℝ) ≤ Real.exp (-(1 / (Fintype.card Ω : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (Fintype.card Ω : ℝ)))]
  have hterm2 : 2 * (1 - 1 / (Fintype.card Ω : ℝ)) ^ L ≤ η / 2 := by
    have hpow : (1 - 1 / (Fintype.card Ω : ℝ)) ^ L ≤ Real.exp (-(L : ℝ) / (Fintype.card Ω : ℝ)) := by
      calc (1 - 1 / (Fintype.card Ω : ℝ)) ^ L
          ≤ (Real.exp (-(1 / (Fintype.card Ω : ℝ)))) ^ L :=
            pow_le_pow_left₀ hbase_nn hbase_exp L
        _ = Real.exp ((L : ℝ) * -(1 / (Fintype.card Ω : ℝ))) := (Real.exp_nat_mul _ L).symm
        _ = Real.exp (-(L : ℝ) / (Fintype.card Ω : ℝ)) := by ring_nf
    have hexp_le : Real.exp (-(L : ℝ) / (Fintype.card Ω : ℝ)) ≤ η / 4 := by
      have hdiv : Real.log (4 / η) ≤ (L : ℝ) / (Fintype.card Ω : ℝ) := by
        rw [le_div_iff₀ hNpos]
        linarith
      have hneg : -(L : ℝ) / (Fintype.card Ω : ℝ) ≤ -Real.log (4 / η) := by
        rw [neg_div]
        linarith
      calc Real.exp (-(L : ℝ) / (Fintype.card Ω : ℝ))
          ≤ Real.exp (-Real.log (4 / η)) := Real.exp_le_exp.mpr hneg
        _ = (Real.exp (Real.log (4 / η)))⁻¹ := Real.exp_neg _
        _ = (4 / η)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hη)]
        _ = η / 4 := by field_simp [hη.ne']
    linarith
  exact ⟨G, L, inferInstance, by linarith⟩

/-- Concrete strict-slack witness at `δ = 1 / 4`, `k = 1024`, `m₁ = 10`:
`10 < (1/4)^2 * 1024 / (8 * Real.log 2)` with explicit rational margin `η = 1 / 20 > 0`. -/
theorem dartboard_strict_slack_example :
    (10 : ℝ) < (1 / 4 : ℝ) ^ 2 * (1024 : ℝ) / (8 * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have h := Real.log_two_lt_d9
    linarith
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

end FiniteGridDartboard

/-! ## Section 4: Appendix A Lemma 1 (Coupled Round Elimination) -/

section CoupledRoundElimination

/-- Extract the single-bit leaf output from a `1`-message Alice protocol. -/
def oneMsgAliceOut {X Y : Type} {m₁ : Nat}
    (cont : Fin (2 ^ m₁) → RoundCommProtocol X Y Bool .bob []) (m : Fin (2 ^ m₁)) : Bool :=
  match cont m with
  | .leaf _ out => out

/-- Evaluation of a `1`-message Alice protocol equals `oneMsgAliceOut cont (msg x)`. -/
theorem eval_oneMsgAlice {X Y : Type} {m₁ : Nat} (msg : X → Fin (2 ^ m₁))
    (cont : Fin (2 ^ m₁) → RoundCommProtocol X Y Bool .bob []) (x : X) (y : Y) :
    (RoundCommProtocol.aliceSend m₁ [] msg cont).eval x y = oneMsgAliceOut cont (msg x) := by
  dsimp only [RoundCommProtocol.eval, oneMsgAliceOut]
  cases h : cont (msg x) with
  | leaf s out => rfl

/-- Product splitting helper separating coordinate `i` from `{j : ι // j ≠ i}`. -/
theorem prod_split_ne {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (g : ι → ℝ) :
    ∏ j : ι, g j = g i * ∏ j : {j : ι // j ≠ i}, g j.1 := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)]
  congr 1; symm
  exact Finset.prod_bij (fun (j : {j : ι // j ≠ i}) _ => j.1)
    (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Pointwise mass formula for `condFst J b` when `(sndMarginal J).p b > 0`. -/
theorem condFst_p_of_pos {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (J : ProbDist (α × β)) {b : β} (hb : 0 < (sndMarginal J).p b) (a : α) :
    (condFst J b).p a = J.p (a, b) / (sndMarginal J).p b := by
  simp only [condFst, hb, ↓reduceDIte]

/-- Normalization helper for projecting `ProbDist (α × (β × γ))` onto `α × β`. -/
theorem marg_fst_mid_sum_one {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : ProbDist (α × (β × γ))) :
    ∑ ab : α × β, ∑ c : γ, J.p (ab.1, (ab.2, c)) = 1 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : α, ∑ b : β, ∑ c : γ, J.p (a, (b, c)) = ∑ bc : β × γ, J.p (a, bc) :=
    fun a => (Fintype.sum_prod_type (fun bc : β × γ => J.p (a, bc))).symm
  simp_rw [h1]
  rw [← Fintype.sum_prod_type]
  exact J.sum_one

/-- Normalization helper for projecting `ProbDist (α × (β × γ))` onto `α × γ`. -/
theorem marg_fst_snd_sum_one {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : ProbDist (α × (β × γ))) :
    ∑ ac : α × γ, ∑ b : β, J.p (ac.1, (b, ac.2)) = 1 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : α, ∑ c : γ, ∑ b : β, J.p (a, (b, c)) = ∑ bc : β × γ, J.p (a, bc) := fun a => by
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type (fun bc : β × γ => J.p (a, bc))).symm
  simp_rw [h1]
  rw [← Fintype.sum_prod_type]
  exact J.sum_one

/-- Sum of `(k : ℝ)⁻¹` over `Fin k` equals `1` when `k ≠ 0`. -/
theorem sum_fin_inv_card (k : Nat) [NeZero k] : ∑ _i : Fin k, (k : ℝ)⁻¹ = 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hkpos.ne']

/-- Pointwise mass formula for `prodSeqProbDist α k Ds` as a finite product over `Fin k`. -/
theorem prodSeqProbDist_p_eq_prod {α : Type*} [Fintype α] :
    ∀ (k : Nat) (Ds : Fin k → ProbDist α) (f : Fin k → α),
      (prodSeqProbDist α k Ds).p f = ∏ j : Fin k, (Ds j).p (f j)
  | 0, _, _ => by unfold prodSeqProbDist; simp; rfl
  | k + 1, Ds, f => by
      change (Ds 0).p (f 0) * (prodSeqProbDist α k (fun i => Ds i.succ)).p (fun i => f i.succ) = _
      rw [prodSeqProbDist_p_eq_prod k (fun i => Ds i.succ) (fun i => f i.succ), Fin.prod_univ_succ]

/-- Fubini swap for nested finite expectations `expect P (fun a => expect Q (fun b => g a b))`. -/
theorem expect_comm {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) (g : α → β → ℝ) :
    expect P (fun a => expect Q (fun b => g a b)) =
      expect Q (fun b => expect P (fun a => g a b)) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Normalization helper for uniform `Fin k` product weight `(k : ℝ)⁻¹ * P.p y`. -/
theorem sum_unif_mul_probDist {k : Nat} [NeZero k] {α : Type*} [Fintype α] (P : ProbDist α) :
    ∑ q : Fin k × α, (k : ℝ)⁻¹ * P.p q.2 = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∑ a : α, (k : ℝ)⁻¹ * P.p a = (k : ℝ)⁻¹ := by
    rw [← Finset.mul_sum, P.sum_one, mul_one]
  simp_rw [hinner]
  exact sum_fin_inv_card k

/-- **Special Case of Lemma 1 (`ms = []`):**
Eliminating Alice's sole `m₁`-bit message from a `1`-message protocol for `f^[k]` under `D^[k]`
with `m₁ < δ² k / (8 ln 2)` yields a `0`-message constant protocol for `f` under `D` with error
at most `ε + δ`. -/
theorem lemma1_round_elim_alice_one_msg {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (D : ProbDist (X × Y)) (k : Nat) [NeZero k] (m₁ : Nat)
    (π : RoundCommProtocol (Fin k → X) ((Fin k → Y) × Fin k) Bool .alice [m₁])
    {ε δ : ℝ} (hδ : 0 < δ) (hm₁ : (m₁ : ℝ) < δ ^ 2 * (k : ℝ) / (8 * Real.log 2))
    (hπ : π.distErr (blockGameFn f k) (blockGameDist D k) ≤ ε) :
    ∃ out : Bool, (RoundCommProtocol.leaf .bob out).distErr f D ≤ ε + δ := by
  classical
  cases π with
  | aliceSend _ _ msg cont =>
      let outOf : Fin (2 ^ m₁) → Bool := oneMsgAliceOut cont
      let K : (Fin k → X × Y) → ProbDist (Fin (2 ^ m₁)) :=
        fun xy => diracProbDist (msg (fun i => (xy i).1))
      let prodD : ProbDist (Fin k → X × Y) := prodSeqProbDist (X × Y) k (fun _ => D)
      let lawM : ProbDist (Fin (2 ^ m₁)) :=
        mapProbDist (fun xy : Fin k → X × Y => msg (fun i => (xy i).1)) prodD
      have hmi_sum : ∑ j : Fin k, mutualInfo2 (coordJoint (fun _ => D) K j) ≤ (m₁ : ℝ) :=
        le_trans (mutualInfo2_prodSeq_ge_sum k (fun _ => D) K) (mutualInfo2_le_bits m₁ _)
      have hfst_j : ∀ j : Fin k, fstMarginal (coordJoint (fun _ => D) K j) = D := fun j => by
        ext p; unfold fstMarginal coordJoint K; dsimp only; rw [Finset.sum_comm]
        have hinner : ∀ xy : Fin k → X × Y,
            ∑ m : Fin (2 ^ m₁),
              (if xy j = p then (prodSeqProbDist (X × Y) k fun _ => D).p xy *
                (diracProbDist (msg fun i => (xy i).1)).p m else 0) =
            if xy j = p then (prodSeqProbDist (X × Y) k fun _ => D).p xy else 0 := fun xy => by
          by_cases hxy : xy j = p
          · simp only [hxy, ↓reduceIte, ← Finset.mul_sum, (diracProbDist _).sum_one, mul_one]
          · simp [hxy]
        simp_rw [hinner]
        let e : (Fin k → X × Y) ≃ (X × Y) × ({i : Fin k // i ≠ j} → X × Y) :=
          { toFun := fun xy => (xy j, fun i => xy i.1)
            invFun := fun q i => if h : i = j then q.1 else q.2 ⟨i, h⟩
            left_inv := fun xy => by funext i; by_cases h : i = j <;> simp [h]
            right_inv := fun ⟨a, rest⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi]) }
        rw [Fintype.sum_equiv e
          (fun xy => if xy j = p then (prodSeqProbDist (X × Y) k fun _ => D).p xy else 0)
          (fun q => if q.1 = p then D.p q.1 * ∏ i : {i : Fin k // i ≠ j}, D.p (q.2 i) else 0)
          (fun xy => by
            simp only [e, Equiv.coe_fn_mk]
            by_cases hxy : xy j = p
            · simp only [hxy, ↓reduceIte]
              rw [prodSeqProbDist_p_eq_prod, prod_split_ne j (fun i => D.p (xy i)), hxy]
            · simp [hxy])]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
        · simp only [↓reduceIte, ← Finset.mul_sum]
          have hrest : ∑ rest : {i : Fin k // i ≠ j} → X × Y,
              ∏ i : {i : Fin k // i ≠ j}, D.p (rest i) = 1 := by
            rw [← Fintype.prod_sum (fun (_ : {i : Fin k // i ≠ j}) (a : X × Y) => D.p a)]
            simp [D.sum_one]
          rw [hrest, mul_one]
        · intro p' _ hne; simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have hsnd_j : ∀ j : Fin k, sndMarginal (coordJoint (fun _ => D) K j) = lawM := fun j => by
        ext m; unfold sndMarginal coordJoint K lawM mapProbDist; dsimp only [prodD]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [Finset.sum_eq_single (xy j)]
        · simp only [↓reduceIte, diracProbDist]
          by_cases hm : msg (fun i => (xy i).1) = m
          · simp [hm]
          · simp [hm, Ne.symm hm]
        · intro p _ hne; simp [hne.symm]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have htv_sq : ∑ j : Fin k, (k : ℝ)⁻¹ * ∑ m : Fin (2 ^ m₁), lawM.p m *
            tvDist (condFst (coordJoint (fun _ => D) K j) m).p D.p ^ 2 ≤
          (Real.log 2 / 2) * (m₁ : ℝ) / (k : ℝ) := by
        have hsum_pin : ∑ j : Fin k, ∑ m : Fin (2 ^ m₁), lawM.p m *
            tvDist (condFst (coordJoint (fun _ => D) K j) m).p D.p ^ 2 ≤
            (Real.log 2 / 2) * (m₁ : ℝ) := by
          calc _ ≤ ∑ j : Fin k, (Real.log 2 / 2) * mutualInfo2 (coordJoint (fun _ => D) K j) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hp := proposition11_pinsker_cond_tv_sq_le (coordJoint (fun _ => D) K j)
                rwa [hfst_j j, hsnd_j j] at hp
            _ = (Real.log 2 / 2) * ∑ j : Fin k, mutualInfo2 (coordJoint (fun _ => D) K j) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (Real.log 2 / 2) * (m₁ : ℝ) := mul_le_mul_of_nonneg_left hmi_sum (by positivity)
        rw [← Finset.mul_sum, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hsum_pin hkpos.le
      have htv_avg : ∑ j : Fin k, (k : ℝ)⁻¹ * ∑ m : Fin (2 ^ m₁), lawM.p m *
            tvDist (condFst (coordJoint (fun _ => D) K j) m).p D.p ≤ δ := by
        let w : Fin k × Fin (2 ^ m₁) → ℝ := fun jm => (k : ℝ)⁻¹ * lawM.p jm.2
        let a : Fin k × Fin (2 ^ m₁) → ℝ :=
          fun jm => tvDist (condFst (coordJoint (fun _ => D) K jm.1) jm.2).p D.p
        have hjen := weighted_sq_le Finset.univ w a
          (fun jm _ => mul_nonneg (inv_nonneg.mpr hkpos.le) (lawM.nonneg jm.2))
          (sum_unif_mul_probDist lawM)
        have hL_eq : ∑ jm : Fin k × Fin (2 ^ m₁), w jm * a jm =
            ∑ j : Fin k, (k : ℝ)⁻¹ * ∑ m : Fin (2 ^ m₁), lawM.p m *
              tvDist (condFst (coordJoint (fun _ => D) K j) m).p D.p := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by dsimp only [w, a]; ring
        have hR_eq : ∑ jm : Fin k × Fin (2 ^ m₁), w jm * a jm ^ 2 =
            ∑ j : Fin k, (k : ℝ)⁻¹ * ∑ m : Fin (2 ^ m₁), lawM.p m *
              tvDist (condFst (coordJoint (fun _ => D) K j) m).p D.p ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by dsimp only [w, a]; ring
        rw [hL_eq, hR_eq] at hjen
        have hbound : (Real.log 2 / 2) * (m₁ : ℝ) / (k : ℝ) < δ ^ 2 := by
          have hm' : (m₁ : ℝ) * (8 * Real.log 2) < δ ^ 2 * (k : ℝ) :=
            (lt_div_iff₀ (by positivity)).mp hm₁
          rw [div_lt_iff₀ hkpos]; nlinarith
        have hsq_le : (∑ j : Fin k, (k : ℝ)⁻¹ * ∑ m : Fin (2 ^ m₁), lawM.p m *
            tvDist (condFst (coordJoint (fun _ => D) K j) m).p D.p) ^ 2 ≤ δ ^ 2 :=
          le_trans (le_trans hjen htv_sq) hbound.le
        nlinarith [hδ]
      have herr_eq : (RoundCommProtocol.aliceSend m₁ [] msg cont).distErr
            (blockGameFn f k) (blockGameDist D k) =
          ∑ j : Fin k, (k : ℝ)⁻¹ * ∑ m : Fin (2 ^ m₁), lawM.p m *
            expect (condFst (coordJoint (fun _ => D) K j) m)
              (fun p => if outOf m = f p.1 p.2 then 0 else 1) := by
        unfold RoundCommProtocol.distErr expect blockGameDist blockGameFn; dsimp only
        let e : ((Fin k → X) × (Fin k → Y)) ≃ (Fin k → X × Y) :=
          { toFun := fun p i => (p.1 i, p.2 i)
            invFun := fun xy => (fun i => (xy i).1, fun i => (xy i).2)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        have h1 : ∑ x : (Fin k → X) × ((Fin k → Y) × Fin k),
            (∏ i : Fin k, D.p (x.1 i, x.2.1 i)) * (k : ℝ)⁻¹ *
              (if (RoundCommProtocol.aliceSend m₁ [] msg cont).eval x.1 x.2 =
                  f (x.1 x.2.2) (x.2.1 x.2.2) then 0 else 1) =
            ∑ j : Fin k, (k : ℝ)⁻¹ * ∑ xy : Fin k → X × Y,
              prodD.p xy * (if outOf (msg (fun i => (xy i).1)) = f (xy j).1 (xy j).2 then 0 else 1) := by
          rw [Fintype.sum_prod_type]
          calc _ = ∑ x : Fin k → X, ∑ y : Fin k → Y, ∑ j : Fin k, (∏ i : Fin k, D.p (x i, y i)) *
                (k : ℝ)⁻¹ * (if outOf (msg x) = f (x j) (y j) then 0 else 1) :=
                Finset.sum_congr rfl fun x _ => by
                  rw [Fintype.sum_prod_type]
                  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => by
                    rw [eval_oneMsgAlice]
            _ = ∑ x : Fin k → X, ∑ j : Fin k, ∑ y : Fin k → Y, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j : Fin k, ∑ x : Fin k → X, ∑ y : Fin k → Y, _ := Finset.sum_comm
            _ = ∑ j : Fin k, (k : ℝ)⁻¹ * ∑ xy : (Fin k → X) × (Fin k → Y),
                  (∏ i : Fin k, D.p (xy.1 i, xy.2 i)) *
                    (if outOf (msg xy.1) = f (xy.1 j) (xy.2 j) then 0 else 1) :=
                Finset.sum_congr rfl fun j _ => by
                  rw [Fintype.sum_prod_type, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
            _ = _ := Finset.sum_congr rfl fun j _ => congrArg _
                  (Fintype.sum_equiv e _ _ (fun xy => by
                    simp only [e, Equiv.coe_fn_mk, prodD]; rw [prodSeqProbDist_p_eq_prod]))
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
        have hfib : ∑ xy : Fin k → X × Y,
            prodD.p xy * (if outOf (msg (fun i => (xy i).1)) = f (xy j).1 (xy j).2 then 0 else 1) =
            ∑ m : Fin (2 ^ m₁), ∑ p : X × Y,
              (coordJoint (fun _ => D) K j).p (p, m) * (if outOf m = f p.1 p.2 then 0 else 1) := by
          unfold coordJoint K; dsimp only [prodD]
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          calc _ = ∑ xy : Fin k → X × Y, ∑ m : Fin (2 ^ m₁), ∑ p : X × Y,
                (if xy j = p then (prodSeqProbDist (X × Y) k fun _ => D).p xy *
                  (diracProbDist (msg fun i => (xy i).1)).p m else 0) *
                  (if outOf m = f p.1 p.2 then 0 else 1) :=
                Finset.sum_congr rfl fun xy _ => by
                  rw [Finset.sum_eq_single (msg (fun i => (xy i).1))]
                  · rw [Finset.sum_eq_single (xy j)]
                    · simp [diracProbDist]
                    · intro p _ hne; simp [hne.symm]
                    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
                  · intro m _ hne; exact Finset.sum_eq_zero fun p _ => by simp [diracProbDist, hne]
                  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
            _ = ∑ xy : Fin k → X × Y, ∑ p : X × Y, ∑ m : Fin (2 ^ m₁), _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ p : X × Y, ∑ xy : Fin k → X × Y, ∑ m : Fin (2 ^ m₁), _ := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hfib]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : 0 < lawM.p m
        · have hm' : 0 < (sndMarginal (coordJoint (fun _ => D) K j)).p m := by rwa [hsnd_j j]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [condFst_p_of_pos _ hm', hsnd_j j]; field_simp [hm.ne']
        · have hm0 : lawM.p m = 0 := le_antisymm (le_of_not_gt hm) (lawM.nonneg m)
          rw [hm0, zero_mul]
          refine Finset.sum_eq_zero fun p _ => ?_
          have hle : (coordJoint (fun _ => D) K j).p (p, m) ≤ lawM.p m := by
            rw [← hsnd_j j]
            exact Finset.single_le_sum (fun p' _ => (coordJoint (fun _ => D) K j).nonneg (p', m))
              (Finset.mem_univ p)
          have h0 : (coordJoint (fun _ => D) K j).p (p, m) = 0 :=
            le_antisymm (by linarith) ((coordJoint (fun _ => D) K j).nonneg (p, m))
          simp [h0]
      have havg_out : ∑ m : Fin (2 ^ m₁), lawM.p m *
          (RoundCommProtocol.leaf .bob (outOf m)).distErr f D ≤ ε + δ := by
        have hdiff : ∑ m : Fin (2 ^ m₁), lawM.p m *
              (RoundCommProtocol.leaf .bob (outOf m)).distErr f D -
            (RoundCommProtocol.aliceSend m₁ [] msg cont).distErr
              (blockGameFn f k) (blockGameDist D k) ≤
            ∑ j : Fin k, (k : ℝ)⁻¹ * ∑ m : Fin (2 ^ m₁), lawM.p m *
              tvDist (condFst (coordJoint (fun _ => D) K j) m).p D.p := by
          rw [herr_eq]
          have hconst : ∑ m : Fin (2 ^ m₁), lawM.p m *
              (RoundCommProtocol.leaf .bob (outOf m)).distErr f D =
              ∑ j : Fin k, (k : ℝ)⁻¹ * ∑ m : Fin (2 ^ m₁), lawM.p m *
                expect D (fun p => if outOf m = f p.1 p.2 then 0 else 1) := by
            rw [← Finset.sum_mul, sum_fin_inv_card k, one_mul]; rfl
          rw [hconst, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (inv_nonneg.mpr hkpos.le)
          rw [← mul_sub]
          refine mul_le_mul_of_nonneg_left ?_ (lawM.nonneg m)
          rw [tvDist_comm]
          have hsub : expect D (fun p => if outOf m = f p.1 p.2 then 0 else 1) -
              expect (condFst (coordJoint (fun _ => D) K j) m)
                (fun p => if outOf m = f p.1 p.2 then 0 else 1) =
              ∑ p : X × Y, (D.p p - (condFst (coordJoint (fun _ => D) K j) m).p p) *
                (if outOf m = f p.1 p.2 then 0 else 1) := by
            unfold expect; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring
          rw [hsub]
          exact sum_mul_sub_le_tvDist (probDist_isDist D) (probDist_isDist _) _
            (fun p => by split_ifs <;> norm_num) (fun p => by split_ifs <;> norm_num)
        linarith
      obtain ⟨m₀, hm₀⟩ := exists_le_of_weighted_sum_le (probDist_isDist lawM) havg_out
      exact ⟨outOf m₀, hm₀⟩

/-- Non-empty index complement `{j : Fin k // j ≠ i}` used for `W^{-i}` in Appendix A. -/
abbrev OtherIdx (k : Nat) (i : Fin k) := {j : Fin k // j ≠ i}

/-- Assignment of revealed coordinates `W^{-i} : {j : Fin k // j ≠ i} → X ⊕ Y` (repairing the
`MY^{-1}` typo in BLP15 Appendix A). -/
abbrev OtherW (X Y : Type) (k : Nat) (i : Fin k) := OtherIdx k i → X ⊕ Y

/-- Single-coordinate side-revelation distribution `W_j`: reveals `Sum.inl X_j` with probability
`1 / 2` and `Sum.inr Y_j` with probability `1 / 2`. -/
noncomputable def distW {X Y : Type} [Fintype X] [Fintype Y] (D : ProbDist (X × Y)) :
    ProbDist (X ⊕ Y) where
  p u := match u with
    | Sum.inl x => (1 / 2 : ℝ) * (fstMarginal D).p x
    | Sum.inr y => (1 / 2 : ℝ) * (sndMarginal D).p y
  nonneg u := by
    cases u with
    | inl x => exact mul_nonneg (by norm_num) ((fstMarginal D).nonneg x)
    | inr y => exact mul_nonneg (by norm_num) ((sndMarginal D).nonneg y)
  sum_one := by
    rw [Fintype.sum_sum_type, ← Finset.mul_sum, ← Finset.mul_sum,
      (fstMarginal D).sum_one, (sndMarginal D).sum_one]
    norm_num

/-- Independent product distribution of `W^{-i}` over all coordinates `j ≠ i`. -/
noncomputable def distOtherW {X Y : Type} [Fintype X] [Fintype Y] (D : ProbDist (X × Y))
    (k : Nat) (i : Fin k) : ProbDist (OtherW X Y k i) where
  p w := ∏ j : OtherIdx k i, (distW D).p (w j)
  nonneg w := Finset.prod_nonneg fun j _ => (distW D).nonneg (w j)
  sum_one := by
    classical
    rw [← Fintype.prod_sum (fun (_ : OtherIdx k i) (u : X ⊕ Y) => (distW D).p u)]
    simp [(distW D).sum_one]

/-- Alice-side factor of the conditional joint kernel on coordinate `j ≠ i` given `W_j = u`. -/
noncomputable def factorA {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : ProbDist (X × Y)) (u : X ⊕ Y) (a : X) : ℝ :=
  match u with
  | Sum.inl a₀ => if a = a₀ then 1 else 0
  | Sum.inr b₀ => D.p (a, b₀)

/-- Bob-side factor of the conditional joint kernel on coordinate `j ≠ i` given `W_j = u`. -/
noncomputable def factorB {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (D : ProbDist (X × Y)) (u : X ⊕ Y) (b : Y) : ℝ :=
  match u with
  | Sum.inl a₀ => D.p (a₀, b)
  | Sum.inr b₀ => if b = b₀ then 1 else 0

/-- Nonnegativity of `factorA`. -/
theorem factorA_nonneg {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : ProbDist (X × Y)) (u : X ⊕ Y) (a : X) : 0 ≤ factorA D u a := by
  cases u with
  | inl a₀ => dsimp only [factorA]; split_ifs <;> norm_num
  | inr b₀ => exact D.nonneg (a, b₀)

/-- Nonnegativity of `factorB`. -/
theorem factorB_nonneg {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (D : ProbDist (X × Y)) (u : X ⊕ Y) (b : Y) : 0 ≤ factorB D u b := by
  cases u with
  | inl a₀ => exact D.nonneg (a₀, b)
  | inr b₀ => dsimp only [factorB]; split_ifs <;> norm_num

/-- Summing `(1 / 2) * factorA D u a * factorB D u b` over `u : X ⊕ Y` recovers `D.p (a, b)`. -/
theorem sum_half_factorA_mul_factorB {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (D : ProbDist (X × Y)) (a : X) (b : Y) :
    ∑ u : X ⊕ Y, (1 / 2 : ℝ) * (factorA D u a * factorB D u b) = D.p (a, b) := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ a₀ : X, (1 / 2 : ℝ) * (factorA D (Sum.inl a₀) a * factorB D (Sum.inl a₀) b) =
      (1 / 2 : ℝ) * D.p (a, b) := by
    rw [Finset.sum_eq_single a]
    · simp [factorA, factorB]
    · intro a₀ _ hne; simp [factorA, hne.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have h2 : ∑ b₀ : Y, (1 / 2 : ℝ) * (factorA D (Sum.inr b₀) a * factorB D (Sum.inr b₀) b) =
      (1 / 2 : ℝ) * D.p (a, b) := by
    rw [Finset.sum_eq_single b]
    · simp [factorA, factorB]
    · intro b₀ _ hne; simp [factorB, hne.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [h1, h2]
  ring

/-- Product of `factorA` and `factorB` marginals equals `2 * (distW D).p u`. -/
theorem sum_factorA_mul_sum_factorB {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (D : ProbDist (X × Y)) (u : X ⊕ Y) :
    (1 / 2 : ℝ) * ((∑ a : X, factorA D u a) * (∑ b : Y, factorB D u b)) = (distW D).p u := by
  cases u with
  | inl a₀ =>
      have hA : ∑ a : X, factorA D (Sum.inl a₀) a = 1 := by simp [factorA]
      rw [hA, one_mul]
      rfl
  | inr b₀ =>
      have hB : ∑ b : Y, factorB D (Sum.inr b₀) b = 1 := by simp [factorB]
      rw [hB, mul_one]
      rfl

/-- Unnormalized Alice completion weight `weightA` for `x' : Fin k → X` consistent with
`(M = m, W^{-i} = w, X_i = x)`. -/
noncomputable def weightA {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (m : Fin (2 ^ m₁)) (w : OtherW X Y k i) (x : X) (x' : Fin k → X) : ℝ :=
  if msg x' = m ∧ x' i = x then ∏ j : OtherIdx k i, factorA D (w j) (x' j.1) else 0

/-- Unnormalized Bob completion weight `weightB` for `y' : Fin k → Y` consistent with
`(W^{-i} = w, Y_i = y)` (independent of `m` and `x`). -/
noncomputable def weightB {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (D : ProbDist (X × Y)) {k : Nat} (i : Fin k) (w : OtherW X Y k i) (y : Y)
    (y' : Fin k → Y) : ℝ :=
  if y' i = y then ∏ j : OtherIdx k i, factorB D (w j) (y' j.1) else 0

/-- Normalization constant `Z_A(i, m, w, x) = ∑ x', weightA ... x'`. -/
noncomputable def normZA {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (m : Fin (2 ^ m₁)) (w : OtherW X Y k i) (x : X) : ℝ :=
  ∑ x' : Fin k → X, weightA D msg i m w x x'

/-- Normalization constant `Z_B(i, w, y) = ∑ y', weightB ... y'`. -/
noncomputable def normZB {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (D : ProbDist (X × Y)) {k : Nat} (i : Fin k) (w : OtherW X Y k i) (y : Y) : ℝ :=
  ∑ y' : Fin k → Y, weightB D i w y y'

/-- Nonnegativity of `weightA`. -/
theorem weightA_nonneg {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (m : Fin (2 ^ m₁)) (w : OtherW X Y k i) (x : X) (x' : Fin k → X) :
    0 ≤ weightA D msg i m w x x' := by
  unfold weightA
  split_ifs
  · exact Finset.prod_nonneg fun j _ => factorA_nonneg D (w j) (x' j.1)
  · exact le_rfl

/-- Nonnegativity of `weightB`. -/
theorem weightB_nonneg {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (D : ProbDist (X × Y)) {k : Nat} (i : Fin k) (w : OtherW X Y k i) (y : Y)
    (y' : Fin k → Y) :
    0 ≤ weightB D i w y y' := by
  unfold weightB
  split_ifs
  · exact Finset.prod_nonneg fun j _ => factorB_nonneg D (w j) (y' j.1)
  · exact le_rfl

/-- Summing `normZA` over `m` gives `∏ j : OtherIdx k i, ∑ a, factorA D (w j) a`. -/
theorem sum_normZA_eq {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (w : OtherW X Y k i) (x : X) :
    ∑ m : Fin (2 ^ m₁), normZA D msg i m w x =
      ∏ j : OtherIdx k i, ∑ a : X, factorA D (w j) a := by
  unfold normZA weightA
  rw [Finset.sum_comm]
  have h1 : ∀ x' : Fin k → X,
      ∑ m : Fin (2 ^ m₁), (if msg x' = m ∧ x' i = x then
        ∏ j : OtherIdx k i, factorA D (w j) (x' j.1) else 0) =
      if x' i = x then ∏ j : OtherIdx k i, factorA D (w j) (x' j.1) else 0 := by
    intro x'
    rw [Finset.sum_eq_single (msg x')]
    · by_cases hxi : x' i = x <;> simp [hxi]
    · intro m _ hne; simp [hne.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [h1]
  let e : (Fin k → X) ≃ X × (OtherIdx k i → X) :=
    { toFun := fun x' => (x' i, fun j => x' j.1)
      invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
      left_inv := fun x' => by funext j; by_cases h : j = i <;> simp [h]
      right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
  rw [Fintype.sum_equiv e
    (fun x' => if x' i = x then ∏ j : OtherIdx k i, factorA D (w j) (x' j.1) else 0)
    (fun p => if p.1 = x then ∏ j : OtherIdx k i, factorA D (w j) (p.2 j) else 0)
    (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    exact (Fintype.prod_sum (fun j a => factorA D (w j) a)).symm
  · intro a _ hne; simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Exact product formula for `normZB`: independent of `y`. -/
theorem normZB_eq {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (D : ProbDist (X × Y)) {k : Nat} (i : Fin k) (w : OtherW X Y k i) (y : Y) :
    normZB D i w y = ∏ j : OtherIdx k i, ∑ b : Y, factorB D (w j) b := by
  unfold normZB weightB
  let e : (Fin k → Y) ≃ Y × (OtherIdx k i → Y) :=
    { toFun := fun y' => (y' i, fun j => y' j.1)
      invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
      left_inv := fun y' => by funext j; by_cases h : j = i <;> simp [h]
      right_inv := fun ⟨b, r⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
  rw [Fintype.sum_equiv e
    (fun y' => if y' i = y then ∏ j : OtherIdx k i, factorB D (w j) (y' j.1) else 0)
    (fun p => if p.1 = y then ∏ j : OtherIdx k i, factorB D (w j) (p.2 j) else 0)
    (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    exact (Fintype.prod_sum (fun j b => factorB D (w j) b)).symm
  · intro b _ hne; simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Product splitting helper: separates coordinate `i` from `OtherIdx k i`. -/
theorem prod_split_otherIdx {k : Nat} (i : Fin k) (g : Fin k → ℝ) :
    ∏ j : Fin k, g j = g i * ∏ j : OtherIdx k i, g j.1 :=
  prod_split_ne i g

/-- Summing `normZA * normZB` weighted by `(1/2)^{k-1} * D(x,y)` over `m` yields
`(distOtherW D k i).p w * D.p (x, y)`. -/
theorem sum_m_jointMWXY_term {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (D : ProbDist (X × Y)) {k m₁ : Nat}
    (msg : (Fin k → X) → Fin (2 ^ m₁)) (i : Fin k) (w : OtherW X Y k i) (xy : X × Y) :
    ∑ m : Fin (2 ^ m₁),
      ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p xy *
        normZA D msg i m w xy.1 * normZB D i w xy.2 =
      (distOtherW D k i).p w * D.p xy := by
  have hfac : ∑ m : Fin (2 ^ m₁),
      ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p xy *
        normZA D msg i m w xy.1 * normZB D i w xy.2 =
      ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p xy *
        (∑ m : Fin (2 ^ m₁), normZA D msg i m w xy.1) * normZB D i w xy.2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hfac, sum_normZA_eq, normZB_eq]
  have hprod : ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) *
      ((∏ j : OtherIdx k i, ∑ a : X, factorA D (w j) a) *
       (∏ j : OtherIdx k i, ∑ b : Y, factorB D (w j) b)) = (distOtherW D k i).p w := by
    unfold distOtherW; dsimp only
    rw [← Finset.prod_mul_distrib]
    have hpow : (1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i)) =
        ∏ _j : OtherIdx k i, (1 / 2 : ℝ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => sum_factorA_mul_sum_factorB D (w j)
  calc _ = ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) *
        ((∏ j : OtherIdx k i, ∑ a : X, factorA D (w j) a) *
         (∏ j : OtherIdx k i, ∑ b : Y, factorB D (w j) b)) * D.p xy := by ring
    _ = (distOtherW D k i).p w * D.p xy := by rw [hprod]

/-- Exact joint distribution `jointMWXY` of `((M, W^{-i}), (X_i, Y_i))` in Appendix A. -/
noncomputable def jointMWXY {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) : ProbDist ((Fin (2 ^ m₁) × OtherW X Y k i) × (X × Y)) where
  p q := ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p q.2 *
      normZA D msg i q.1.1 q.1.2 q.2.1 * normZB D i q.1.2 q.2.2
  nonneg q := by
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (D.nonneg q.2)) ?_) ?_
    · positivity
    · exact Finset.sum_nonneg fun x' _ => weightA_nonneg D msg i q.1.1 q.1.2 q.2.1 x'
    · exact Finset.sum_nonneg fun y' _ => weightB_nonneg D i q.1.2 q.2.2 y'
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hsum : ∑ mw : Fin (2 ^ m₁) × OtherW X Y k i, ∑ xy : X × Y,
          ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p xy *
            normZA D msg i mw.1 mw.2 xy.1 * normZB D i mw.2 xy.2 =
        ∑ w : OtherW X Y k i, ∑ xy : X × Y, (distOtherW D k i).p w * D.p xy := by
      rw [Fintype.sum_prod_type]
      calc ∑ m : Fin (2 ^ m₁), ∑ w : OtherW X Y k i, ∑ xy : X × Y, _
          = ∑ w : OtherW X Y k i, ∑ m : Fin (2 ^ m₁), ∑ xy : X × Y, _ := Finset.sum_comm
        _ = ∑ w : OtherW X Y k i, ∑ xy : X × Y, ∑ m : Fin (2 ^ m₁), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w : OtherW X Y k i, ∑ xy : X × Y, (distOtherW D k i).p w * D.p xy :=
            Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun xy _ =>
              sum_m_jointMWXY_term D msg i w xy
    rw [hsum]
    simp_rw [← Finset.mul_sum, D.sum_one, mul_one]
    exact (distOtherW D k i).sum_one

/-- Right marginal of `jointMWXY D msg i` equals `D`. -/
theorem sndMarginal_jointMWXY {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (D : ProbDist (X × Y)) {k m₁ : Nat}
    (msg : (Fin k → X) → Fin (2 ^ m₁)) (i : Fin k) :
    sndMarginal (jointMWXY D msg i) = D := by
  ext xy
  unfold sndMarginal jointMWXY
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [sum_m_jointMWXY_term D msg i, ← Finset.sum_mul, (distOtherW D k i).sum_one, one_mul]

/-- Alice's completion distribution `condX D msg i m w x` over `Fin k → X` conditioned on
`(M = m, W^{-i} = w, X_i = x)`. -/
noncomputable def condX {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty X]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (m : Fin (2 ^ m₁)) (w : OtherW X Y k i) (x : X) : ProbDist (Fin k → X) :=
  if h : 0 < normZA D msg i m w x then
    { p := fun x' => weightA D msg i m w x x' / normZA D msg i m w x
      nonneg := fun x' => div_nonneg (weightA_nonneg D msg i m w x x') h.le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self h.ne' }
  else
    diracProbDist (fun _ => x)

/-- Bob's completion distribution `condY D i w y` over `Fin k → Y` conditioned on
`(W^{-i} = w, Y_i = y)` (independent of `m` and `x`). -/
noncomputable def condY {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (D : ProbDist (X × Y)) {k : Nat} (i : Fin k) (w : OtherW X Y k i) (y : Y) :
    ProbDist (Fin k → Y) :=
  if h : 0 < normZB D i w y then
    { p := fun y' => weightB D i w y y' / normZB D i w y
      nonneg := fun y' => div_nonneg (weightB_nonneg D i w y y') h.le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self h.ne' }
  else
    diracProbDist (fun _ => y)

/-- Marginal joint distribution of `((M, W^{-i}), X_i)`. -/
noncomputable def margMWX {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) : ProbDist ((Fin (2 ^ m₁) × OtherW X Y k i) × X) where
  p mwx := ∑ y : Y, (jointMWXY D msg i).p (mwx.1, (mwx.2, y))
  nonneg _ := Finset.sum_nonneg fun _ _ => (jointMWXY D msg i).nonneg _
  sum_one := marg_fst_mid_sum_one (jointMWXY D msg i)

/-- Marginal joint distribution of `((M, W^{-i}), Y_i)`. -/
noncomputable def margMWY {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) : ProbDist ((Fin (2 ^ m₁) × OtherW X Y k i) × Y) where
  p mwy := ∑ x : X, (jointMWXY D msg i).p (mwy.1, (x, mwy.2))
  nonneg _ := Finset.sum_nonneg fun _ _ => (jointMWXY D msg i).nonneg _
  sum_one := marg_fst_snd_sum_one (jointMWXY D msg i)

/-- Ideal joint conditional distribution `P_*(i, x, y) = law((M, W^{-i}) | X_i = x, Y_i = y)`. -/
noncomputable def distMWGivenXY {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (x : X) (y : Y) : ProbDist (Fin (2 ^ m₁) × OtherW X Y k i) :=
  condFst (jointMWXY D msg i) (x, y)

/-- Alice's conditional distribution `P_A(i, x) = law((M, W^{-i}) | X_i = x)`. -/
noncomputable def distMWGivenX {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (x : X) : ProbDist (Fin (2 ^ m₁) × OtherW X Y k i) :=
  condFst (margMWX D msg i) x

/-- Bob's conditional distribution `P_B(i, y) = law((M, W^{-i}) | Y_i = y)`. -/
noncomputable def distMWGivenY {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (y : Y) : ProbDist (Fin (2 ^ m₁) × OtherW X Y k i) :=
  condFst (margMWY D msg i) y

/-- Exact reconstruction of `D^k` when sampling `(x, y) ∼ D`, `(m, w) ∼ P_*(i, x, y)`,
`x' ∼ condX`, and `y' ∼ condY`. -/
theorem ideal_completion_reconstructs_prodD {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (g : Fin (2 ^ m₁) → (Fin k → X) → (Fin k → Y) → ℝ) :
    ∑ xy : X × Y, D.p xy *
      expect (distMWGivenXY D msg i xy.1 xy.2) (fun mw =>
        expect (condX D msg i mw.1 mw.2 xy.1) (fun x' =>
          expect (condY D i mw.2 xy.2) (fun y' => g mw.1 x' y'))) =
      ∑ x' : Fin k → X, ∑ y' : Fin k → Y,
        (∏ j : Fin k, D.p (x' j, y' j)) * g (msg x') x' y' := by
  classical
  have hinner : ∀ xy : X × Y,
      D.p xy * expect (distMWGivenXY D msg i xy.1 xy.2) (fun mw =>
        expect (condX D msg i mw.1 mw.2 xy.1) (fun x' =>
          expect (condY D i mw.2 xy.2) (fun y' => g mw.1 x' y'))) =
      ∑ m : Fin (2 ^ m₁), ∑ w : OtherW X Y k i, ∑ x' : Fin k → X, ∑ y' : Fin k → Y,
        ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p xy *
          weightA D msg i m w xy.1 x' * weightB D i w xy.2 y' * g m x' y' := by
    intro xy
    by_cases hD : 0 < D.p xy
    · have hD' : 0 < (sndMarginal (jointMWXY D msg i)).p xy := by
        rw [sndMarginal_jointMWXY]; exact hD
      unfold expect distMWGivenXY
      rw [Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun w _ => ?_
      have hcond : (condFst (jointMWXY D msg i) xy).p (m, w) =
          (jointMWXY D msg i).p ((m, w), xy) / D.p xy := by
        rw [condFst_p_of_pos _ hD', sndMarginal_jointMWXY]
      rw [hcond]
      have hcancel : D.p xy * ((jointMWXY D msg i).p ((m, w), xy) / D.p xy) =
          ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p xy *
            normZA D msg i m w xy.1 * normZB D i w xy.2 := by
        rw [mul_div_cancel₀ _ hD.ne']
        rfl
      rw [← mul_assoc, hcancel]
      by_cases hZA : 0 < normZA D msg i m w xy.1
      · by_cases hZB : 0 < normZB D i w xy.2
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => ?_
          have hcx : (condX D msg i m w xy.1).p x' =
              weightA D msg i m w xy.1 x' / normZA D msg i m w xy.1 := by simp [condX, hZA]
          have hcy : (condY D i w xy.2).p y' =
              weightB D i w xy.2 y' / normZB D i w xy.2 := by simp [condY, hZB]
          rw [hcx, hcy]
          field_simp [hZA.ne', hZB.ne']
        · have hZB0 : normZB D i w xy.2 = 0 :=
            le_antisymm (le_of_not_gt hZB)
              (Finset.sum_nonneg fun y' _ => weightB_nonneg D i w xy.2 y')
          rw [hZB0, mul_zero, zero_mul]
          symm
          refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
          have hw0 : weightB D i w xy.2 y' = 0 := by
            have hle : weightB D i w xy.2 y' ≤ normZB D i w xy.2 :=
              Finset.single_le_sum (fun y'' _ => weightB_nonneg D i w xy.2 y'') (Finset.mem_univ y')
            linarith [weightB_nonneg D i w xy.2 y']
          simp [hw0]
      · have hZA0 : normZA D msg i m w xy.1 = 0 :=
          le_antisymm (le_of_not_gt hZA)
            (Finset.sum_nonneg fun x' _ => weightA_nonneg D msg i m w xy.1 x')
        rw [hZA0, mul_zero, zero_mul, zero_mul]
        symm
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
        have hw0 : weightA D msg i m w xy.1 x' = 0 := by
          have hle : weightA D msg i m w xy.1 x' ≤ normZA D msg i m w xy.1 :=
            Finset.single_le_sum (fun x'' _ => weightA_nonneg D msg i m w xy.1 x'') (Finset.mem_univ x')
          linarith [weightA_nonneg D msg i m w xy.1 x']
        simp [hw0]
    · have hD0 : D.p xy = 0 := le_antisymm (le_of_not_gt hD) (D.nonneg xy)
      simp [hD0]
  simp_rw [hinner]
  -- Swap sums to put `(x', y')` on the outside and sum over `(m, w, xy)`.
  have hswap : ∑ xy : X × Y, ∑ m : Fin (2 ^ m₁), ∑ w : OtherW X Y k i,
        ∑ x' : Fin k → X, ∑ y' : Fin k → Y,
          ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p xy *
            weightA D msg i m w xy.1 x' * weightB D i w xy.2 y' * g m x' y' =
      ∑ x' : Fin k → X, ∑ y' : Fin k → Y, ∑ m : Fin (2 ^ m₁), ∑ xy : X × Y, ∑ w : OtherW X Y k i,
        ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p xy *
          weightA D msg i m w xy.1 x' * weightB D i w xy.2 y' * g m x' y' := by
    let F : X × Y → Fin (2 ^ m₁) → OtherW X Y k i → (Fin k → X) → (Fin k → Y) → ℝ :=
      fun xy m w x' y' => ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p xy *
        weightA D msg i m w xy.1 x' * weightB D i w xy.2 y' * g m x' y'
    change ∑ xy, ∑ m, ∑ w, ∑ x', ∑ y', F xy m w x' y' = ∑ x', ∑ y', ∑ m, ∑ xy, ∑ w, F xy m w x' y'
    calc _ = ∑ xy, ∑ m, ∑ x', ∑ w, ∑ y', F xy m w x' y' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ xy, ∑ x', ∑ m, ∑ w, ∑ y', F xy m w x' y' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x', ∑ xy, ∑ m, ∑ w, ∑ y', F xy m w x' y' := Finset.sum_comm
      _ = ∑ x', ∑ xy, ∑ m, ∑ y', ∑ w, F xy m w x' y' := Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x', ∑ xy, ∑ y', ∑ m, ∑ w, F xy m w x' y' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x', ∑ y', ∑ xy, ∑ m, ∑ w, F xy m w x' y' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_eq_single (msg x')]
  · rw [Finset.sum_eq_single (x' i, y' i)]
    · have hpt : ∀ w : OtherW X Y k i,
          ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p (x' i, y' i) *
            weightA D msg i (msg x') w (x' i) x' * weightB D i w (y' i) y' * g (msg x') x' y' =
          D.p (x' i, y' i) * g (msg x') x' y' *
            ∏ j : OtherIdx k i, (1 / 2 : ℝ) * (factorA D (w j) (x' j.1) * factorB D (w j) (y' j.1)) := by
        intro w; simp only [weightA, weightB, and_self, ↓reduceIte]
        have hpow : (1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i)) = ∏ _j : OtherIdx k i, (1 / 2 : ℝ) := by simp
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hpow]; ring
      simp_rw [hpt, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (j : OtherIdx k i) (u : X ⊕ Y) =>
          (1 / 2 : ℝ) * (factorA D u (x' j.1) * factorB D u (y' j.1)))]
      have hother : ∏ j : OtherIdx k i,
          ∑ u : X ⊕ Y, (1 / 2 : ℝ) * (factorA D u (x' j.1) * factorB D u (y' j.1)) =
          ∏ j : OtherIdx k i, D.p (x' j.1, y' j.1) :=
        Finset.prod_congr rfl fun j _ => sum_half_factorA_mul_factorB D (x' j.1) (y' j.1)
      rw [hother, prod_split_otherIdx i (fun j => D.p (x' j, y' j))]; ring
    · intro xy _ hne
      refine Finset.sum_eq_zero fun w _ => ?_
      have hne' : x' i ≠ xy.1 ∨ y' i ≠ xy.2 := by
        by_contra h; push Not at h; exact hne (Prod.ext h.1.symm h.2.symm)
      rcases hne' with h | h <;> simp [weightA, weightB, h]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro m _ hne; exact Finset.sum_eq_zero fun xy _ => Finset.sum_eq_zero fun w _ => by simp [weightA, hne.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Conditional coordinate distribution `(X_j, Y_j) | W_j = u` used in the Appendix A
direct-sum decomposition over `W = (W_1, …, W_k)`. -/
noncomputable def condPairGivenW {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) (u : X ⊕ Y) : ProbDist (X × Y) :=
  match u with
  | Sum.inl x =>
      let cs := condFst (swapProbDist D) x
      { p := fun xy => if xy.1 = x then cs.p xy.2 else 0
        nonneg := fun xy => by split_ifs; exact cs.nonneg _; exact le_rfl
        sum_one := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · simp [cs.sum_one]
          · intro x' _ hne; exact Finset.sum_eq_zero fun y _ => by simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _)) }
  | Sum.inr y =>
      let cf := condFst D y
      { p := fun xy => if xy.2 = y then cf.p xy.1 else 0
        nonneg := fun xy => by split_ifs; exact cf.nonneg _; exact le_rfl
        sum_one := by
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
          · simp [cf.sum_one]
          · intro y' _ hne; exact Finset.sum_eq_zero fun x _ => by simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _)) }

/-- Exact factorization `factorA * factorB = 2 * (distW D).p u * (condPairGivenW D u).p (a, b)`. -/
theorem factorA_mul_factorB_eq_distW_condPair {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) (u : X ⊕ Y) (a : X) (b : Y) :
    (1 / 2 : ℝ) * (factorA D u a * factorB D u b) =
      (distW D).p u * (condPairGivenW D u).p (a, b) := by
  cases u with
  | inl x =>
      dsimp only [factorA, factorB, distW, condPairGivenW]
      by_cases hax : a = x
      · subst hax
        simp only [↓reduceIte, one_mul]
        by_cases hx : 0 < (fstMarginal D).p a
        · have hx' : 0 < (sndMarginal (swapProbDist D)).p a := by
            have heq : (sndMarginal (swapProbDist D)).p a = (fstMarginal D).p a := rfl
            rwa [heq]
          have hc : (condFst (swapProbDist D) a).p b = D.p (a, b) / (fstMarginal D).p a := by
            simp [condFst, hx']; rfl
          rw [hc]
          field_simp [hx.ne']
        · have hx0 : (fstMarginal D).p a = 0 :=
            le_antisymm (le_of_not_gt hx) ((fstMarginal D).nonneg a)
          have hab0 : D.p (a, b) = 0 := by
            have hle : D.p (a, b) ≤ (fstMarginal D).p a :=
              Finset.single_le_sum (fun b' _ => D.nonneg (a, b')) (Finset.mem_univ b)
            linarith [D.nonneg (a, b)]
          simp [hx0, hab0]
      · simp [hax]
  | inr y =>
      dsimp only [factorA, factorB, distW, condPairGivenW]
      by_cases hby : b = y
      · subst hby
        simp only [↓reduceIte, mul_one]
        by_cases hy : 0 < (sndMarginal D).p b
        · have hc : (condFst D b).p a = D.p (a, b) / (sndMarginal D).p b := by
            simp [condFst, hy]
          rw [hc]
          field_simp [hy.ne']
        · have hy0 : (sndMarginal D).p b = 0 :=
            le_antisymm (le_of_not_gt hy) ((sndMarginal D).nonneg b)
          have hab0 : D.p (a, b) = 0 := by
            have hle : D.p (a, b) ≤ (sndMarginal D).p b :=
              Finset.single_le_sum (fun a' _ => D.nonneg (a', b)) (Finset.mem_univ a)
            linarith [D.nonneg (a, b)]
          simp [hy0, hab0]
      · simp [hby]

/-- Conditional joint distribution of `((M, W^{-i}), Y_i)` given `X_i = x`. -/
noncomputable def condMWYGivenX {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (x : X) : ProbDist ((Fin (2 ^ m₁) × OtherW X Y k i) × Y) :=
  if hx : 0 < (fstMarginal D).p x then
    { p := fun mwy => (jointMWXY D msg i).p (mwy.1, (x, mwy.2)) / (fstMarginal D).p x
      nonneg := fun mwy => div_nonneg ((jointMWXY D msg i).nonneg _) hx.le
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.sum_div]
        rw [Finset.sum_comm]
        have hs : ∑ y : Y, ∑ mw : Fin (2 ^ m₁) × OtherW X Y k i,
            (jointMWXY D msg i).p (mw, (x, y)) = (fstMarginal D).p x := by
          unfold fstMarginal
          exact Finset.sum_congr rfl fun y _ =>
            congrArg (fun P => P.p (x, y)) (sndMarginal_jointMWXY D msg i)
        rw [hs, div_self hx.ne'] }
  else
    let _ := Classical.decEq ((Fin (2 ^ m₁) × OtherW X Y k i) × Y)
    diracProbDist ((⟨0, Nat.two_pow_pos m₁⟩, fun _ => Sum.inl x), Classical.arbitrary Y)

/-- Conditional joint distribution of `((M, W^{-i}), X_i)` given `Y_i = y`. -/
noncomputable def condMWXGivenY {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (y : Y) : ProbDist ((Fin (2 ^ m₁) × OtherW X Y k i) × X) :=
  if hy : 0 < (sndMarginal D).p y then
    { p := fun mwx => (jointMWXY D msg i).p (mwx.1, (mwx.2, y)) / (sndMarginal D).p y
      nonneg := fun mwx => div_nonneg ((jointMWXY D msg i).nonneg _) hy.le
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.sum_div]
        rw [Finset.sum_comm]
        have hs : ∑ x : X, ∑ mw : Fin (2 ^ m₁) × OtherW X Y k i,
            (jointMWXY D msg i).p (mw, (x, y)) = (sndMarginal D).p y := by
          unfold sndMarginal
          exact Finset.sum_congr rfl fun x _ =>
            congrArg (fun P => P.p (x, y)) (sndMarginal_jointMWXY D msg i)
        rw [hs, div_self hy.ne'] }
  else
    let _ := Classical.decEq ((Fin (2 ^ m₁) × OtherW X Y k i) × X)
    diracProbDist ((⟨0, Nat.two_pow_pos m₁⟩, fun _ => Sum.inr y), Classical.arbitrary X)

/-- Pointwise mass formula for `condMWYGivenX` when `(fstMarginal D).p x > 0`. -/
theorem condMWYGivenX_p {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) {x : X} (hx : 0 < (fstMarginal D).p x)
    (mw : Fin (2 ^ m₁) × OtherW X Y k i) (y : Y) :
    (condMWYGivenX D msg i x).p (mw, y) =
      (jointMWXY D msg i).p (mw, (x, y)) / (fstMarginal D).p x := by
  simp [condMWYGivenX, hx]

/-- Pointwise mass formula for `condMWXGivenY` when `(sndMarginal D).p y > 0`. -/
theorem condMWXGivenY_p {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) {y : Y} (hy : 0 < (sndMarginal D).p y)
    (mw : Fin (2 ^ m₁) × OtherW X Y k i) (x : X) :
    (condMWXGivenY D msg i y).p (mw, x) =
      (jointMWXY D msg i).p (mw, (x, y)) / (sndMarginal D).p y := by
  simp [condMWXGivenY, hy]

/-- Public cyclic rotation `((a, b), c) ↦ ((b, c), a)` matching the mutual-information chain rule. -/
noncomputable def rot231 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (J : ProbDist ((α × β) × γ)) : ProbDist ((β × γ) × α) where
  p bca := J.p ((bca.2, bca.1.1), bca.1.2)
  nonneg bca := J.nonneg _
  sum_one := by
    let e : ((β × γ) × α) ≃ ((α × β) × γ) :=
      { toFun := fun bca => ((bca.2, bca.1.1), bca.1.2)
        invFun := fun abc => ((abc.1.2, abc.2), abc.1.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Fintype.sum_equiv e (fun bca => J.p ((bca.2, bca.1.1), bca.1.2)) J.p (fun _ => rfl)]
    exact J.sum_one

/-- Chain rule under first-third independence (`marg13 J = prodProbDist D_A D_C`):
`I((A, B); C) = ∑ a, D_A(a) * I(B; C | A = a)`. -/
theorem mutualInfo2_of_indep_fst {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty (β × γ)] (J : ProbDist ((α × β) × γ))
    (D_A : ProbDist α) (D_C : ProbDist γ)
    (hind : marg13 J = prodProbDist D_A D_C) :
    mutualInfo2 J = ∑ a : α, D_A.p a * mutualInfo2 (condFst (rot231 J) a) := by
  have hchain := mutualInfo2_chainRule J
  rw [hind, mutualInfo2_prodProbDist, zero_add] at hchain
  rw [hchain]
  unfold condMutualInfo2
  have hprob_eq : ∀ (P Q : ProbDist ((β × γ) × α)), (∀ x, P.p x = Q.p x) →
      (∑ a : α, (sndMarginal P).p a * mutualInfo2 (condFst P a)) =
      (∑ a : α, (sndMarginal Q).p a * mutualInfo2 (condFst Q a)) := by
    intro P Q hpq
    have hPQ : P = Q := by ext x; exact hpq x
    rw [hPQ]
  refine (hprob_eq _ (rot231 J) (fun _ => rfl)).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsnd : (sndMarginal (rot231 J)).p a = D_A.p a := by
    have h1 : (fstMarginal (marg13 J)).p a = D_A.p a := by
      rw [hind]; unfold fstMarginal prodProbDist; dsimp only
      rw [← Finset.mul_sum, D_C.sum_one, mul_one]
    rw [← h1]
    unfold sndMarginal fstMarginal marg13 rot231
    dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsnd]

/-- Mutual information is invariant when embedding `Q : ProbDist (M × Y)` onto the slice
`{x} × Y × M` of `CJ : ProbDist ((X × Y) × M)`. -/
theorem mutualInfo2_eq_of_fst_slice {X Y M : Type} [Fintype X] [Fintype Y] [Fintype M]
    (CJ : ProbDist ((X × Y) × M)) (Q : ProbDist (M × Y)) (x : X)
    (hslice : ∀ m y, CJ.p ((x, y), m) = Q.p (m, y))
    (hzero : ∀ x' y m, x' ≠ x → CJ.p ((x', y), m) = 0) :
    mutualInfo2 Q = mutualInfo2 CJ := by
  classical
  have hfst : ∀ x' y, (fstMarginal CJ).p (x', y) = if x' = x then (sndMarginal Q).p y else 0 := by
    intro x' y; unfold fstMarginal sndMarginal; dsimp only
    by_cases hxx : x' = x
    · subst hxx; simp only [↓reduceIte]; exact Finset.sum_congr rfl fun m _ => hslice m y
    · simp only [hxx, ↓reduceIte]; exact Finset.sum_eq_zero fun m _ => hzero x' y m hxx
  have hsnd : ∀ m, (sndMarginal CJ).p m = (fstMarginal Q).p m := by
    intro m; unfold sndMarginal fstMarginal; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · exact Finset.sum_congr rfl fun y _ => hslice m y
    · intro x' _ hne; exact Finset.sum_eq_zero fun y _ => hzero x' y m hne
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  symm; unfold mutualInfo2
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hslice m y, hfst x y, hsnd m]
    simp only [↓reduceIte, mul_comm ((sndMarginal Q).p y)]
  · intro x' _ hne
    exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m _ => by
      rw [hzero x' y m hne, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Mutual information is invariant when embedding `Q : ProbDist (M × X)` onto the slice
`X × {y} × M` of `CJ : ProbDist ((X × Y) × M)`. -/
theorem mutualInfo2_eq_of_snd_slice {X Y M : Type} [Fintype X] [Fintype Y] [Fintype M]
    (CJ : ProbDist ((X × Y) × M)) (Q : ProbDist (M × X)) (y : Y)
    (hslice : ∀ m x, CJ.p ((x, y), m) = Q.p (m, x))
    (hzero : ∀ x y' m, y' ≠ y → CJ.p ((x, y'), m) = 0) :
    mutualInfo2 Q = mutualInfo2 CJ := by
  classical
  have hfst : ∀ x y', (fstMarginal CJ).p (x, y') = if y' = y then (sndMarginal Q).p x else 0 := by
    intro x y'; unfold fstMarginal sndMarginal; dsimp only
    by_cases hyy : y' = y
    · subst hyy; simp only [↓reduceIte]; exact Finset.sum_congr rfl fun m _ => hslice m x
    · simp only [hyy, ↓reduceIte]; exact Finset.sum_eq_zero fun m _ => hzero x y' m hyy
  have hsnd : ∀ m, (sndMarginal CJ).p m = (fstMarginal Q).p m := by
    intro m; unfold sndMarginal fstMarginal; dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
    · exact Finset.sum_congr rfl fun x _ => hslice m x
    · intro y' _ hne; exact Finset.sum_eq_zero fun x _ => hzero x y' m hne
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  symm; unfold mutualInfo2
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hslice m x, hfst x y, hsnd m]
    simp only [↓reduceIte, mul_comm ((sndMarginal Q).p x)]
  · intro y' _ hne
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => by
      rw [hzero x y' m hne, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Pointwise mass identity linking `coordJoint (condPairGivenW (wFull)) K i` with `jointMWXY`
when `wFull` splits into `(u, w)` at coordinate `i`. -/
theorem coordJoint_condPair_p {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁))
    (i : Fin k) (u : X ⊕ Y) (w : OtherW X Y k i)
    (x : X) (y : Y) (m : Fin (2 ^ m₁)) :
    let K : (Fin k → X × Y) → ProbDist (Fin (2 ^ m₁)) :=
      fun xy => diracProbDist (msg (fun j => (xy j).1))
    let wf : Fin k → X ⊕ Y := fun j => if h : j = i then u else w ⟨j, h⟩
    (distW D).p u * (distOtherW D k i).p w *
      (coordJoint (fun j => condPairGivenW D (wf j)) K i).p ((x, y), m) =
      (match u with
       | Sum.inl x₀ => if x = x₀ then (1 / 2 : ℝ) * (jointMWXY D msg i).p ((m, w), (x, y)) else 0
       | Sum.inr y₀ => if y = y₀ then (1 / 2 : ℝ) * (jointMWXY D msg i).p ((m, w), (x, y)) else 0) := by
  classical
  dsimp only
  let wf : Fin k → X ⊕ Y := fun j => if h : j = i then u else w ⟨j, h⟩
  let K : (Fin k → X × Y) → ProbDist (Fin (2 ^ m₁)) :=
    fun xy => diracProbDist (msg (fun j => (xy j).1))
  unfold coordJoint
  dsimp only [K]
  simp_rw [prodSeqProbDist_p_eq_prod]
  let ePair : (Fin k → X × Y) ≃ ((Fin k → X) × (Fin k → Y)) :=
    { toFun := fun xy => (fun j => (xy j).1, fun j => (xy j).2)
      invFun := fun p j => (p.1 j, p.2 j)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have heqPair : ∑ xy : Fin k → X × Y,
      (if xy i = (x, y) then
        (∏ j : Fin k, (condPairGivenW D (wf j)).p (xy j)) *
          (diracProbDist (msg fun j => (xy j).1)).p m
      else 0) =
      ∑ p : (Fin k → X) × (Fin k → Y),
      (if (p.1 i, p.2 i) = (x, y) then
        (∏ j : Fin k, (condPairGivenW D (wf j)).p (p.1 j, p.2 j)) *
          (diracProbDist (msg p.1)).p m
      else 0) :=
    Fintype.sum_equiv ePair _ _ (fun _ => rfl)
  rw [heqPair, Fintype.sum_prod_type, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hfact : ∀ (x' : Fin k → X) (y' : Fin k → Y),
      (distW D).p u * (distOtherW D k i).p w *
      (if (x' i, y' i) = (x, y) then
        (∏ j : Fin k, (condPairGivenW D (wf j)).p (x' j, y' j)) *
          (diracProbDist (msg x')).p m
      else 0) =
      (match u with
       | Sum.inl x₀ =>
           if x = x₀ then
             (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p (x, y) *
               weightA D msg i m w x x' * weightB D i w y y')
           else 0
       | Sum.inr y₀ =>
           if y = y₀ then
             (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) * D.p (x, y) *
               weightA D msg i m w x x' * weightB D i w y y')
           else 0) := by
    intro x' y'
    have hrest : (distOtherW D k i).p w *
        ∏ j : OtherIdx k i, (condPairGivenW D (w j)).p (x' j.1, y' j.1) =
        ((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) *
          (∏ j : OtherIdx k i, factorA D (w j) (x' j.1)) *
          (∏ j : OtherIdx k i, factorB D (w j) (y' j.1)) := by
      unfold distOtherW; dsimp only
      rw [← Finset.prod_mul_distrib]
      have hpow : (1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i)) =
          ∏ _j : OtherIdx k i, (1 / 2 : ℝ) := by simp
      rw [hpow, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ =>
        (factorA_mul_factorB_eq_distW_condPair D (w j) (x' j.1) (y' j.1)).symm
    by_cases hxy : (x' i, y' i) = (x, y)
    · rcases Prod.mk.inj hxy with ⟨hxi, hyi⟩
      by_cases hmx : msg x' = m
      · have hdir : (diracProbDist (msg x')).p m = 1 := by simp [diracProbDist, hmx]
        rw [hdir]
        simp only [mul_one, weightA, weightB, hmx, hxi, hyi, and_self, ↓reduceIte]
        rw [prod_split_otherIdx i (fun j => (condPairGivenW D (wf j)).p (x' j, y' j))]
        have hwf_i : wf i = u := by simp [wf]
        have hwf_o : ∀ j : OtherIdx k i, wf j.1 = w j := fun j => by simp [wf, j.2]
        simp_rw [hwf_i, hwf_o, hxi, hyi]
        have hci := (factorA_mul_factorB_eq_distW_condPair D u x y).symm
        cases u with
        | inl x₀ =>
            dsimp only [factorA, factorB] at hci
            by_cases hxx : x = x₀
            · simp only [hxx, ↓reduceIte, one_mul] at hci ⊢
              calc _ = ((distW D).p (Sum.inl x₀) * (condPairGivenW D (Sum.inl x₀)).p (x₀, y)) *
                    ((distOtherW D k i).p w *
                      ∏ j : OtherIdx k i, (condPairGivenW D (w j)).p (x' j.1, y' j.1)) := by ring
                _ = ((1 / 2 : ℝ) * D.p (x₀, y)) * (((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) *
                      (∏ j : OtherIdx k i, factorA D (w j) (x' j.1)) *
                      (∏ j : OtherIdx k i, factorB D (w j) (y' j.1))) := by rw [hci, hrest]
                _ = _ := by ring
            · simp only [hxx, ↓reduceIte, zero_mul, mul_zero] at hci ⊢
              calc _ = ((distW D).p (Sum.inl x₀) * (condPairGivenW D (Sum.inl x₀)).p (x, y)) *
                    ((distOtherW D k i).p w *
                      ∏ j : OtherIdx k i, (condPairGivenW D (w j)).p (x' j.1, y' j.1)) := by ring
                _ = 0 := by rw [hci, zero_mul]
        | inr y₀ =>
            dsimp only [factorA, factorB] at hci
            by_cases hyy : y = y₀
            · simp only [hyy, ↓reduceIte, mul_one] at hci ⊢
              calc _ = ((distW D).p (Sum.inr y₀) * (condPairGivenW D (Sum.inr y₀)).p (x, y₀)) *
                    ((distOtherW D k i).p w *
                      ∏ j : OtherIdx k i, (condPairGivenW D (w j)).p (x' j.1, y' j.1)) := by ring
                _ = ((1 / 2 : ℝ) * D.p (x, y₀)) * (((1 / 2 : ℝ) ^ (Fintype.card (OtherIdx k i))) *
                      (∏ j : OtherIdx k i, factorA D (w j) (x' j.1)) *
                      (∏ j : OtherIdx k i, factorB D (w j) (y' j.1))) := by rw [hci, hrest]
                _ = _ := by ring
            · simp only [hyy, ↓reduceIte, mul_zero] at hci ⊢
              calc _ = ((distW D).p (Sum.inr y₀) * (condPairGivenW D (Sum.inr y₀)).p (x, y)) *
                    ((distOtherW D k i).p w *
                      ∏ j : OtherIdx k i, (condPairGivenW D (w j)).p (x' j.1, y' j.1)) := by ring
                _ = 0 := by rw [hci, zero_mul]
      · have hdir : (diracProbDist (msg x')).p m = 0 := by simp [diracProbDist, Ne.symm hmx]
        cases u <;> simp [hxy, hdir, weightA, hmx]
    · have hne : x' i ≠ x ∨ y' i ≠ y := by
        by_contra h; push Not at h; exact hxy (Prod.ext h.1 h.2)
      cases u <;> (rcases hne with hne | hne <;> simp [hxy, weightA, weightB, hne])
  simp_rw [hfact]
  cases u with
  | inl x₀ =>
      by_cases hxx : x = x₀
      · simp only [hxx, ↓reduceIte]
        unfold jointMWXY normZA normZB; dsimp only
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      · simp [hxx]
  | inr y₀ =>
      by_cases hyy : y = y₀
      · simp only [hyy, ↓reduceIte]
        unfold jointMWXY normZA normZB; dsimp only
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      · simp [hyy]

/-- Exact Appendix A `MW^{-i}` mutual-information chain (BLP15 Appendix A, p. 12):
`∑ i : Fin k, (∑ x, P_X(x) I(M W^{-i}; Y_i | X_i = x) + ∑ y, P_Y(y) I(M W^{-i}; X_i | Y_i = y)) ≤ 2 m₁`. -/
theorem appendixA_mw_info_chain {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} (msg : (Fin k → X) → Fin (2 ^ m₁)) :
    ∑ i : Fin k,
      (∑ x : X, (fstMarginal D).p x * mutualInfo2 (condMWYGivenX D msg i x) +
       ∑ y : Y, (sndMarginal D).p y * mutualInfo2 (condMWXGivenY D msg i y)) ≤
      2 * (m₁ : ℝ) := by
  classical
  let K : (Fin k → X × Y) → ProbDist (Fin (2 ^ m₁)) :=
    fun xy => diracProbDist (msg (fun j => (xy j).1))
  let WFull := Fin k → X ⊕ Y
  let distWFull : ProbDist WFull := prodSeqProbDist (X ⊕ Y) k (fun _ => distW D)
  have hfixedW : ∀ wFull : WFull,
      ∑ i : Fin k, mutualInfo2 (coordJoint (fun j => condPairGivenW D (wFull j)) K i) ≤ (m₁ : ℝ) := by
    intro wFull
    calc ∑ i : Fin k, mutualInfo2 (coordJoint (fun j => condPairGivenW D (wFull j)) K i)
        ≤ mutualInfo2 (jointProbDist (prodSeqProbDist (X × Y) k (fun j => condPairGivenW D (wFull j))) K) :=
          mutualInfo2_prodSeq_ge_sum k (fun j => condPairGivenW D (wFull j)) K
      _ ≤ (m₁ : ℝ) := mutualInfo2_le_bits m₁ _
  have havgW : ∑ i : Fin k, ∑ wFull : WFull, distWFull.p wFull *
      mutualInfo2 (coordJoint (fun j => condPairGivenW D (wFull j)) K i) ≤ (m₁ : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ wFull : WFull, ∑ i : Fin k, distWFull.p wFull *
            mutualInfo2 (coordJoint (fun j => condPairGivenW D (wFull j)) K i)
        = ∑ wFull : WFull, distWFull.p wFull *
            ∑ i : Fin k, mutualInfo2 (coordJoint (fun j => condPairGivenW D (wFull j)) K i) :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ wFull : WFull, distWFull.p wFull * (m₁ : ℝ) :=
          Finset.sum_le_sum fun wFull _ => mul_le_mul_of_nonneg_left (hfixedW wFull) (distWFull.nonneg wFull)
      _ = (m₁ : ℝ) := by rw [← Finset.sum_mul, distWFull.sum_one, one_mul]
  have hcoord_eq : ∀ i : Fin k,
      (1 / 2 : ℝ) * (∑ x : X, (fstMarginal D).p x * mutualInfo2 (condMWYGivenX D msg i x) +
                     ∑ y : Y, (sndMarginal D).p y * mutualInfo2 (condMWXGivenY D msg i y)) =
      ∑ wFull : WFull, distWFull.p wFull *
        mutualInfo2 (coordJoint (fun j => condPairGivenW D (wFull j)) K i) := by
    intro i
    let splitE : WFull ≃ (X ⊕ Y) × OtherW X Y k i :=
      { toFun := fun wf => (wf i, fun j => wf j.1)
        invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
        left_inv := fun wf => by funext j; by_cases h : j = i <;> simp [h]
        right_inv := fun ⟨u, w⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
    have hdistSplit : ∀ wf : WFull,
        distWFull.p wf = (distW D).p (wf i) * (distOtherW D k i).p (fun j => wf j.1) := fun wf => by
      dsimp only [distWFull, distOtherW]
      rw [prodSeqProbDist_p_eq_prod]
      exact prod_split_otherIdx i (fun j => (distW D).p (wf j))
    rw [Fintype.sum_equiv splitE
      (fun wf => distWFull.p wf * mutualInfo2 (coordJoint (fun j => condPairGivenW D (wf j)) K i))
      (fun p => (distW D).p p.1 * (distOtherW D k i).p p.2 *
        mutualInfo2 (coordJoint (fun j => condPairGivenW D (splitE.symm p j)) K i))
      (fun wf => by rw [hdistSplit wf, splitE.symm_apply_apply wf]; rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hXbranch : ∀ x : X, (fstMarginal D).p x * mutualInfo2 (condMWYGivenX D msg i x) =
        (fstMarginal D).p x * ∑ w : OtherW X Y k i, (distOtherW D k i).p w *
          mutualInfo2 (coordJoint (fun j => condPairGivenW D (splitE.symm (Sum.inl x, w) j)) K i) := by
      intro x
      by_cases hx : 0 < (fstMarginal D).p x
      · congr 1
        let J : ProbDist ((OtherW X Y k i × Fin (2 ^ m₁)) × Y) :=
          mapProbDist (fun q => ((q.1.2, q.1.1), q.2)) (condMWYGivenX D msg i x)
        have hJ_p : ∀ w m y, J.p ((w, m), y) = (jointMWXY D msg i).p ((m, w), (x, y)) / (fstMarginal D).p x := by
          intro w m y; unfold J mapProbDist; dsimp only
          rw [Finset.sum_eq_single ((m, w), y)]
          · simp [condMWYGivenX_p D msg i hx]
          · intro q _ hne
            have hne' : ((q.1.2, q.1.1), q.2) ≠ ((w, m), y) := fun h => by
              simp only [Prod.mk.injEq] at h
              exact hne (Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
            simp [hne']
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        have hswapMI : mutualInfo2 (condMWYGivenX D msg i x) = mutualInfo2 J :=
          (mutualInfo2_mapProbDist_equiv (Equiv.prodComm _ _) (condMWYGivenX D msg i x)).symm
        have hmarg13 : marg13 J = prodProbDist (distOtherW D k i) (condFst (swapProbDist D) x) := by
          ext ⟨w, y⟩; unfold marg13 prodProbDist; dsimp only
          simp_rw [hJ_p, ← Finset.sum_div]
          have hsum_m : ∑ m : Fin (2 ^ m₁), (jointMWXY D msg i).p ((m, w), (x, y)) =
              (distOtherW D k i).p w * D.p (x, y) := sum_m_jointMWXY_term D msg i w (x, y)
          rw [hsum_m]
          have hx' : 0 < (sndMarginal (swapProbDist D)).p x := hx
          have hc : (condFst (swapProbDist D) x).p y = D.p (x, y) / (fstMarginal D).p x := by
            simp [condFst, hx']; rfl
          rw [hc]; ring
        rw [hswapMI, mutualInfo2_of_indep_fst J (distOtherW D k i) (condFst (swapProbDist D) x) hmarg13]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : 0 < (distOtherW D k i).p w
        · congr 1
          let CJ := coordJoint (fun j => condPairGivenW D (splitE.symm (Sum.inl x, w) j)) K i
          let Q := condFst (rot231 J) w
          have hrot_snd : (sndMarginal (rot231 J)).p w = (distOtherW D k i).p w := by
            have h1 : (fstMarginal (marg13 J)).p w = (distOtherW D k i).p w := by
              rw [hmarg13]; unfold fstMarginal prodProbDist; dsimp only
              rw [← Finset.mul_sum, (condFst (swapProbDist D) x).sum_one, mul_one]
            rw [← h1]; unfold sndMarginal fstMarginal marg13 rot231; dsimp only
            rw [Fintype.sum_prod_type, Finset.sum_comm]
          have hw' : 0 < (sndMarginal (rot231 J)).p w := hrot_snd.symm ▸ hw
          have hCJ_p : ∀ m y, CJ.p ((x, y), m) = Q.p (m, y) := by
            intro m y
            have hQ : Q.p (m, y) = (jointMWXY D msg i).p ((m, w), (x, y)) /
                ((fstMarginal D).p x * (distOtherW D k i).p w) := by
              rw [condFst_p_of_pos _ hw', hrot_snd]
              change J.p ((w, m), y) / (distOtherW D k i).p w = _
              rw [hJ_p w m y, div_div]
            rw [hQ]
            have hc := coordJoint_condPair_p D msg i (Sum.inl x) w x y m
            dsimp only [distW] at hc
            simp only [↓reduceIte] at hc
            change (1 / 2 : ℝ) * (fstMarginal D).p x * (distOtherW D k i).p w * CJ.p ((x, y), m) =
              (1 / 2 : ℝ) * (jointMWXY D msg i).p ((m, w), (x, y)) at hc
            rw [eq_div_iff (mul_pos hx hw).ne']
            linarith
          have hCJ_zero : ∀ x' y m, x' ≠ x → CJ.p ((x', y), m) = 0 := by
            intro x' y m hne
            have hc := coordJoint_condPair_p D msg i (Sum.inl x) w x' y m
            dsimp only [distW] at hc
            simp only [hne, ↓reduceIte] at hc
            have hpos : (1 / 2 : ℝ) * (fstMarginal D).p x * (distOtherW D k i).p w ≠ 0 := by positivity
            exact (mul_eq_zero.mp hc).resolve_left hpos
          exact (mutualInfo2_eq_of_fst_slice CJ Q x hCJ_p hCJ_zero)
        · have hw0 : (distOtherW D k i).p w = 0 :=
            le_antisymm (le_of_not_gt hw) ((distOtherW D k i).nonneg w)
          simp [hw0]
      · have hx0 : (fstMarginal D).p x = 0 := le_antisymm (le_of_not_gt hx) ((fstMarginal D).nonneg x)
        simp [hx0]
    have hYbranch : ∀ y : Y, (sndMarginal D).p y * mutualInfo2 (condMWXGivenY D msg i y) =
        (sndMarginal D).p y * ∑ w : OtherW X Y k i, (distOtherW D k i).p w *
          mutualInfo2 (coordJoint (fun j => condPairGivenW D (splitE.symm (Sum.inr y, w) j)) K i) := by
      intro y
      by_cases hy : 0 < (sndMarginal D).p y
      · congr 1
        let J : ProbDist ((OtherW X Y k i × Fin (2 ^ m₁)) × X) :=
          mapProbDist (fun q => ((q.1.2, q.1.1), q.2)) (condMWXGivenY D msg i y)
        have hJ_p : ∀ w m x, J.p ((w, m), x) = (jointMWXY D msg i).p ((m, w), (x, y)) / (sndMarginal D).p y := by
          intro w m x; unfold J mapProbDist; dsimp only
          rw [Finset.sum_eq_single ((m, w), x)]
          · simp [condMWXGivenY_p D msg i hy]
          · intro q _ hne
            have hne' : ((q.1.2, q.1.1), q.2) ≠ ((w, m), x) := fun h => by
              simp only [Prod.mk.injEq] at h
              exact hne (Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
            simp [hne']
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        have hswapMI : mutualInfo2 (condMWXGivenY D msg i y) = mutualInfo2 J :=
          (mutualInfo2_mapProbDist_equiv (Equiv.prodComm _ _) (condMWXGivenY D msg i y)).symm
        have hmarg13 : marg13 J = prodProbDist (distOtherW D k i) (condFst D y) := by
          ext ⟨w, x⟩; unfold marg13 prodProbDist; dsimp only
          simp_rw [hJ_p, ← Finset.sum_div]
          have hsum_m : ∑ m : Fin (2 ^ m₁), (jointMWXY D msg i).p ((m, w), (x, y)) =
              (distOtherW D k i).p w * D.p (x, y) := sum_m_jointMWXY_term D msg i w (x, y)
          rw [hsum_m]
          have hc : (condFst D y).p x = D.p (x, y) / (sndMarginal D).p y := by simp [condFst, hy]
          rw [hc]; ring
        rw [hswapMI, mutualInfo2_of_indep_fst J (distOtherW D k i) (condFst D y) hmarg13]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : 0 < (distOtherW D k i).p w
        · congr 1
          let CJ := coordJoint (fun j => condPairGivenW D (splitE.symm (Sum.inr y, w) j)) K i
          let Q := condFst (rot231 J) w
          have hrot_snd : (sndMarginal (rot231 J)).p w = (distOtherW D k i).p w := by
            have h1 : (fstMarginal (marg13 J)).p w = (distOtherW D k i).p w := by
              rw [hmarg13]; unfold fstMarginal prodProbDist; dsimp only
              rw [← Finset.mul_sum, (condFst D y).sum_one, mul_one]
            rw [← h1]; unfold sndMarginal fstMarginal marg13 rot231; dsimp only
            rw [Fintype.sum_prod_type, Finset.sum_comm]
          have hw' : 0 < (sndMarginal (rot231 J)).p w := hrot_snd.symm ▸ hw
          have hCJ_p : ∀ m x, CJ.p ((x, y), m) = Q.p (m, x) := by
            intro m x
            have hQ : Q.p (m, x) = (jointMWXY D msg i).p ((m, w), (x, y)) /
                ((sndMarginal D).p y * (distOtherW D k i).p w) := by
              rw [condFst_p_of_pos _ hw', hrot_snd]
              change J.p ((w, m), x) / (distOtherW D k i).p w = _
              rw [hJ_p w m x, div_div]
            rw [hQ]
            have hc := coordJoint_condPair_p D msg i (Sum.inr y) w x y m
            dsimp only [distW] at hc
            simp only [↓reduceIte] at hc
            change (1 / 2 : ℝ) * (sndMarginal D).p y * (distOtherW D k i).p w * CJ.p ((x, y), m) =
              (1 / 2 : ℝ) * (jointMWXY D msg i).p ((m, w), (x, y)) at hc
            rw [eq_div_iff (mul_pos hy hw).ne']
            linarith
          have hCJ_zero : ∀ x y' m, y' ≠ y → CJ.p ((x, y'), m) = 0 := by
            intro x y' m hne
            have hc := coordJoint_condPair_p D msg i (Sum.inr y) w x y' m
            dsimp only [distW] at hc
            simp only [hne, ↓reduceIte] at hc
            have hpos : (1 / 2 : ℝ) * (sndMarginal D).p y * (distOtherW D k i).p w ≠ 0 := by positivity
            exact (mul_eq_zero.mp hc).resolve_left hpos
          exact (mutualInfo2_eq_of_snd_slice CJ Q y hCJ_p hCJ_zero)
        · have hw0 : (distOtherW D k i).p w = 0 :=
            le_antisymm (le_of_not_gt hw) ((distOtherW D k i).nonneg w)
          simp [hw0]
      · have hy0 : (sndMarginal D).p y = 0 := le_antisymm (le_of_not_gt hy) ((sndMarginal D).nonneg y)
        simp [hy0]
    simp_rw [hXbranch, hYbranch]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by dsimp only [distW]; ring
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by dsimp only [distW]; ring
  have hhalf : (1 / 2 : ℝ) * ∑ i : Fin k,
      (∑ x : X, (fstMarginal D).p x * mutualInfo2 (condMWYGivenX D msg i x) +
       ∑ y : Y, (sndMarginal D).p y * mutualInfo2 (condMWXGivenY D msg i y)) ≤ (m₁ : ℝ) := by
    rw [Finset.mul_sum]
    simp_rw [hcoord_eq]
    exact havgW
  linarith

/-- Expected sum of total-variation distances `2 * (ε_X + ε_Y)` over `i ∼ Fin k` and `(x, y) ∼ D`
is at most `√(8 ln 2 · m₁ / k)`. -/
theorem appendixA_expected_tv_le_sqrt {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (D : ProbDist (X × Y)) {k m₁ : Nat} [NeZero k] (msg : (Fin k → X) → Fin (2 ^ m₁)) :
    ∑ i : Fin k, (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy *
      (2 * (tvDist (distMWGivenX D msg i xy.1).p (distMWGivenXY D msg i xy.1 xy.2).p +
            tvDist (distMWGivenY D msg i xy.2).p (distMWGivenXY D msg i xy.1 xy.2).p)) ≤
      Real.sqrt (8 * Real.log 2 * (m₁ : ℝ) / (k : ℝ)) := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hXpin : ∀ i : Fin k,
      ∑ xy : X × Y, D.p xy *
        tvDist (distMWGivenX D msg i xy.1).p (distMWGivenXY D msg i xy.1 xy.2).p ^ 2 ≤
      (Real.log 2 / 2) * ∑ x : X, (fstMarginal D).p x * mutualInfo2 (condMWYGivenX D msg i x) := by
    intro i
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : 0 < (fstMarginal D).p x
    · have hpin := proposition11_pinsker_cond_tv_sq_le (condMWYGivenX D msg i x)
      have hmsnd : (sndMarginal (margMWX D msg i)).p x = (fstMarginal D).p x := by
        unfold sndMarginal margMWX fstMarginal; dsimp only
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ =>
          congrArg (fun P => P.p (x, y)) (sndMarginal_jointMWXY D msg i)
      have hfst : fstMarginal (condMWYGivenX D msg i x) = distMWGivenX D msg i x := by
        ext mw; unfold fstMarginal distMWGivenX; dsimp only
        have hx' : 0 < (sndMarginal (margMWX D msg i)).p x := hmsnd.symm ▸ hx
        rw [condFst_p_of_pos _ hx', hmsnd]
        unfold margMWX; dsimp only
        simp_rw [condMWYGivenX_p D msg i hx, ← Finset.sum_div]
      have hsnd : ∀ y, (sndMarginal (condMWYGivenX D msg i x)).p y = D.p (x, y) / (fstMarginal D).p x := fun y => by
        unfold sndMarginal; dsimp only
        simp_rw [condMWYGivenX_p D msg i hx, ← Finset.sum_div]
        have hm : ∑ mw : Fin (2 ^ m₁) × OtherW X Y k i, (jointMWXY D msg i).p (mw, (x, y)) = D.p (x, y) :=
          congrArg (fun P => P.p (x, y)) (sndMarginal_jointMWXY D msg i)
        rw [hm]
      have hcond : ∀ y, 0 < D.p (x, y) → condFst (condMWYGivenX D msg i x) y = distMWGivenXY D msg i x y := by
        intro y hxy; ext mw
        have hy' : 0 < (sndMarginal (condMWYGivenX D msg i x)).p y := by rw [hsnd y]; exact div_pos hxy hx
        have hxy' : 0 < (sndMarginal (jointMWXY D msg i)).p (x, y) := by rw [sndMarginal_jointMWXY]; exact hxy
        unfold distMWGivenXY
        rw [condFst_p_of_pos _ hy', condFst_p_of_pos _ hxy', hsnd y, sndMarginal_jointMWXY, condMWYGivenX_p D msg i hx]
        field_simp [hx.ne', hxy.ne']
      have hmul := mul_le_mul_of_nonneg_left hpin hx.le
      have hL : (fstMarginal D).p x * ∑ y : Y, (sndMarginal (condMWYGivenX D msg i x)).p y *
            tvDist (condFst (condMWYGivenX D msg i x) y).p (fstMarginal (condMWYGivenX D msg i x)).p ^ 2 =
          ∑ y : Y, D.p (x, y) * tvDist (distMWGivenX D msg i x).p (distMWGivenXY D msg i x y).p ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : 0 < D.p (x, y)
        · rw [hsnd y, hfst, hcond y hxy, tvDist_comm]
          field_simp [hx.ne']
        · have hxy0 : D.p (x, y) = 0 := le_antisymm (le_of_not_gt hxy) (D.nonneg (x, y))
          simp [hsnd y, hxy0]
      linarith
    · have hx0 : (fstMarginal D).p x = 0 := le_antisymm (le_of_not_gt hx) ((fstMarginal D).nonneg x)
      rw [hx0, zero_mul, mul_zero]
      have hz : ∑ y : Y, D.p (x, y) * tvDist (distMWGivenX D msg i x).p (distMWGivenXY D msg i x y).p ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        have hle : D.p (x, y) ≤ (fstMarginal D).p x :=
          Finset.single_le_sum (fun b' _ => D.nonneg (x, b')) (Finset.mem_univ y)
        have h0 : D.p (x, y) = 0 := le_antisymm (by linarith) (D.nonneg (x, y))
        simp [h0]
      linarith
  have hYpin : ∀ i : Fin k,
      ∑ xy : X × Y, D.p xy *
        tvDist (distMWGivenY D msg i xy.2).p (distMWGivenXY D msg i xy.1 xy.2).p ^ 2 ≤
      (Real.log 2 / 2) * ∑ y : Y, (sndMarginal D).p y * mutualInfo2 (condMWXGivenY D msg i y) := by
    intro i
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : 0 < (sndMarginal D).p y
    · have hpin := proposition11_pinsker_cond_tv_sq_le (condMWXGivenY D msg i y)
      have hmsnd : (sndMarginal (margMWY D msg i)).p y = (sndMarginal D).p y := by
        unfold sndMarginal margMWY; dsimp only
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ =>
          congrArg (fun P => P.p (x, y)) (sndMarginal_jointMWXY D msg i)
      have hfst : fstMarginal (condMWXGivenY D msg i y) = distMWGivenY D msg i y := by
        ext mw; unfold fstMarginal distMWGivenY; dsimp only
        have hy' : 0 < (sndMarginal (margMWY D msg i)).p y := hmsnd.symm ▸ hy
        rw [condFst_p_of_pos _ hy', hmsnd]
        unfold margMWY; dsimp only
        simp_rw [condMWXGivenY_p D msg i hy, ← Finset.sum_div]
      have hsnd : ∀ x, (sndMarginal (condMWXGivenY D msg i y)).p x =
          D.p (x, y) / (sndMarginal D).p y := fun x => by
        change (∑ mw : Fin (2 ^ m₁) × OtherW X Y k i, (condMWXGivenY D msg i y).p (mw, x)) = _
        simp_rw [condMWXGivenY_p D msg i hy]
        rw [← Finset.sum_div]
        have hm : ∑ mw : Fin (2 ^ m₁) × OtherW X Y k i, (jointMWXY D msg i).p (mw, (x, y)) =
            D.p (x, y) := congrArg (fun P => P.p (x, y)) (sndMarginal_jointMWXY D msg i)
        rw [hm]
      have hcond : ∀ x, 0 < D.p (x, y) → condFst (condMWXGivenY D msg i y) x = distMWGivenXY D msg i x y := by
        intro x hxy; ext mw
        have hx' : 0 < (sndMarginal (condMWXGivenY D msg i y)).p x := by rw [hsnd x]; exact div_pos hxy hy
        have hxy' : 0 < (sndMarginal (jointMWXY D msg i)).p (x, y) := by rw [sndMarginal_jointMWXY]; exact hxy
        unfold distMWGivenXY
        rw [condFst_p_of_pos _ hx', condFst_p_of_pos _ hxy', hsnd x, sndMarginal_jointMWXY, condMWXGivenY_p D msg i hy]
        field_simp [hy.ne', hxy.ne']
      have hmul := mul_le_mul_of_nonneg_left hpin hy.le
      have hL : (sndMarginal D).p y * ∑ x : X, (sndMarginal (condMWXGivenY D msg i y)).p x *
            tvDist (condFst (condMWXGivenY D msg i y) x).p (fstMarginal (condMWXGivenY D msg i y)).p ^ 2 =
          ∑ x : X, D.p (x, y) * tvDist (distMWGivenY D msg i y).p (distMWGivenXY D msg i x y).p ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxy : 0 < D.p (x, y)
        · rw [hsnd x, hfst, hcond x hxy, tvDist_comm]
          field_simp [hy.ne']
        · have hxy0 : D.p (x, y) = 0 := le_antisymm (le_of_not_gt hxy) (D.nonneg (x, y))
          simp [hsnd x, hxy0]
      linarith
    · have hy0 : (sndMarginal D).p y = 0 := le_antisymm (le_of_not_gt hy) ((sndMarginal D).nonneg y)
      rw [hy0, zero_mul, mul_zero]
      have hz : ∑ x : X, D.p (x, y) * tvDist (distMWGivenY D msg i y).p (distMWGivenXY D msg i x y).p ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hle : D.p (x, y) ≤ (sndMarginal D).p y :=
          Finset.single_le_sum (fun a' _ => D.nonneg (a', y)) (Finset.mem_univ x)
        have h0 : D.p (x, y) = 0 := le_antisymm (by linarith) (D.nonneg (x, y))
        simp [h0]
      linarith
  let w : Fin k × (X × Y) → ℝ := fun p => (k : ℝ)⁻¹ * D.p p.2
  let a : Fin k × (X × Y) → ℝ := fun p =>
    2 * (tvDist (distMWGivenX D msg p.1 p.2.1).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p +
         tvDist (distMWGivenY D msg p.1 p.2.2).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p)
  have hjen := weighted_sq_le Finset.univ w a
    (fun p _ => mul_nonneg (inv_nonneg.mpr hkpos.le) (D.nonneg p.2))
    (sum_unif_mul_probDist D)
  have hL_eq : ∑ p : Fin k × (X × Y), w p * a p =
      ∑ i : Fin k, (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy *
        (2 * (tvDist (distMWGivenX D msg i xy.1).p (distMWGivenXY D msg i xy.1 xy.2).p +
              tvDist (distMWGivenY D msg i xy.2).p (distMWGivenXY D msg i xy.1 xy.2).p)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => by dsimp only [w, a]; ring
  have hsq_bound : ∑ p : Fin k × (X × Y), w p * a p ^ 2 ≤
      8 * Real.log 2 * (m₁ : ℝ) / (k : ℝ) := by
    have hpt : ∀ p : Fin k × (X × Y), w p * a p ^ 2 ≤
        8 * (k : ℝ)⁻¹ * (D.p p.2 *
          (tvDist (distMWGivenX D msg p.1 p.2.1).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p ^ 2 +
           tvDist (distMWGivenY D msg p.1 p.2.2).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p ^ 2)) := by
      intro p; dsimp only [w, a]
      have hsq : (2 * (tvDist (distMWGivenX D msg p.1 p.2.1).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p +
          tvDist (distMWGivenY D msg p.1 p.2.2).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p)) ^ 2 ≤
          8 * (tvDist (distMWGivenX D msg p.1 p.2.1).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p ^ 2 +
               tvDist (distMWGivenY D msg p.1 p.2.2).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p ^ 2) := by
        nlinarith [sq_nonneg (tvDist (distMWGivenX D msg p.1 p.2.1).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p -
                              tvDist (distMWGivenY D msg p.1 p.2.2).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p)]
      have hnn : 0 ≤ (k : ℝ)⁻¹ * D.p p.2 := mul_nonneg (inv_nonneg.mpr hkpos.le) (D.nonneg p.2)
      calc (k : ℝ)⁻¹ * D.p p.2 * _ ≤ (k : ℝ)⁻¹ * D.p p.2 * (8 * _) := mul_le_mul_of_nonneg_left hsq hnn
        _ = _ := by ring
    calc ∑ p : Fin k × (X × Y), w p * a p ^ 2
        ≤ ∑ p : Fin k × (X × Y), 8 * (k : ℝ)⁻¹ * (D.p p.2 *
            (tvDist (distMWGivenX D msg p.1 p.2.1).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p ^ 2 +
             tvDist (distMWGivenY D msg p.1 p.2.2).p (distMWGivenXY D msg p.1 p.2.1 p.2.2).p ^ 2)) :=
          Finset.sum_le_sum fun p _ => hpt p
      _ = 8 * (k : ℝ)⁻¹ * ∑ i : Fin k,
            (∑ xy : X × Y, D.p xy * tvDist (distMWGivenX D msg i xy.1).p (distMWGivenXY D msg i xy.1 xy.2).p ^ 2 +
             ∑ xy : X × Y, D.p xy * tvDist (distMWGivenY D msg i xy.2).p (distMWGivenXY D msg i xy.1 xy.2).p ^ 2) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xy _ => by ring
      _ ≤ 8 * (k : ℝ)⁻¹ * ∑ i : Fin k,
            ((Real.log 2 / 2) * ∑ x : X, (fstMarginal D).p x * mutualInfo2 (condMWYGivenX D msg i x) +
             (Real.log 2 / 2) * ∑ y : Y, (sndMarginal D).p y * mutualInfo2 (condMWXGivenY D msg i y)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun i _ => add_le_add (hXpin i) (hYpin i)
      _ = 8 * (k : ℝ)⁻¹ * ((Real.log 2 / 2) * ∑ i : Fin k,
            (∑ x : X, (fstMarginal D).p x * mutualInfo2 (condMWYGivenX D msg i x) +
             ∑ y : Y, (sndMarginal D).p y * mutualInfo2 (condMWXGivenY D msg i y))) := by
          congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 8 * (k : ℝ)⁻¹ * ((Real.log 2 / 2) * (2 * (m₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (appendixA_mw_info_chain D msg) (by positivity)) (by positivity)
      _ = 8 * Real.log 2 * (m₁ : ℝ) / (k : ℝ) := by field_simp [hkpos.ne']
  rw [hL_eq] at hjen
  have hle : (∑ i : Fin k, (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy *
      (2 * (tvDist (distMWGivenX D msg i xy.1).p (distMWGivenXY D msg i xy.1 xy.2).p +
            tvDist (distMWGivenY D msg i xy.2).p (distMWGivenXY D msg i xy.1 xy.2).p))) ^ 2 ≤
      8 * Real.log 2 * (m₁ : ℝ) / (k : ℝ) := le_trans hjen hsq_bound
  have hnn : 0 ≤ ∑ i : Fin k, (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy *
      (2 * (tvDist (distMWGivenX D msg i xy.1).p (distMWGivenXY D msg i xy.1 xy.2).p +
            tvDist (distMWGivenY D msg i xy.2).p (distMWGivenXY D msg i xy.1 xy.2).p)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr hkpos.le)
      (Finset.sum_nonneg fun xy _ => mul_nonneg (D.nonneg xy)
        (by linarith [tvDist_nonneg (distMWGivenX D msg i xy.1).p (distMWGivenXY D msg i xy.1 xy.2).p,
                      tvDist_nonneg (distMWGivenY D msg i xy.2).p (distMWGivenXY D msg i xy.1 xy.2).p]))
  calc _ = Real.sqrt (_ ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (8 * Real.log 2 * (m₁ : ℝ) / (k : ℝ)) := Real.sqrt_le_sqrt hle

/-- Splice a family `fam : M → RoundCommProtocol X' Y' Bool s ms` (with `ms ≠ []` and last message
length `≥ 1`) using Alice's simulated index `mA : X → M`, Bob's simulated index `mB : Y → M`, and
deterministic completions `gA : X → X'`, `gB : Y → Y'`. On the last message (`≥ 1` bit), the final
speaker sends the Boolean output bit directly so the resulting leaf does not depend on `M`. -/
def spliceProtocol {X Y X' Y' M : Type} :
    {s : Speaker} → (ms : List Nat) → (hne : ms ≠ []) → (hlast : 1 ≤ ms.getLast hne) →
    (M → RoundCommProtocol X' Y' Bool s ms) →
    (X → M) → (Y → M) → (X → X') → (Y → Y') →
    RoundCommProtocol X Y Bool s ms
  | .alice, [m], _, hlast, fam, mA, _, gA, _ =>
      .aliceSend m []
        (fun x =>
          let b : Bool := match fam (mA x) with
            | .aliceSend _ _ msg cont => oneMsgAliceOut cont (msg (gA x))
          ⟨if b then 1 else 0, by
            have h2 : 2 ≤ 2 ^ m := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
              (Nat.pow_le_pow_right (by decide) hlast)
            split_ifs <;> omega⟩)
        (fun v => .leaf .bob (v.val == 1))
  | .bob, [m], _, hlast, fam, _, mB, _, gB =>
      .bobSend m []
        (fun y =>
          let b : Bool := match fam (mB y) with
            | .bobSend _ _ msg cont =>
                match cont (msg (gB y)) with
                | .leaf _ out => out
          ⟨if b then 1 else 0, by
            have h2 : 2 ≤ 2 ^ m := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
              (Nat.pow_le_pow_right (by decide) hlast)
            split_ifs <;> omega⟩)
        (fun v => .leaf .alice (v.val == 1))
  | .alice, m :: m' :: rest, _, hlast, fam, mA, mB, gA, gB =>
      .aliceSend m (m' :: rest)
        (fun x => match fam (mA x) with | .aliceSend _ _ msg _ => msg (gA x))
        (fun b => spliceProtocol (m' :: rest) (List.cons_ne_nil _ _) hlast
          (fun idx => match fam idx with | .aliceSend _ _ _ cont => cont b)
          mA mB gA gB)
  | .bob, m :: m' :: rest, _, hlast, fam, mA, mB, gA, gB =>
      .bobSend m (m' :: rest)
        (fun y => match fam (mB y) with | .bobSend _ _ msg _ => msg (gB y))
        (fun b => spliceProtocol (m' :: rest) (List.cons_ne_nil _ _) hlast
          (fun idx => match fam idx with | .bobSend _ _ _ cont => cont b)
          mA mB gA gB)

/-- Whenever Alice and Bob agree on the simulated index (`mA x = mB y`), `spliceProtocol` evaluates
identically to `(fam (mA x)).eval (gA x) (gB y)`. -/
theorem spliceProtocol_eval_eq {X Y X' Y' M : Type} {s : Speaker}
    (ms : List Nat) (hne : ms ≠ []) (hlast : 1 ≤ ms.getLast hne)
    (fam : M → RoundCommProtocol X' Y' Bool s ms)
    (mA : X → M) (mB : Y → M) (gA : X → X') (gB : Y → Y')
    (x : X) (y : Y) (hagree : mA x = mB y) :
    (spliceProtocol ms hne hlast fam mA mB gA gB).eval x y =
      (fam (mA x)).eval (gA x) (gB y) := by
  induction ms generalizing s with
  | nil => exact False.elim (hne rfl)
  | cons m rest ih =>
      cases rest with
      | nil =>
          cases s with
          | alice =>
              dsimp only [spliceProtocol, RoundCommProtocol.eval]
              cases hfam : fam (mA x) with
              | aliceSend _ _ msg cont =>
                  rw [eval_oneMsgAlice]
                  cases hb : oneMsgAliceOut cont (msg (gA x)) <;> simp [hb]
          | bob =>
              dsimp only [spliceProtocol, RoundCommProtocol.eval]
              rw [← hagree]
              cases hfam : fam (mA x) with
              | bobSend _ _ msg cont =>
                  dsimp only [RoundCommProtocol.eval]
                  cases hc : cont (msg (gB y)) with
                  | leaf _ out =>
                      cases out <;> simp [RoundCommProtocol.eval, hc]
      | cons m' rest' =>
          cases s with
          | alice =>
              dsimp only [spliceProtocol, RoundCommProtocol.eval]
              rw [ih (List.cons_ne_nil _ _) hlast _]
              cases hfam : fam (mA x) with
              | aliceSend _ _ msg cont => rfl
          | bob =>
              dsimp only [spliceProtocol, RoundCommProtocol.eval]
              rw [ih (List.cons_ne_nil _ _) hlast _]
              rw [← hagree]
              cases hfam : fam (mA x) with
              | bobSend _ _ msg cont => rfl

/-- `spliceProtocol` evaluation at `(x, y)` depends on `gA` and `gB` only at `x` and `y`. -/
theorem spliceProtocol_eval_congr {X Y X' Y' M : Type} {s : Speaker}
    (ms : List Nat) (hne : ms ≠ []) (hlast : 1 ≤ ms.getLast hne)
    (fam : M → RoundCommProtocol X' Y' Bool s ms) (mA : X → M) (mB : Y → M)
    (gA₁ gA₂ : X → X') (gB₁ gB₂ : Y → Y') (x : X) (y : Y)
    (hA : gA₁ x = gA₂ x) (hB : gB₁ y = gB₂ y) :
    (spliceProtocol ms hne hlast fam mA mB gA₁ gB₁).eval x y =
      (spliceProtocol ms hne hlast fam mA mB gA₂ gB₂).eval x y := by
  induction ms generalizing s with
  | nil => exact False.elim (hne rfl)
  | cons m rest ih =>
      cases rest with
      | nil => cases s <;> dsimp only [spliceProtocol, RoundCommProtocol.eval] <;> simp only [hA, hB]
      | cons m' rest' =>
          cases s with
          | alice =>
              dsimp only [spliceProtocol, RoundCommProtocol.eval]; rw [hA]
              exact ih (List.cons_ne_nil _ _) hlast _
          | bob =>
              dsimp only [spliceProtocol, RoundCommProtocol.eval]; rw [hB]
              exact ih (List.cons_ne_nil _ _) hlast _

/-- Independent product distribution over arbitrary finite function tables `ι → α`. -/
noncomputable def funTableProbDist {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (Ds : ι → ProbDist α) : ProbDist (ι → α) where
  p g := ∏ x : ι, (Ds x).p (g x)
  nonneg g := Finset.prod_nonneg fun x _ => (Ds x).nonneg (g x)
  sum_one := by
    rw [← Fintype.prod_sum (fun x a => (Ds x).p a)]
    simp [(Ds _).sum_one]

/-- Marginal evaluation of an independent function-table product distribution `funTableProbDist`:
the expected value of `h (g x₀)` equals `expect (Ds x₀) h`. -/
theorem expect_funTableProbDist_eval {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
    (Ds : ι → ProbDist α) (x₀ : ι) (h : α → ℝ) :
    expect (funTableProbDist Ds) (fun g => h (g x₀)) = expect (Ds x₀) h := by
  let e : (ι → α) ≃ α × ({x : ι // x ≠ x₀} → α) :=
    { toFun := fun g => (g x₀, fun x => g x.1)
      invFun := fun p x => if hx : x = x₀ then p.1 else p.2 ⟨x, hx⟩
      left_inv := fun g => by funext x; by_cases hx : x = x₀ <;> simp [hx]
      right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by simp [hx]) }
  unfold expect funTableProbDist; dsimp only
  rw [Fintype.sum_equiv e (fun g => (∏ x : ι, (Ds x).p (g x)) * h (g x₀))
    (fun p => ((Ds x₀).p p.1 * ∏ x : {x : ι // x ≠ x₀}, (Ds x.1).p (p.2 x)) * h p.1)
    (fun g => by simp only [e, Equiv.coe_fn_mk]; rw [prod_split_ne x₀ (fun x => (Ds x).p (g x))])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∑ r : {x : ι // x ≠ x₀} → α,
      ((Ds x₀).p a * ∏ x : {x : ι // x ≠ x₀}, (Ds x.1).p (r x)) * h a =
      ((Ds x₀).p a * h a) * ∑ r : {x : ι // x ≠ x₀} → α,
        ∏ x : {x : ι // x ≠ x₀}, (Ds x.1).p (r x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  rw [h1]
  have hprod : ∑ r : {x : ι // x ≠ x₀} → α, ∏ x : {x : ι // x ≠ x₀}, (Ds x.1).p (r x) = 1 := by
    rw [← Fintype.prod_sum (fun (x : {x : ι // x ≠ x₀}) (b : α) => (Ds x.1).p b)]
    simp [(Ds _).sum_one]
  rw [hprod, mul_one]

/-- Exact identification of the ideal coupled-completion error average over `i : Fin k` with
the original protocol's distributional error on `f^[k]` under `D^[k]`. -/
theorem lemma1_alice_ideal_err_eq {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (D : ProbDist (X × Y)) (k : Nat) [NeZero k] (m₁ : Nat) (ms : List Nat)
    (msg : (Fin k → X) → Fin (2 ^ m₁))
    (cont : Fin (2 ^ m₁) → RoundCommProtocol (Fin k → X) ((Fin k → Y) × Fin k) Bool .bob ms) :
    ∑ i : Fin k, (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy *
      expect (distMWGivenXY D msg i xy.1 xy.2) (fun mw =>
        expect (condX D msg i mw.1 mw.2 xy.1) (fun x' =>
          expect (condY D i mw.2 xy.2) (fun y' =>
            if (cont mw.1).eval x' (y', i) = f xy.1 xy.2 then 0 else 1))) =
      (RoundCommProtocol.aliceSend m₁ ms msg cont).distErr
        (blockGameFn f k) (blockGameDist D k) := by
  classical
  have hrec : ∀ i : Fin k,
      ∑ xy : X × Y, D.p xy *
        expect (distMWGivenXY D msg i xy.1 xy.2) (fun mw =>
          expect (condX D msg i mw.1 mw.2 xy.1) (fun x' =>
            expect (condY D i mw.2 xy.2) (fun y' =>
              if (cont mw.1).eval x' (y', i) = f xy.1 xy.2 then 0 else 1))) =
      ∑ x' : Fin k → X, ∑ y' : Fin k → Y, (∏ j : Fin k, D.p (x' j, y' j)) *
        (if (cont (msg x')).eval x' (y', i) = f (x' i) (y' i) then 0 else 1) := by
    intro i
    rw [← ideal_completion_reconstructs_prodD D msg i
      (fun m x' y' => if (cont m).eval x' (y', i) = f (x' i) (y' i) then 0 else 1)]
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases hD : 0 < D.p xy
    · congr 1; unfold expect
      refine Finset.sum_congr rfl fun mw _ => ?_
      by_cases hZA : 0 < normZA D msg i mw.1 mw.2 xy.1
      · by_cases hZB : 0 < normZB D i mw.2 xy.2
        · congr 1
          refine Finset.sum_congr rfl fun x' _ => ?_
          by_cases hxi : x' i = xy.1
          · congr 1
            refine Finset.sum_congr rfl fun y' _ => ?_
            by_cases hyi : y' i = xy.2
            · simp only [hxi, hyi]
            · simp [condY, hZB, weightB, hyi]
          · simp [condX, hZA, weightA, hxi]
        · have hZB0 : normZB D i mw.2 xy.2 = 0 :=
            le_antisymm (le_of_not_gt hZB)
              (Finset.sum_nonneg fun y' _ => weightB_nonneg D i mw.2 xy.2 y')
          have hD' : 0 < (sndMarginal (jointMWXY D msg i)).p xy := by
            rw [sndMarginal_jointMWXY]; exact hD
          have hm0 : (distMWGivenXY D msg i xy.1 xy.2).p mw = 0 := by
            unfold distMWGivenXY; rw [condFst_p_of_pos _ hD']; simp [jointMWXY, hZB0]
          simp [hm0]
      · have hZA0 : normZA D msg i mw.1 mw.2 xy.1 = 0 :=
          le_antisymm (le_of_not_gt hZA)
            (Finset.sum_nonneg fun x' _ => weightA_nonneg D msg i mw.1 mw.2 xy.1 x')
        have hD' : 0 < (sndMarginal (jointMWXY D msg i)).p xy := by
          rw [sndMarginal_jointMWXY]; exact hD
        have hm0 : (distMWGivenXY D msg i xy.1 xy.2).p mw = 0 := by
          unfold distMWGivenXY; rw [condFst_p_of_pos _ hD']; simp [jointMWXY, hZA0]
        simp [hm0]
    · have hD0 : D.p xy = 0 := le_antisymm (le_of_not_gt hD) (D.nonneg xy)
      simp [hD0]
  simp_rw [hrec]
  unfold RoundCommProtocol.distErr expect blockGameDist blockGameFn; dsimp only
  rw [Fintype.sum_prod_type]; symm
  have h1 : ∑ x' : Fin k → X, ∑ yj : (Fin k → Y) × Fin k,
      (∏ j : Fin k, D.p (x' j, yj.1 j)) * (k : ℝ)⁻¹ *
        (if (RoundCommProtocol.aliceSend m₁ ms msg cont).eval x' yj =
            f (x' yj.2) (yj.1 yj.2) then 0 else 1) =
      ∑ x' : Fin k → X, ∑ y' : Fin k → Y, ∑ i : Fin k,
        (∏ j : Fin k, D.p (x' j, y' j)) * (k : ℝ)⁻¹ *
          (if (cont (msg x')).eval x' (y', i) = f (x' i) (y' i) then 0 else 1) :=
    Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [h1]
  calc ∑ x', ∑ y', ∑ i, _
      = ∑ x', ∑ i, ∑ y', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ x', ∑ y', _ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y' _ => by ring

/-- Per-coordinate expected simulation error under the finite-grid 3-way dartboard sampler
is bounded by the ideal coupled completion error plus `2 (ε_X + ε_Y) + η`. -/
theorem lemma1_alice_per_coord_le {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (D : ProbDist (X × Y)) (k : Nat) [NeZero k]
    (m₁ m₂ : Nat) (rest : List Nat) (hlast' : 1 ≤ (m₂ :: rest).getLast (List.cons_ne_nil _ _))
    (msg : (Fin k → X) → Fin (2 ^ m₁))
    (cont : Fin (2 ^ m₁) → RoundCommProtocol (Fin k → X) ((Fin k → Y) × Fin k) Bool .bob (m₂ :: rest))
    (i : Fin k) (G L : Nat) [NeZero G] {η : ℝ}
    [Nonempty (Fin (2 ^ m₁) × OtherW X Y k i)]
    (hGL : 3 * (Fintype.card (Fin (2 ^ m₁) × OtherW X Y k i) : ℝ) / (G : ℝ) +
      2 * (1 - 1 / (Fintype.card (Fin (2 ^ m₁) × OtherW X Y k i) : ℝ)) ^ L ≤ η) :
    let hne : m₂ :: rest ≠ [] := List.cons_ne_nil _ _
    let dMW : Fin (2 ^ m₁) × OtherW X Y k i :=
      (⟨0, Nat.two_pow_pos m₁⟩, fun _ => Sum.inl (Classical.arbitrary X))
    expect (dartCoinDist (Fin (2 ^ m₁) × OtherW X Y k i) G L) (fun r =>
      let SA (x : X) := dartSampler G dMW (distMWGivenX D msg i x) L r
      let SB (y : Y) := dartSampler G dMW (distMWGivenY D msg i y) L r
      expect (funTableProbDist (fun x => condX D msg i (SA x).1 (SA x).2 x)) (fun gA =>
        expect (funTableProbDist (fun y => condY D i (SB y).2 y)) (fun gB =>
          (spliceProtocol (m₂ :: rest) hne hlast' cont
            (fun x => (SA x).1) (fun y => (SB y).1)
            gA (fun y => (gB y, i))).distErr f D))) ≤
    ∑ xy : X × Y, D.p xy *
      (expect (distMWGivenXY D msg i xy.1 xy.2) (fun mw =>
        expect (condX D msg i mw.1 mw.2 xy.1) (fun x' =>
          expect (condY D i mw.2 xy.2) (fun y' =>
            if (cont mw.1).eval x' (y', i) = f xy.1 xy.2 then 0 else 1))) +
       2 * (tvDist (distMWGivenX D msg i xy.1).p (distMWGivenXY D msg i xy.1 xy.2).p +
            tvDist (distMWGivenY D msg i xy.2).p (distMWGivenXY D msg i xy.1 xy.2).p) + η) := by
  classical
  dsimp only
  let hne : m₂ :: rest ≠ [] := List.cons_ne_nil _ _
  let dMW : Fin (2 ^ m₁) × OtherW X Y k i :=
    (⟨0, Nat.two_pow_pos m₁⟩, fun _ => Sum.inl (Classical.arbitrary X))
  let PA (x : X) := distMWGivenX D msg i x
  let PB (y : Y) := distMWGivenY D msg i y
  let Pxy (x : X) (y : Y) := distMWGivenXY D msg i x y
  let sA (r : Fin L → (Fin (2 ^ m₁) × OtherW X Y k i) × Fin G) (x : X) :=
    dartSampler G dMW (PA x) L r
  let sB (r : Fin L → (Fin (2 ^ m₁) × OtherW X Y k i) × Fin G) (y : Y) :=
    dartSampler G dMW (PB y) L r
  let spErr (r : Fin L → (Fin (2 ^ m₁) × OtherW X Y k i) × Fin G)
      (xy : X × Y) (x' : Fin k → X) (y' : Fin k → Y) : ℝ :=
    if (spliceProtocol (m₂ :: rest) hne hlast' cont
        (fun x => (sA r x).1) (fun y => (sB r y).1)
        (fun _ => x') (fun _ => (y', i))).eval xy.1 xy.2 = f xy.1 xy.2
    then 0 else 1
  have hsim_eq : ∀ r : Fin L → (Fin (2 ^ m₁) × OtherW X Y k i) × Fin G,
      expect (funTableProbDist (fun x => condX D msg i (sA r x).1 (sA r x).2 x)) (fun gA =>
        expect (funTableProbDist (fun y => condY D i (sB r y).2 y)) (fun gB =>
          (spliceProtocol (m₂ :: rest) hne hlast' cont
            (fun x => (sA r x).1) (fun y => (sB r y).1)
            gA (fun y => (gB y, i))).distErr f D)) =
      ∑ xy : X × Y, D.p xy *
        expect (condX D msg i (sA r xy.1).1 (sA r xy.1).2 xy.1) (fun x' =>
          expect (condY D i (sB r xy.2).2 xy.2) (fun y' => spErr r xy x' y')) := by
    intro r
    let μA := funTableProbDist (fun x => condX D msg i (sA r x).1 (sA r x).2 x)
    let μB := funTableProbDist (fun y => condY D i (sB r y).2 y)
    have hpoint : ∀ (gA : X → Fin k → X) (gB : Y → Fin k → Y) (xy : X × Y),
        (if (spliceProtocol (m₂ :: rest) hne hlast' cont
            (fun x => (sA r x).1) (fun y => (sB r y).1)
            gA (fun y => (gB y, i))).eval xy.1 xy.2 = f xy.1 xy.2 then (0 : ℝ) else 1) =
        spErr r xy (gA xy.1) (gB xy.2) := fun gA gB xy => by
      dsimp only [spErr]
      rw [spliceProtocol_eval_congr (m₂ :: rest) hne hlast' cont _ _
        gA (fun _ => gA xy.1) (fun y => (gB y, i)) (fun _ => (gB xy.2, i)) xy.1 xy.2 rfl rfl]
    calc expect μA (fun gA => expect μB (fun gB =>
            (spliceProtocol (m₂ :: rest) hne hlast' cont
              (fun x => (sA r x).1) (fun y => (sB r y).1)
              gA (fun y => (gB y, i))).distErr f D))
        = expect μA (fun gA => expect μB (fun gB =>
            expect D (fun xy => spErr r xy (gA xy.1) (gB xy.2)))) :=
          Finset.sum_congr rfl fun gA _ => congrArg _
            (Finset.sum_congr rfl fun gB _ => congrArg _
              (Finset.sum_congr rfl fun xy _ => congrArg _ (hpoint gA gB xy)))
      _ = expect μA (fun gA => expect D (fun xy =>
            expect μB (fun gB => spErr r xy (gA xy.1) (gB xy.2)))) :=
          Finset.sum_congr rfl fun gA _ => congrArg _
            (expect_comm μB D (fun gB xy => spErr r xy (gA xy.1) (gB xy.2)))
      _ = expect D (fun xy => expect μA (fun gA =>
            expect μB (fun gB => spErr r xy (gA xy.1) (gB xy.2)))) :=
          expect_comm μA D _
      _ = ∑ xy : X × Y, D.p xy *
            expect (condX D msg i (sA r xy.1).1 (sA r xy.1).2 xy.1) (fun x' =>
              expect (condY D i (sB r xy.2).2 xy.2) (fun y' => spErr r xy x' y')) := by
          refine Finset.sum_congr rfl fun xy _ => congrArg _ ?_
          dsimp only
          have hB : expect μA (fun gA => expect μB (fun gB => spErr r xy (gA xy.1) (gB xy.2))) =
              expect μA (fun gA =>
                expect (condY D i (sB r xy.2).2 xy.2) (fun y' => spErr r xy (gA xy.1) y')) :=
            Finset.sum_congr rfl fun gA _ => congrArg _
              (expect_funTableProbDist_eval (fun y => condY D i (sB r y).2 y) xy.2
                (fun y' => spErr r xy (gA xy.1) y'))
          rw [hB]
          exact expect_funTableProbDist_eval
            (fun x => condX D msg i (sA r x).1 (sA r x).2 x) xy.1
            (fun x' => expect (condY D i (sB r xy.2).2 xy.2) (fun y' => spErr r xy x' y'))
  have hswap_r : expect (dartCoinDist (Fin (2 ^ m₁) × OtherW X Y k i) G L) (fun r =>
      expect (funTableProbDist (fun x => condX D msg i (sA r x).1 (sA r x).2 x)) (fun gA =>
        expect (funTableProbDist (fun y => condY D i (sB r y).2 y)) (fun gB =>
          (spliceProtocol (m₂ :: rest) hne hlast' cont
            (fun x => (sA r x).1) (fun y => (sB r y).1)
            gA (fun y => (gB y, i))).distErr f D))) =
      ∑ xy : X × Y, D.p xy *
        expect (dartCoinDist (Fin (2 ^ m₁) × OtherW X Y k i) G L) (fun r =>
          expect (condX D msg i (sA r xy.1).1 (sA r xy.1).2 xy.1) (fun x' =>
            expect (condY D i (sB r xy.2).2 xy.2) (fun y' => spErr r xy x' y'))) := by
    calc _ = expect (dartCoinDist (Fin (2 ^ m₁) × OtherW X Y k i) G L) (fun r =>
            expect D (fun xy =>
              expect (condX D msg i (sA r xy.1).1 (sA r xy.1).2 xy.1) (fun x' =>
                expect (condY D i (sB r xy.2).2 xy.2) (fun y' => spErr r xy x' y')))) :=
          Finset.sum_congr rfl fun r _ => congrArg _ (hsim_eq r)
      _ = _ := expect_comm _ D _
  rw [hswap_r]
  refine Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left ?_ (D.nonneg xy)
  have hle1 : ∀ (P : ProbDist (Fin k → X)) (Q : ProbDist (Fin k → Y))
      (h : (Fin k → X) → (Fin k → Y) → ℝ), (∀ x' y', h x' y' ≤ 1) →
      expect P (fun x' => expect Q (fun y' => h x' y')) ≤ 1 := fun P Q h hh => by
    unfold expect
    calc ∑ x', P.p x' * ∑ y', Q.p y' * h x' y'
        ≤ ∑ x', P.p x' * ∑ y', Q.p y' * 1 :=
          Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (hh x' y') (Q.nonneg y'))
            (P.nonneg x')
      _ = 1 := by simp [Q.sum_one, P.sum_one]
  let gDiag (mw₁ mw₂ : Fin (2 ^ m₁) × OtherW X Y k i) : ℝ :=
    if mw₁ = mw₂ then
      expect (condX D msg i mw₁.1 mw₁.2 xy.1) (fun x' =>
        expect (condY D i mw₁.2 xy.2) (fun y' =>
          if (cont mw₁.1).eval x' (y', i) = f xy.1 xy.2 then 0 else 1))
    else 1
  have hg0 : ∀ p : (Fin (2 ^ m₁) × OtherW X Y k i) × (Fin (2 ^ m₁) × OtherW X Y k i),
      0 ≤ gDiag p.1 p.2 := fun ⟨mw₁, mw₂⟩ => by
    dsimp only [gDiag]; by_cases hEq : mw₁ = mw₂
    · simp only [hEq, ↓reduceIte]; unfold expect
      refine Finset.sum_nonneg fun x' _ => mul_nonneg ((condX _ _ _ _ _ _).nonneg x') ?_
      refine Finset.sum_nonneg fun y' _ => mul_nonneg ((condY _ _ _ _).nonneg y') ?_
      dsimp only; split_ifs <;> norm_num
    · simp [hEq]
  have hg1 : ∀ p : (Fin (2 ^ m₁) × OtherW X Y k i) × (Fin (2 ^ m₁) × OtherW X Y k i),
      gDiag p.1 p.2 ≤ 1 := fun ⟨mw₁, mw₂⟩ => by
    dsimp only [gDiag]; by_cases hEq : mw₁ = mw₂
    · simp only [hEq, ↓reduceIte]
      exact hle1 _ _ _ fun _ _ => by split_ifs <;> norm_num
    · simp [hEq]
  have hle_diag : expect (dartCoinDist (Fin (2 ^ m₁) × OtherW X Y k i) G L) (fun r =>
        expect (condX D msg i (sA r xy.1).1 (sA r xy.1).2 xy.1) (fun x' =>
          expect (condY D i (sB r xy.2).2 xy.2) (fun y' => spErr r xy x' y'))) ≤
      expect (dartCoinDist (Fin (2 ^ m₁) × OtherW X Y k i) G L) (fun r =>
        gDiag (sA r xy.1) (sB r xy.2)) := by
    refine Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left ?_ ((dartCoinDist _ G L).nonneg r)
    dsimp only [gDiag, spErr]
    by_cases hEq : sA r xy.1 = sB r xy.2
    · simp only [hEq, ↓reduceIte]; unfold expect
      refine Finset.sum_le_sum fun x' _ =>
        mul_le_mul_of_nonneg_left ?_ ((condX _ _ _ _ _ _).nonneg x')
      refine Finset.sum_le_sum fun y' _ =>
        mul_le_mul_of_nonneg_left ?_ ((condY _ _ _ _).nonneg y')
      dsimp only
      have hmEq : (sA r xy.1).1 = (sB r xy.2).1 := congrArg Prod.fst hEq
      rw [spliceProtocol_eval_eq (m₂ :: rest) hne hlast' cont
        (fun x => (sA r x).1) (fun y => (sB r y).1) (fun _ => x') (fun _ => (y', i))
        xy.1 xy.2 hmEq, hmEq]
    · simp only [hEq, ↓reduceIte]
      exact hle1 _ _ _ fun _ _ => by split_ifs <;> norm_num
  have hcoup := dartSampler_coupling_expect_le G dMW (PA xy.1) (PB xy.2) (Pxy xy.1 xy.2) L
    (fun p => gDiag p.1 p.2) hg0 hg1
  have hdiag_eq : expect (Pxy xy.1 xy.2) (fun mw => gDiag mw mw) =
      expect (Pxy xy.1 xy.2) (fun mw =>
        expect (condX D msg i mw.1 mw.2 xy.1) (fun x' =>
          expect (condY D i mw.2 xy.2) (fun y' =>
            if (cont mw.1).eval x' (y', i) = f xy.1 xy.2 then 0 else 1))) :=
    Finset.sum_congr rfl fun mw _ => by dsimp only [gDiag]; simp only [↓reduceIte]
  rw [hdiag_eq] at hcoup
  linarith

/-- **BLP15 Appendix A Lemma 1 (Alice-First Coupled Round Elimination, `0`-BB):**
Given a deterministic protocol `π` for `f^[k]` under `D^[k]` with parameters
`[Alice, ε; m₁, ms]` (last message of `ms` at least `1` bit when `ms ≠ []`), if `0 < δ` and
`m₁ < δ² k / (8 ln 2)`, then there exists a deterministic protocol `π'` for `f` under `D` with
parameters `[Bob, ε + δ; ms]`. -/
theorem lemma1_round_elim_alice {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (D : ProbDist (X × Y)) (k : Nat) [NeZero k] (m₁ : Nat) (ms : List Nat)
    (hlast : ∀ hne : ms ≠ [], 1 ≤ ms.getLast hne)
    (π : RoundCommProtocol (Fin k → X) ((Fin k → Y) × Fin k) Bool .alice (m₁ :: ms))
    {ε δ : ℝ} (hδ : 0 < δ) (hm₁ : (m₁ : ℝ) < δ ^ 2 * (k : ℝ) / (8 * Real.log 2))
    (hπ : π.distErr (blockGameFn f k) (blockGameDist D k) ≤ ε) :
    ∃ π' : RoundCommProtocol X Y Bool .bob ms, π'.distErr f D ≤ ε + δ := by
  classical
  cases ms with
  | nil =>
      obtain ⟨out, hout⟩ := lemma1_round_elim_alice_one_msg f D k m₁ π hδ hm₁ hπ
      exact ⟨.leaf .bob out, hout⟩
  | cons m₂ rest =>
      cases π with
      | aliceSend _ _ msg cont =>
          have hne : m₂ :: rest ≠ [] := List.cons_ne_nil _ _
          have hlast' : 1 ≤ (m₂ :: rest).getLast hne := hlast hne
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          let δ₀ : ℝ := Real.sqrt (8 * Real.log 2 * (m₁ : ℝ) / (k : ℝ))
          have hδ₀_lt : δ₀ < δ := by
            have hsq : 8 * Real.log 2 * (m₁ : ℝ) / (k : ℝ) < δ ^ 2 := by
              have hm' : (m₁ : ℝ) * (8 * Real.log 2) < δ ^ 2 * (k : ℝ) :=
                (lt_div_iff₀ (by positivity)).mp hm₁
              rw [div_lt_iff₀ hkpos]; nlinarith
            calc Real.sqrt (8 * Real.log 2 * (m₁ : ℝ) / (k : ℝ))
                < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
              _ = δ := Real.sqrt_sq hδ.le
          let η : ℝ := δ - δ₀
          have hη : 0 < η := by linarith
          let Ω₀ := Fin (2 ^ m₁) × OtherW X Y k ⟨0, NeZero.pos k⟩
          let defaultMW (i : Fin k) : Fin (2 ^ m₁) × OtherW X Y k i :=
            (⟨0, Nat.two_pow_pos m₁⟩, fun _ => Sum.inl (Classical.arbitrary X))
          have hNonemptyΩ : ∀ i : Fin k, Nonempty (Fin (2 ^ m₁) × OtherW X Y k i) :=
            fun i => ⟨defaultMW i⟩
          have : Nonempty Ω₀ := hNonemptyΩ ⟨0, NeZero.pos k⟩
          obtain ⟨G, L, hGnz, hGL⟩ := exists_dartGrid_params Ω₀ hη
          have hcard_eq : ∀ i : Fin k,
              Fintype.card (Fin (2 ^ m₁) × OtherW X Y k i) = Fintype.card Ω₀ := fun i => by
            simp only [Ω₀, Fintype.card_prod, Fintype.card_fun]; congr 1
            have hco : ∀ j : Fin k, Fintype.card (OtherIdx k j) = k - 1 := fun j => by
              have hc := Fintype.card_subtype_compl (fun a : Fin k => a = j)
              have heq : Fintype.card {a : Fin k // a = j} = 1 := Fintype.card_unique
              have hfin : Fintype.card (Fin k) = k := Fintype.card_fin k
              have hcongr : Fintype.card (OtherIdx k j) = Fintype.card {a : Fin k // ¬(a = j)} :=
                Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
              omega
            rw [hco i, hco ⟨0, NeZero.pos k⟩]
          let simErr (i : Fin k)
              (r : Fin L → (Fin (2 ^ m₁) × OtherW X Y k i) × Fin G) : ℝ :=
            let SA (x : X) := dartSampler G (defaultMW i) (distMWGivenX D msg i x) L r
            let SB (y : Y) := dartSampler G (defaultMW i) (distMWGivenY D msg i y) L r
            expect (funTableProbDist (fun x => condX D msg i (SA x).1 (SA x).2 x)) (fun gA =>
              expect (funTableProbDist (fun y => condY D i (SB y).2 y)) (fun gB =>
                (spliceProtocol (m₂ :: rest) hne hlast' cont
                  (fun x => (SA x).1) (fun y => (SB y).1)
                  gA (fun y => (gB y, i))).distErr f D))
          have hper_i : ∀ i : Fin k,
              expect (dartCoinDist (Fin (2 ^ m₁) × OtherW X Y k i) G L) (simErr i) ≤
              ∑ xy : X × Y, D.p xy *
                (expect (distMWGivenXY D msg i xy.1 xy.2) (fun mw =>
                  expect (condX D msg i mw.1 mw.2 xy.1) (fun x' =>
                    expect (condY D i mw.2 xy.2) (fun y' =>
                      if (cont mw.1).eval x' (y', i) = f xy.1 xy.2 then 0 else 1))) +
                 2 * (tvDist (distMWGivenX D msg i xy.1).p (distMWGivenXY D msg i xy.1 xy.2).p +
                      tvDist (distMWGivenY D msg i xy.2).p (distMWGivenXY D msg i xy.1 xy.2).p) + η) := by
            intro i
            have : Nonempty (Fin (2 ^ m₁) × OtherW X Y k i) := hNonemptyΩ i
            have hGL_i : 3 * (Fintype.card (Fin (2 ^ m₁) × OtherW X Y k i) : ℝ) / (G : ℝ) +
                2 * (1 - 1 / (Fintype.card (Fin (2 ^ m₁) × OtherW X Y k i) : ℝ)) ^ L ≤ η := by
              rw [hcard_eq i]; exact hGL
            exact lemma1_alice_per_coord_le f D k m₁ m₂ rest hlast' msg cont i G L hGL_i
          have hmain_avg : ∑ i : Fin k, (k : ℝ)⁻¹ *
              expect (dartCoinDist (Fin (2 ^ m₁) × OtherW X Y k i) G L) (simErr i) ≤ ε + δ := by
            have hη_sum : ∑ i : Fin k, (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy * η = η := by
              have h1 : ∑ xy : X × Y, D.p xy * η = η := by
                rw [← Finset.sum_mul, D.sum_one, one_mul]
              simp_rw [h1]
              rw [← Finset.sum_mul, sum_fin_inv_card k, one_mul]
            have hsum_i : ∑ i : Fin k, (k : ℝ)⁻¹ *
                expect (dartCoinDist (Fin (2 ^ m₁) × OtherW X Y k i) G L) (simErr i) ≤
                (∑ i : Fin k, (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy *
                  expect (distMWGivenXY D msg i xy.1 xy.2) (fun mw =>
                    expect (condX D msg i mw.1 mw.2 xy.1) (fun x' =>
                      expect (condY D i mw.2 xy.2) (fun y' =>
                        if (cont mw.1).eval x' (y', i) = f xy.1 xy.2 then 0 else 1)))) +
                (∑ i : Fin k, (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy *
                  (2 * (tvDist (distMWGivenX D msg i xy.1).p (distMWGivenXY D msg i xy.1 xy.2).p +
                        tvDist (distMWGivenY D msg i xy.2).p (distMWGivenXY D msg i xy.1 xy.2).p))) + η := by
              rw [← hη_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := mul_le_mul_of_nonneg_left (hper_i i) (inv_nonneg.mpr hkpos.le)
              have h2 : ∀ (A B C : X × Y → ℝ),
                  (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy * (A xy + B xy + C xy) =
                  (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy * A xy +
                  (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy * B xy +
                  (k : ℝ)⁻¹ * ∑ xy : X × Y, D.p xy * C xy := fun A B C => by
                have hadd : ∀ xy, D.p xy * (A xy + B xy + C xy) =
                    D.p xy * A xy + D.p xy * B xy + D.p xy * C xy := fun _ => by ring
                simp_rw [hadd, Finset.sum_add_distrib]; ring
              rw [h2] at h1; exact h1
            have hideal_eq := lemma1_alice_ideal_err_eq f D k m₁ (m₂ :: rest) msg cont
            have htv := appendixA_expected_tv_le_sqrt D msg
            linarith
          have hw_i : IsDist (fun _ : Fin k => (k : ℝ)⁻¹) :=
            ⟨fun _ => inv_nonneg.mpr hkpos.le, sum_fin_inv_card k⟩
          obtain ⟨i₀, hi₀⟩ := exists_le_of_weighted_sum_le hw_i hmain_avg
          have : Nonempty (Fin (2 ^ m₁) × OtherW X Y k i₀) := hNonemptyΩ i₀
          obtain ⟨r₀, hr₀⟩ := exists_le_of_weighted_sum_le
            (probDist_isDist (dartCoinDist (Fin (2 ^ m₁) × OtherW X Y k i₀) G L)) hi₀
          dsimp only [simErr] at hr₀
          obtain ⟨gA₀, hgA₀⟩ := exists_le_of_weighted_sum_le (probDist_isDist _) hr₀
          obtain ⟨gB₀, hgB₀⟩ := exists_le_of_weighted_sum_le (probDist_isDist _) hgA₀
          exact ⟨spliceProtocol (m₂ :: rest) hne hlast' cont
            (fun x => (dartSampler G (defaultMW i₀) (distMWGivenX D msg i₀ x) L r₀).1)
            (fun y => (dartSampler G (defaultMW i₀) (distMWGivenY D msg i₀ y) L r₀).1)
            gA₀ (fun y => (gB₀ y, i₀)), hgB₀⟩

/-- Symmetric Bob-first block-selection communication problem: Alice receives
`(x : Fin k → X, j : Fin k)`, Bob receives `y : Fin k → Y`, and they compute `f (x j) (y j)`. -/
def blockGameFnBob {X Y Z : Type} (f : X → Y → Z) (k : Nat) :
    ((Fin k → X) × Fin k) → (Fin k → Y) → Z :=
  fun xj y => f (xj.1 xj.2) (y xj.2)

/-- Symmetric Bob-first `k`-fold product input distribution `D^[k]` for `blockGameFnBob`. -/
noncomputable def blockGameDistBob {X Y : Type} [Fintype X] [Fintype Y]
    (D : ProbDist (X × Y)) (k : Nat) [NeZero k] :
    ProbDist (((Fin k → X) × Fin k) × (Fin k → Y)) :=
  swapProbDist (blockGameDist (swapProbDist D) k)

/-- **BLP15 Appendix A Lemma 1 (Bob-First Coupled Round Elimination, `0`-BB):**
Symmetric dual of `lemma1_round_elim_alice` obtained via `RoundCommProtocol.swap`:
eliminates Bob's first `m₁`-bit message (`m₁ < δ² k / (8 ln 2)`) to yield an Alice-first protocol
with error at most `ε + δ`. -/
theorem lemma1_round_elim_bob {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (D : ProbDist (X × Y)) (k : Nat) [NeZero k] (m₁ : Nat) (ms : List Nat)
    (hlast : ∀ hne : ms ≠ [], 1 ≤ ms.getLast hne)
    (π : RoundCommProtocol ((Fin k → X) × Fin k) (Fin k → Y) Bool .bob (m₁ :: ms))
    {ε δ : ℝ} (hδ : 0 < δ) (hm₁ : (m₁ : ℝ) < δ ^ 2 * (k : ℝ) / (8 * Real.log 2))
    (hπ : π.distErr (blockGameFnBob f k) (blockGameDistBob D k) ≤ ε) :
    ∃ π' : RoundCommProtocol X Y Bool .alice ms, π'.distErr f D ≤ ε + δ := by
  let πs : RoundCommProtocol (Fin k → Y) ((Fin k → X) × Fin k) Bool .alice (m₁ :: ms) := π.swap
  have hswap_err : πs.distErr (blockGameFn (fun y x => f x y) k)
      (blockGameDist (swapProbDist D) k) =
      π.distErr (blockGameFnBob f k) (blockGameDistBob D k) := by
    unfold RoundCommProtocol.distErr expect blockGameDistBob swapProbDist blockGameFn blockGameFnBob
    dsimp only
    let e : ((Fin k → Y) × ((Fin k → X) × Fin k)) ≃ (((Fin k → X) × Fin k) × (Fin k → Y)) :=
      Equiv.prodComm _ _
    refine Fintype.sum_equiv e _ _ fun ⟨y, xj⟩ => ?_
    simp only [e, Equiv.prodComm, Equiv.coe_fn_mk, Prod.swap]
    have hev : πs.eval y xj = π.eval xj y := π.swap_eval xj y
    rw [hev]
  obtain ⟨π', hπ'⟩ := lemma1_round_elim_alice (fun y x => f x y) (swapProbDist D) k m₁ ms hlast
    πs hδ hm₁ (hswap_err ▸ hπ)
  let π's : RoundCommProtocol X Y Bool .alice ms := π'.swap
  refine ⟨π's, ?_⟩
  have hback : π's.distErr f D = π'.distErr (fun y x => f x y) (swapProbDist D) := by
    unfold RoundCommProtocol.distErr expect swapProbDist
    dsimp only
    let e : (X × Y) ≃ (Y × X) := Equiv.prodComm X Y
    refine Fintype.sum_equiv e _ _ fun ⟨x, y⟩ => ?_
    simp only [e, Equiv.prodComm, Equiv.coe_fn_mk, Prod.swap]
    have hev : π's.eval x y = π'.eval y x := π'.swap_eval y x
    rw [hev]
  rw [hback]
  exact hπ'

end CoupledRoundElimination

end PNP.BLP15RoundElimCorrelatedSamplingCore
