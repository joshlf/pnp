/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import PNP.CCK10DyckAndPriorityQueueStreamingTheorem
import PNP.CCK10PQStreamingCheckTheorem
import PNP.SchwartzZippelAndPITCore

/-!
# `O(√N (log U + log N))`-Space Randomized 1-Pass Streaming for `PQ(U)` (`CCK10` Theorem 4.5)

This module formalizes the `1`-pass `O(√N (log U + log N))`-bit randomized streaming upper bound
for bounded priority-queue verification `PQ(U)` (`Theorem 4.5`) from Section 4.1 of
Amit Chakrabarti, Graham Cormode, Ranganath Kondapally, and Andrew McGregor,
*"Information Cost Tradeoffs for Augmented Index and Streaming Language Recognition"*,
*FOCS 2010* (`https://doi.org/10.1109/focs.2010.44`), *SICOMP 2013*
(`https://doi.org/10.1137/100816481`), `https://arxiv.org/abs/1004.3304v1`:

1. **Fingerprinted `PQ-CHECK` State (`PQHashState`):**
   - Chooses a prime field modulus `p > max (2 * N) ((r + 1) * (U + 1) * N ^ 2)` via Bertrand's
     postulate and proves exact simulation (`pqHashRun_exact`) between running polynomial evaluations
     `pqPolyEval p M α` over `ZMod p` and exact `Algorithm 1` (`pqCheckRun`).
2. **Bounded `1`-Pass Streaming Recognizer (`pqStreamAlg`):**
   - Stores bounded `SUB-CHECK` block buffers (`O(B log U)` bits) together with `O(r (log U + log N))`
     bits for `f`, `yAtF`, `zAtF ∈ [-N, N]`, and `3` `ZMod p` fingerprints (`pqStreamRep_card_eq`,
     `pqStreamBits_le`: `pqStreamBits U N ≤ 36 * Nat.sqrt N * (clog₂(U+2) + clog₂(N+2) + 1)`).
   - Proves exact prefix simulation (`pqStreamRun_inv`), zero false negatives (`0` completeness
     error), and `< 1 / N ^ 2` false-positive error (`thm_4_5_pq_streaming_ub`) via
     `SchwartzZippelPIT.schwartz_zippel_zero_count_le`.
-/

set_option autoImplicit false

namespace PNP.CCK10PQStreamingUpperBoundTheorem

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.CCK10DyckAndPriorityQueueStreamingTheorem
open PNP.CCK10PQStreamingCheckTheorem
open PNP.SchwartzZippelPIT

private theorem ite_tt {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [eq_true h, ↓reduceIte]

private theorem ite_ff {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp only [eq_false h, ↓reduceIte]

section PQStreamingUpperBound

/-- Block length `B := max 1 ⌊√N⌋` for partitioning `N`-length `PQ` streams (`CCK10` §4.1). -/
def pqBlockLen (N : Nat) : Nat :=
  max 1 (Nat.sqrt N)

/-- Number of sub-blocks `⌈N / pqBlockLen N⌉`. -/
def pqNumBlocks (N : Nat) : Nat :=
  (N + pqBlockLen N - 1) / pqBlockLen N

/-- Number of `PQ-CHECK` epochs `r := 2 * pqNumBlocks N + 2` (with empty padding epochs `0` and
`r - 1` so `ValidEpochForm` holds cleanly across any flushed block sequence). -/
def pqNumEpochs (N : Nat) : Nat :=
  2 * pqNumBlocks N + 2

instance pqNumEpochs_neZero (N : Nat) : NeZero (pqNumEpochs N) :=
  ⟨by unfold pqNumEpochs; omega⟩

/-- Lower threshold for the prime field modulus `p > max (2 * N) ((r + 1) * (U + 1) * N ^ 2)`. -/
def pqHashPrimeBound (U N : Nat) : Nat :=
  max (2 * N + 1) ((pqNumEpochs N + 1) * (U + 1) * max 1 (N ^ 2))

private theorem pqHashPrimeBound_pos (U N : Nat) : 0 < pqHashPrimeBound U N := by
  unfold pqHashPrimeBound
  exact lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)

/-- Prime field modulus `p > pqHashPrimeBound U N` chosen via Bertrand's postulate. -/
noncomputable def pqHashPrime (U N : Nat) : Nat :=
  (Nat.bertrand (pqHashPrimeBound U N) (pqHashPrimeBound_pos U N).ne').choose

/-- `pqHashPrime U N` is prime. -/
theorem pqHashPrime_prime (U N : Nat) : Nat.Prime (pqHashPrime U N) :=
  (Nat.bertrand (pqHashPrimeBound U N) (pqHashPrimeBound_pos U N).ne').choose_spec.1

instance pqHashPrime_fact (U N : Nat) : Fact (Nat.Prime (pqHashPrime U N)) :=
  ⟨pqHashPrime_prime U N⟩

/-- `pqHashPrime U N` strictly exceeds `pqHashPrimeBound U N`. -/
theorem pqHashPrime_gt (U N : Nat) : pqHashPrimeBound U N < pqHashPrime U N :=
  (Nat.bertrand (pqHashPrimeBound U N) (pqHashPrimeBound_pos U N).ne').choose_spec.2.1

/-- `pqHashPrime U N` is at most `2 * pqHashPrimeBound U N`. -/
theorem pqHashPrime_le (U N : Nat) : pqHashPrime U N ≤ 2 * pqHashPrimeBound U N :=
  (Nat.bertrand (pqHashPrimeBound U N) (pqHashPrimeBound_pos U N).ne').choose_spec.2.2

/-- Polynomial evaluation over `ZMod p` of an `r × (U + 1)` integer matrix at `α : ZMod p`. -/
def pqPolyEval {r U : Nat} (p : Nat) (M : Fin r → Fin (U + 1) → Int) (α : ZMod p) : ZMod p :=
  ∑ k : Fin r, ∑ u : Fin (U + 1), (M k u : ZMod p) * α ^ (k.1 * (U + 1) + u.1)

/-- Small-space `ZMod p` fingerprint state maintaining `f`, boundary entries `(yAtF, zAtF)`,
and running polynomial evaluations `(hx, hy, hz)` of `(X, Y, Z)`. -/
structure PQHashState (r U p : Nat) : Type where
  -- Current threshold vector `f[k] ≤ U`.
  f : Fin r → Nat
  -- Tracked `Y[k, f[k]]`.
  yAtF : Fin r → Int
  -- Tracked `Z[k, f[k]]`.
  zAtF : Fin r → Int
  -- Polynomial fingerprint of matrix `X`.
  hx : ZMod p
  -- Polynomial fingerprint of matrix `Y`.
  hy : ZMod p
  -- Polynomial fingerprint of matrix `Z`.
  hz : ZMod p

/-- Initial small-space `PQHashState` matching `pqCheckInit r U`. -/
def pqHashInit (r U p : Nat) : PQHashState r U p :=
  { f := fun _ => 0, yAtF := fun _ => 0, zAtF := fun _ => 0, hx := 0, hy := 0, hz := 0 }

/-- Single tagged-operation update of `PQHashState` evaluated at coin `α : ZMod p`. -/
def pqHashStep {r U p : Nat} [NeZero r] (α : ZMod p) (st : PQHashState r U p) :
    Fin r × Bool × Nat → PQHashState r U p
  | (i, false, u) =>
      if _ : u ≤ U then
        let ℓ := findMinEpoch st.f u
        let αpow : ZMod p := α ^ (ℓ.1 * (U + 1) + u)
        let dz : Int :=
          if u = st.f ℓ then max (st.yAtF ℓ + 1) (st.zAtF ℓ) - st.zAtF ℓ else 1
        { f := fun k => if k.1 < i.1 then max u (st.f k) else st.f k
          yAtF := fun k =>
            if k = ℓ then if u = st.f ℓ then st.yAtF ℓ + 1 else 1
            else if k.1 < i.1 ∧ st.f k < u then 0
            else st.yAtF k
          zAtF := fun k =>
            if k = ℓ then if u = st.f ℓ then max (st.yAtF ℓ + 1) (st.zAtF ℓ) else 1
            else if k.1 < i.1 ∧ st.f k < u then 0
            else st.zAtF k
          hx := st.hx
          hy := st.hy + αpow
          hz := st.hz + (dz : ZMod p) * αpow }
      else st
  | (_, true, u) =>
      if _ : u ≤ U then
        let ℓ := findMinEpoch st.f u
        let αpow : ZMod p := α ^ (ℓ.1 * (U + 1) + u)
        { f := st.f
          yAtF := fun k => if k = ℓ ∧ st.f ℓ = u then st.yAtF ℓ - 1 else st.yAtF k
          zAtF := st.zAtF
          hx := if st.f ℓ < u then st.hx + αpow else st.hx
          hy := if st.f ℓ = u then st.hy - αpow else st.hy
          hz := st.hz }
      else st

/-- Runs `pqHashStep` across a list of tagged operations. -/
def pqHashRun {r U p : Nat} [NeZero r] (α : ZMod p) (st : PQHashState r U p)
    (ops : List (Fin r × Bool × Nat)) : PQHashState r U p :=
  ops.foldl (pqHashStep α) st

/-- `pqHashRun` distributes over operation list concatenation. -/
theorem pqHashRun_append {r U p : Nat} [NeZero r] (α : ZMod p) (st : PQHashState r U p)
    (ops₁ ops₂ : List (Fin r × Bool × Nat)) :
    pqHashRun α st (ops₁ ++ ops₂) = pqHashRun α (pqHashRun α st ops₁) ops₂ :=
  List.foldl_append

private theorem pqCheckRun_freeze_zero {U r : Nat} [NeZero r] (epochs : Fin r → Epoch)
    (hform : ValidEpochForm U r epochs) :
    ∀ (pref suff : List (Fin r × Bool × Nat)),
      taggedOps epochs = pref ++ suff →
      ∀ (k : Fin r) (uFin : Fin (U + 1)),
        (pqCheckRun (pqCheckInit r U) pref).f k < uFin.1 →
        (pqCheckRun (pqCheckInit r U) pref).Y k uFin = 0 ∧
        (pqCheckRun (pqCheckInit r U) pref).Z k uFin = 0 := by
  have hkeys := taggedOps_all_keys epochs hform
  intro pref
  induction pref using List.reverseRecOn with
  | nil =>
    intro _ _ _ _ _; simp [pqCheckInit]
  | append_singleton pref₀ op ih =>
    intro suff hsplit k uFin hfk
    have hsplit₀ : taggedOps epochs = pref₀ ++ op :: suff := by
      simpa [List.append_assoc] using hsplit
    have hp₀_keys : ∀ o ∈ pref₀, o.2.2 ≤ U := fun o ho =>
      (hkeys o (by rw [hsplit₀]; exact List.mem_append_left _ ho)).2
    have ih₀ := ih (op :: suff) hsplit₀
    rw [pqCheckRun_append, pqCheckRun]
    dsimp only [List.foldl_cons, List.foldl_nil]
    rcases op with ⟨i, isIns, v⟩
    have hvU : v ≤ U := (hkeys (i, isIns, v) (by rw [hsplit]; simp)).2
    cases isIns with
    | true =>
      have hstep_pq : pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, true, v)]) =
          pqCheckStep (pqCheckRun (pqCheckInit r U) pref₀) (i, true, v) := by
        rw [pqCheckRun_append]; rfl
      rw [hstep_pq] at hfk
      have hf_eq : (pqCheckStep (pqCheckRun (pqCheckInit r U) pref₀) (i, true, v)).f k =
          (pqCheckRun (pqCheckInit r U) pref₀).f k := by
        simp [pqCheckStep, hvU]
      rw [hf_eq] at hfk
      obtain ⟨ihY, ihZ⟩ := ih₀ k uFin hfk
      simp only [pqCheckStep, hvU, ↓reduceDIte]
      split_ifs with hhit
      · exfalso
        have hf_lt : (pqCheckRun (pqCheckInit r U) pref₀).f k < uFin.1 := hfk
        rw [hhit.1, hhit.2.1, hhit.2.2] at hf_lt
        exact Nat.lt_irrefl v hf_lt
      · exact ⟨ihY, ihZ⟩
    | false =>
      have hℓ := (taggedOps_ext_findMin_lt epochs hform hsplit₀ hp₀_keys).1
      have hstep_pq : pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, v)]) =
          pqCheckStep (pqCheckRun (pqCheckInit r U) pref₀) (i, false, v) := by
        rw [pqCheckRun_append]; rfl
      have hfk₀ : (pqCheckRun (pqCheckInit r U) pref₀).f k < uFin.1 := by
        rw [hstep_pq] at hfk
        refine lt_of_le_of_lt ?_ hfk
        simp only [pqCheckStep, hvU, ↓reduceDIte]
        split_ifs
        · exact le_max_right _ _
        · exact le_rfl
      obtain ⟨ihY, ihZ⟩ := ih₀ k uFin hfk₀
      simp only [pqCheckStep, hvU, ↓reduceDIte]
      split_ifs with hhit
      · exfalso
        have hk_lt : k.1 < i.1 := by rw [hhit.1]; exact hℓ
        have hfk' := hfk
        rw [hstep_pq] at hfk'
        simp only [pqCheckStep, hvU, ↓reduceDIte, hk_lt, ↓reduceIte] at hfk'
        rw [hhit.2] at hfk'
        exact Nat.not_le.mpr hfk' (le_max_left v _)
      · exact ⟨ihY, ihZ⟩

private theorem pqPolyEval_update_add {r U : Nat} (p : Nat)
    (M : Fin r → Fin (U + 1) → Int) (k₀ : Fin r) (u₀ : Fin (U + 1)) (δ : Int) (α : ZMod p) :
    pqPolyEval p (fun k u => if k = k₀ ∧ u = u₀ then M k u + δ else M k u) α =
      pqPolyEval p M α + (δ : ZMod p) * α ^ (k₀.1 * (U + 1) + u₀.1) := by
  unfold pqPolyEval
  have hterm : ∀ k : Fin r, ∑ u : Fin (U + 1),
      ((if k = k₀ ∧ u = u₀ then M k u + δ else M k u : Int) : ZMod p) *
        α ^ (k.1 * (U + 1) + u.1) =
      (∑ u : Fin (U + 1), (M k u : ZMod p) * α ^ (k.1 * (U + 1) + u.1)) +
        if k = k₀ then (δ : ZMod p) * α ^ (k₀.1 * (U + 1) + u₀.1) else 0 := fun k => by
    by_cases hk : k = k₀
    · subst hk
      have hinner : ∀ u : Fin (U + 1),
          ((if k = k ∧ u = u₀ then M k u + δ else M k u : Int) : ZMod p) *
            α ^ (k.1 * (U + 1) + u.1) =
          (M k u : ZMod p) * α ^ (k.1 * (U + 1) + u.1) +
            if u = u₀ then (δ : ZMod p) * α ^ (k.1 * (U + 1) + u₀.1) else 0 := fun u => by
        by_cases hu : u = u₀
        · subst hu; simp [Int.cast_add, add_mul]
        · simp [hu]
      rw [Finset.sum_congr rfl fun u _ => hinner u, Finset.sum_add_distrib]
      simp
    · simp only [hk, false_and, ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib]
  simp

private theorem pqCheckRun_f_le_U {r U : Nat} [NeZero r] :
    ∀ (l : List (Fin r × Bool × Nat)) (_ : ∀ op ∈ l, op.2.2 ≤ U)
      (st : PQCheckState r U) (_ : ∀ k, st.f k ≤ U) (k : Fin r),
      (pqCheckRun st l).f k ≤ U := by
  intro l
  induction l with
  | nil => intro _ st hf k; exact hf k
  | cons op l ih =>
    intro hl st hf k
    simp only [pqCheckRun, List.foldl_cons]
    apply ih (fun o ho => hl o (List.mem_cons_of_mem _ ho))
    intro j
    rcases op with ⟨i, b, u⟩
    have hu : u ≤ U := hl _ (List.mem_cons_self ..)
    cases b <;> simp only [pqCheckStep, hu, ↓reduceDIte]
    · split_ifs
      · exact max_le hu (hf j)
      · exact hf j
    · exact hf j

private theorem pqHashRun_exact {U r p : Nat} [NeZero r] (epochs : Fin r → Epoch)
    (hform : ValidEpochForm U r epochs) (α : ZMod p) :
    ∀ (pref suff : List (Fin r × Bool × Nat)) (hsplit : taggedOps epochs = pref ++ suff),
      let pqst := pqCheckRun (pqCheckInit r U) pref
      let hst := pqHashRun α (pqHashInit r U p) pref
      hst.f = pqst.f ∧
      (∀ k : Fin r, hst.yAtF k = pqst.Y k ⟨pqst.f k, Nat.lt_succ_of_le
        (pqCheckRun_f_le_U pref (fun o ho => ((taggedOps_all_keys epochs hform) o
          (by rw [hsplit]; exact List.mem_append_left _ ho)).2)
          (pqCheckInit r U) (fun _ => Nat.zero_le U) k)⟩) ∧
      (∀ k : Fin r, hst.zAtF k = pqst.Z k ⟨pqst.f k, Nat.lt_succ_of_le
        (pqCheckRun_f_le_U pref (fun o ho => ((taggedOps_all_keys epochs hform) o
          (by rw [hsplit]; exact List.mem_append_left _ ho)).2)
          (pqCheckInit r U) (fun _ => Nat.zero_le U) k)⟩) ∧
      hst.hx = pqPolyEval p pqst.X α ∧
      hst.hy = pqPolyEval p pqst.Y α ∧
      hst.hz = pqPolyEval p pqst.Z α := by
  have hkeys := taggedOps_all_keys epochs hform
  intro pref
  induction pref using List.reverseRecOn with
  | nil =>
    intro _ _
    simp [pqHashRun, pqCheckRun, pqHashInit, pqCheckInit, pqPolyEval]
  | append_singleton pref₀ op ih =>
    intro suff hsplit
    have hsplit₀ : taggedOps epochs = pref₀ ++ op :: suff := by
      simpa [List.append_assoc] using hsplit
    have hp₀_keys : ∀ o ∈ pref₀, o.2.2 ≤ U := fun o ho =>
      (hkeys o (by rw [hsplit₀]; exact List.mem_append_left _ ho)).2
    have hpre_keys : ∀ o ∈ pref₀ ++ [op], o.2.2 ≤ U := fun o ho =>
      (hkeys o (by rw [hsplit]; exact List.mem_append_left _ ho)).2
    have hf₀_le : ∀ k : Fin r, (pqCheckRun (pqCheckInit r U) pref₀).f k ≤ U :=
      pqCheckRun_f_le_U pref₀ hp₀_keys (pqCheckInit r U) (fun _ => Nat.zero_le U)
    have hf₁_le : ∀ k : Fin r, (pqCheckRun (pqCheckInit r U) (pref₀ ++ [op])).f k ≤ U :=
      pqCheckRun_f_le_U (pref₀ ++ [op]) hpre_keys (pqCheckInit r U) (fun _ => Nat.zero_le U)
    obtain ⟨ih_f, ih_y, ih_z, ih_hx, ih_hy, ih_hz⟩ := ih (op :: suff) hsplit₀
    have hlast₀ := pqCheckRun_prefix_has_zero pref₀ hp₀_keys
    let pq₀ := pqCheckRun (pqCheckInit r U) pref₀
    let hs₀ := pqHashRun α (pqHashInit r U p) pref₀
    have hf_eq0 : hs₀.f = pq₀.f := ih_f
    have ih_y' : ∀ k : Fin r, hs₀.yAtF k = pq₀.Y k ⟨pq₀.f k, Nat.lt_succ_of_le (hf₀_le k)⟩ := ih_y
    have ih_z' : ∀ k : Fin r, hs₀.zAtF k = pq₀.Z k ⟨pq₀.f k, Nat.lt_succ_of_le (hf₀_le k)⟩ := ih_z
    have ih_hx' : hs₀.hx = pqPolyEval p pq₀.X α := ih_hx
    have ih_hy' : hs₀.hy = pqPolyEval p pq₀.Y α := ih_hy
    have ih_hz' : hs₀.hz = pqPolyEval p pq₀.Z α := ih_hz
    have hst_pq : pqCheckRun (pqCheckInit r U) (pref₀ ++ [op]) = pqCheckStep pq₀ op := by
      rw [pqCheckRun_append]; rfl
    have hst_hs : pqHashRun α (pqHashInit r U p) (pref₀ ++ [op]) = pqHashStep α hs₀ op := by
      rw [pqHashRun_append]; rfl
    rcases op with ⟨i, isIns, u⟩
    have huU : u ≤ U := (hkeys (i, isIns, u) (by rw [hsplit]; simp)).2
    let uFin : Fin (U + 1) := ⟨u, Nat.lt_succ_of_le huU⟩
    cases isIns with
    | true =>
      have hℓ_eq : findMinEpoch hs₀.f u = findMinEpoch pq₀.f u := by rw [hf_eq0]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hst_hs, hst_pq]; simp [pqHashStep, pqCheckStep, huU, hf_eq0]
      · intro k
        rw [hst_hs]
        simp only [pqHashStep, huU, ↓reduceDIte, hf_eq0]
        have hY_step : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, true, u)])).Y k
            ⟨(pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, true, u)])).f k,
              Nat.lt_succ_of_le (hf₁_le k)⟩ =
            (pqCheckStep pq₀ (i, true, u)).Y k ⟨pq₀.f k, Nat.lt_succ_of_le (hf₀_le k)⟩ := by
          simp only [hst_pq, pqCheckStep, huU, ↓reduceDIte]
        by_cases hk : k = findMinEpoch pq₀.f u
        · subst hk
          rw [hY_step, ih_y' (findMinEpoch pq₀.f u)]
          simp only [pqCheckStep, huU, ↓reduceDIte]
          by_cases hfu : pq₀.f (findMinEpoch pq₀.f u) = u
          · simp [hfu]
          · simp [hfu]
        · rw [hY_step, ih_y' k]
          simp only [pqCheckStep, huU, ↓reduceDIte, hk]
          simp
      · intro k
        rw [hst_hs]
        simp only [pqHashStep, huU, ↓reduceDIte]
        have hZ_step : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, true, u)])).Z k
            ⟨(pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, true, u)])).f k,
              Nat.lt_succ_of_le (hf₁_le k)⟩ =
            pq₀.Z k ⟨pq₀.f k, Nat.lt_succ_of_le (hf₀_le k)⟩ := by
          simp only [hst_pq, pqCheckStep, huU, ↓reduceDIte]
        rw [hZ_step]
        exact ih_z' k
      · rw [hst_hs, hst_pq]
        simp only [pqHashStep, pqCheckStep, huU, ↓reduceDIte, hf_eq0]
        by_cases hlt : pq₀.f (findMinEpoch pq₀.f u) < u
        · rw [ite_tt hlt, ih_hx']
          have hupd : pqPolyEval p (fun k v =>
              if k = findMinEpoch pq₀.f u ∧ v = uFin ∧ pq₀.f (findMinEpoch pq₀.f u) < u then
                pq₀.X k v + 1 else pq₀.X k v) α =
              pqPolyEval p (fun k v =>
                if k = findMinEpoch pq₀.f u ∧ v = uFin then pq₀.X k v + 1 else pq₀.X k v) α := by
            congr 1; funext k v
            by_cases hk : k = findMinEpoch pq₀.f u <;> by_cases hv : v = uFin <;>
              simp [hk, hv, hlt]
          change pqPolyEval p pq₀.X α + α ^ (↑(findMinEpoch pq₀.f u) * (U + 1) + u) =
            pqPolyEval p (fun k v =>
              if k = findMinEpoch pq₀.f u ∧ v = uFin ∧ pq₀.f (findMinEpoch pq₀.f u) < u then
                pq₀.X k v + 1 else pq₀.X k v) α
          rw [hupd, pqPolyEval_update_add]
          simp [uFin, Int.cast_one, one_mul]
        · rw [ite_ff hlt, ih_hx']
          congr 1; funext k v; simp [hlt]
      · rw [hst_hs, hst_pq]
        simp only [pqHashStep, pqCheckStep, huU, ↓reduceDIte, hf_eq0]
        by_cases heq : pq₀.f (findMinEpoch pq₀.f u) = u
        · rw [ite_tt heq, ih_hy']
          have hupd : pqPolyEval p (fun k v =>
              if k = findMinEpoch pq₀.f u ∧ v = uFin ∧ pq₀.f (findMinEpoch pq₀.f u) = u then
                pq₀.Y k v - 1 else pq₀.Y k v) α =
              pqPolyEval p (fun k v =>
                if k = findMinEpoch pq₀.f u ∧ v = uFin then pq₀.Y k v + (-1) else pq₀.Y k v) α := by
            congr 1; funext k v
            by_cases hk : k = findMinEpoch pq₀.f u <;> by_cases hv : v = uFin <;>
              simp [hk, hv, heq, sub_eq_add_neg]
          change pqPolyEval p pq₀.Y α - α ^ (↑(findMinEpoch pq₀.f u) * (U + 1) + u) =
            pqPolyEval p (fun k v =>
              if k = findMinEpoch pq₀.f u ∧ v = uFin ∧ pq₀.f (findMinEpoch pq₀.f u) = u then
                pq₀.Y k v - 1 else pq₀.Y k v) α
          rw [hupd, pqPolyEval_update_add]
          simp [uFin, Int.cast_neg, Int.cast_one, sub_eq_add_neg]
        · rw [ite_ff heq, ih_hy']
          congr 1; funext k v; simp [heq]
      · rw [hst_hs, hst_pq]
        simp only [pqHashStep, pqCheckStep, huU, ↓reduceDIte]
        exact ih_hz'
    | false =>
      have hℓ_lt : (findMinEpoch pq₀.f u).1 < i.1 :=
        (taggedOps_ext_findMin_lt epochs hform hsplit₀ hp₀_keys).1
      have hhex_u : ∃ j : Fin r, pq₀.f j ≤ u :=
        ⟨⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩, by rw [hlast₀]; exact Nat.zero_le _⟩
      have hfℓ_le : pq₀.f (findMinEpoch pq₀.f u) ≤ u := findMinEpoch_le pq₀.f u hhex_u
      have hℓ_eq : findMinEpoch hs₀.f u = findMinEpoch pq₀.f u := by rw [hf_eq0]
      have hfrz := fun k u' h => pqCheckRun_freeze_zero epochs hform pref₀ ((i, false, u) :: suff) hsplit₀ k u' h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hst_hs, hst_pq]; simp [pqHashStep, pqCheckStep, huU, hf_eq0]
      · intro k
        have hY_step : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k ≤ U := hf₁_le k
        rw [hst_hs]
        simp only [pqHashStep, huU, ↓reduceDIte, hf_eq0]
        have hfpq : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k =
            if k.1 < i.1 then max u (pq₀.f k) else pq₀.f k := by
          rw [hst_pq]; simp [pqCheckStep, huU]
        have hY_pq : ∀ u' : Fin (U + 1),
            (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).Y k u' =
            if k = findMinEpoch pq₀.f u ∧ u' = uFin then
              pq₀.Y (findMinEpoch pq₀.f u) uFin + 1 else pq₀.Y k u' := fun u' => by
          rw [hst_pq]; simp [pqCheckStep, huU, uFin]
        rw [hY_pq]
        by_cases hkℓ : k = findMinEpoch pq₀.f u
        · subst hkℓ
          have hf'_k : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f
              (findMinEpoch pq₀.f u) = u := by
            rw [hfpq]; simp only [hℓ_lt, ↓reduceIte, max_eq_left hfℓ_le]
          have hfin_eq : (⟨(pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f
              (findMinEpoch pq₀.f u), Nat.lt_succ_of_le hY_step⟩ : Fin (U + 1)) = uFin :=
            Fin.ext hf'_k
          simp only [hfin_eq, and_self, ↓reduceIte]
          by_cases hu_f : u = pq₀.f (findMinEpoch pq₀.f u)
          · have hfin_old : (⟨pq₀.f (findMinEpoch pq₀.f u),
                Nat.lt_succ_of_le (hf₀_le (findMinEpoch pq₀.f u))⟩ : Fin (U + 1)) = uFin :=
              Fin.ext hu_f.symm
            rw [ite_tt hu_f, ih_y' (findMinEpoch pq₀.f u), hfin_old]
          · have hlt_f : pq₀.f (findMinEpoch pq₀.f u) < u := lt_of_le_of_ne hfℓ_le (Ne.symm hu_f)
            rw [ite_ff hu_f, (hfrz (findMinEpoch pq₀.f u) uFin hlt_f).1]; ring
        · simp only [hkℓ, false_and, ↓reduceIte]
          by_cases hjump : k.1 < i.1 ∧ pq₀.f k < u
          · have hf'_k : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k = u := by
              rw [hfpq, ite_tt hjump.1, max_eq_left hjump.2.le]
            have hfin_eq : (⟨(pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k,
                Nat.lt_succ_of_le hY_step⟩ : Fin (U + 1)) = uFin := Fin.ext hf'_k
            simp only [hjump, hfin_eq]
            exact (hfrz k uFin hjump.2).1.symm
          · have hf_same : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k = pq₀.f k := by
              rw [hfpq]
              by_cases hki : k.1 < i.1
              · have hle : u ≤ pq₀.f k := Nat.le_of_not_lt fun h => hjump ⟨hki, h⟩
                rw [ite_tt hki, max_eq_right hle]
              · rw [ite_ff hki]
            have hfin_eq : (⟨(pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k,
                Nat.lt_succ_of_le hY_step⟩ : Fin (U + 1)) =
                ⟨pq₀.f k, Nat.lt_succ_of_le (hf₀_le k)⟩ := Fin.ext hf_same
            simp only [hjump, hfin_eq]
            exact ih_y' k
      · intro k
        have hZ_step : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k ≤ U := hf₁_le k
        rw [hst_hs]
        simp only [pqHashStep, huU, ↓reduceDIte, hf_eq0]
        have hfpq : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k =
            if k.1 < i.1 then max u (pq₀.f k) else pq₀.f k := by
          rw [hst_pq]; simp [pqCheckStep, huU]
        have hZ_pq : ∀ u' : Fin (U + 1),
            (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).Z k u' =
            if k = findMinEpoch pq₀.f u ∧ u' = uFin then
              max (pq₀.Y (findMinEpoch pq₀.f u) uFin + 1) (pq₀.Z (findMinEpoch pq₀.f u) uFin)
            else pq₀.Z k u' := fun u' => by
          rw [hst_pq]; simp [pqCheckStep, huU, uFin]
        rw [hZ_pq]
        by_cases hkℓ : k = findMinEpoch pq₀.f u
        · subst hkℓ
          have hf'_k : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f
              (findMinEpoch pq₀.f u) = u := by
            rw [hfpq]; simp only [hℓ_lt, ↓reduceIte, max_eq_left hfℓ_le]
          have hfin_eq : (⟨(pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f
              (findMinEpoch pq₀.f u), Nat.lt_succ_of_le hZ_step⟩ : Fin (U + 1)) = uFin :=
            Fin.ext hf'_k
          simp only [hfin_eq, and_self, ↓reduceIte]
          by_cases hu_f : u = pq₀.f (findMinEpoch pq₀.f u)
          · have hfin_old : (⟨pq₀.f (findMinEpoch pq₀.f u),
                Nat.lt_succ_of_le (hf₀_le (findMinEpoch pq₀.f u))⟩ : Fin (U + 1)) = uFin :=
              Fin.ext hu_f.symm
            rw [ite_tt hu_f, ih_y' (findMinEpoch pq₀.f u), ih_z' (findMinEpoch pq₀.f u), hfin_old]
          · have hlt_f : pq₀.f (findMinEpoch pq₀.f u) < u := lt_of_le_of_ne hfℓ_le (Ne.symm hu_f)
            rw [ite_ff hu_f, (hfrz (findMinEpoch pq₀.f u) uFin hlt_f).1,
              (hfrz (findMinEpoch pq₀.f u) uFin hlt_f).2]
            simp
        · simp only [hkℓ, false_and, ↓reduceIte]
          by_cases hjump : k.1 < i.1 ∧ pq₀.f k < u
          · have hf'_k : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k = u := by
              rw [hfpq, ite_tt hjump.1, max_eq_left hjump.2.le]
            have hfin_eq : (⟨(pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k,
                Nat.lt_succ_of_le hZ_step⟩ : Fin (U + 1)) = uFin := Fin.ext hf'_k
            simp only [hjump, hfin_eq]
            exact (hfrz k uFin hjump.2).2.symm
          · have hf_same : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k = pq₀.f k := by
              rw [hfpq]
              by_cases hki : k.1 < i.1
              · have hle : u ≤ pq₀.f k := Nat.le_of_not_lt fun h => hjump ⟨hki, h⟩
                rw [ite_tt hki, max_eq_right hle]
              · rw [ite_ff hki]
            have hfin_eq : (⟨(pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, u)])).f k,
                Nat.lt_succ_of_le hZ_step⟩ : Fin (U + 1)) =
                ⟨pq₀.f k, Nat.lt_succ_of_le (hf₀_le k)⟩ := Fin.ext hf_same
            simp only [hjump, hfin_eq]
            exact ih_z' k
      · rw [hst_hs, hst_pq]
        simp only [pqHashStep, pqCheckStep, huU, ↓reduceDIte]
        exact ih_hx'
      · rw [hst_hs, hst_pq]
        simp only [pqHashStep, pqCheckStep, huU, ↓reduceDIte]
        rw [hℓ_eq, ih_hy']
        have hupd : pqPolyEval p (fun k v =>
            if k = findMinEpoch pq₀.f u ∧ v = uFin then
              pq₀.Y (findMinEpoch pq₀.f u) uFin + 1 else pq₀.Y k v) α =
            pqPolyEval p (fun k v =>
              if k = findMinEpoch pq₀.f u ∧ v = uFin then pq₀.Y k v + 1 else pq₀.Y k v) α := by
          congr 1; funext k v
          by_cases hk : k = findMinEpoch pq₀.f u <;> by_cases hv : v = uFin <;>
            simp [hk, hv]
        rw [hupd, pqPolyEval_update_add]
        simp [uFin, Int.cast_one, one_mul]
      · rw [hst_hs, hst_pq]
        simp only [pqHashStep, pqCheckStep, huU, ↓reduceDIte, hf_eq0, ih_hz']
        let dz := if u = pq₀.f (findMinEpoch pq₀.f u) then
          max (hs₀.yAtF (findMinEpoch pq₀.f u) + 1) (hs₀.zAtF (findMinEpoch pq₀.f u)) -
            hs₀.zAtF (findMinEpoch pq₀.f u) else 1
        have hdz_eq : max (pq₀.Y (findMinEpoch pq₀.f u) uFin + 1)
            (pq₀.Z (findMinEpoch pq₀.f u) uFin) =
            pq₀.Z (findMinEpoch pq₀.f u) uFin + dz := by
          dsimp only [dz]
          by_cases hu_f : u = pq₀.f (findMinEpoch pq₀.f u)
          · have hfin_old : (⟨pq₀.f (findMinEpoch pq₀.f u),
                Nat.lt_succ_of_le (hf₀_le _)⟩ : Fin (U + 1)) = uFin := Fin.ext hu_f.symm
            rw [ite_tt hu_f, ih_y' _, ih_z' _, hfin_old]; ring
          · have hlt_f : pq₀.f (findMinEpoch pq₀.f u) < u := lt_of_le_of_ne hfℓ_le (Ne.symm hu_f)
            rw [ite_ff hu_f, (hfrz _ uFin hlt_f).1, (hfrz _ uFin hlt_f).2]; simp
        have hupd : pqPolyEval p (fun k v =>
            if k = findMinEpoch pq₀.f u ∧ v = uFin then
              max (pq₀.Y (findMinEpoch pq₀.f u) uFin + 1) (pq₀.Z (findMinEpoch pq₀.f u) uFin)
            else pq₀.Z k v) α =
            pqPolyEval p (fun k v =>
              if k = findMinEpoch pq₀.f u ∧ v = uFin then pq₀.Z k v + dz else pq₀.Z k v) α := by
          congr 1; funext k v
          by_cases hk : k = findMinEpoch pq₀.f u <;> by_cases hv : v = uFin
          · subst hk hv; simp [hdz_eq]
          · simp [hk, hv]
          · simp [hk, hv]
          · simp [hk, hv]
        rw [hupd, pqPolyEval_update_add]

private theorem pqCheckRun_entry_bounds {r U : Nat} [NeZero r] :
    ∀ (l : List (Fin r × Bool × Nat)) (st : PQCheckState r U) (B : Nat),
      (∀ k u, -(B : Int) ≤ st.X k u ∧ st.X k u ≤ B ∧
        -(B : Int) ≤ st.Y k u ∧ st.Y k u ≤ B ∧ 0 ≤ st.Z k u ∧ st.Z k u ≤ B) →
      ∀ k u,
        -(B + l.length : Int) ≤ (pqCheckRun st l).X k u ∧
        (pqCheckRun st l).X k u ≤ B + l.length ∧
        -(B + l.length : Int) ≤ (pqCheckRun st l).Y k u ∧
        (pqCheckRun st l).Y k u ≤ B + l.length ∧
        0 ≤ (pqCheckRun st l).Z k u ∧
        (pqCheckRun st l).Z k u ≤ B + l.length := by
  intro l
  induction l with
  | nil => intro st B h k u; simpa using h k u
  | cons op l ih =>
    intro st B h k u
    simp only [pqCheckRun, List.foldl_cons, List.length_cons]
    have hstep : ∀ k' u',
        -(B + 1 : Int) ≤ (pqCheckStep st op).X k' u' ∧
        (pqCheckStep st op).X k' u' ≤ B + 1 ∧
        -(B + 1 : Int) ≤ (pqCheckStep st op).Y k' u' ∧
        (pqCheckStep st op).Y k' u' ≤ B + 1 ∧
        0 ≤ (pqCheckStep st op).Z k' u' ∧
        (pqCheckStep st op).Z k' u' ≤ B + 1 := fun k' u' => by
      have hk' := h k' u'
      rcases op with ⟨i, b, v⟩
      cases b with
      | true =>
        by_cases hv : v ≤ U
        · simp only [pqCheckStep, hv, ↓reduceDIte]
          split_ifs <;> have hℓ := h (findMinEpoch st.f v) ⟨v, Nat.lt_succ_of_le hv⟩ <;> omega
        · simp only [pqCheckStep, hv, ↓reduceDIte]; omega
      | false =>
        by_cases hv : v ≤ U
        · simp only [pqCheckStep, hv, ↓reduceDIte]
          have hℓ := h (findMinEpoch st.f v) ⟨v, Nat.lt_succ_of_le hv⟩
          split_ifs <;> omega
        · simp only [pqCheckStep, hv, ↓reduceDIte]; omega
    have hrec := ih (pqCheckStep st op) (B + 1) hstep k u
    have hlen : ((B + 1 : Nat) : Int) + (l.length : Int) = (B : Int) + ((l.length + 1 : Nat) : Int) := by
      push_cast; ring
    rw [hlen] at hrec
    exact hrec

/-- Concrete bounded streaming memory representation for `PQ(U)` on `N`-length streams:
tracks stream index `pos`, local failure flag `bad`, bounded `SUB-CHECK` block state,
epoch thresholds `f ≤ U`, shifted entry snapshots `yAtF, zAtF ∈ [-N, N]`, and `ZMod p` hashes. -/
structure PQStreamRep (U N : Nat) : Type where
  -- Current input index in `0..N`.
  pos : Fin (N + 1)
  -- Sticky failure flag if any key is out of `1..U` or `SUB-CHECK` rejects.
  bad : Bool
  -- Bounded `SUB-CHECK` largest unmatched extraction `f ≤ U`.
  scF : Fin (U + 1)
  -- Bounded `SUB-CHECK` largest locally matched key `w ≤ U`.
  scW : Fin (U + 1)
  -- Length of bounded `SUB-CHECK` unmatched extractions `E`.
  scELen : Fin (pqBlockLen N + 1)
  -- Bounded buffer storing `SUB-CHECK` list `E`.
  scE : Fin (pqBlockLen N) → Fin (U + 1)
  -- Length of bounded `SUB-CHECK` unmatched insertions `I`.
  scILen : Fin (pqBlockLen N + 1)
  -- Bounded buffer storing `SUB-CHECK` list `I`.
  scI : Fin (pqBlockLen N) → Fin (U + 1)
  -- Epoch thresholds `f[k] ≤ U`.
  f : Fin (pqNumEpochs N) → Fin (U + 1)
  -- Shifted boundary entry `yAtF[k] + N ∈ 0..2N`.
  yAtF : Fin (pqNumEpochs N) → Fin (2 * N + 1)
  -- Shifted boundary entry `zAtF[k] + N ∈ 0..2N`.
  zAtF : Fin (pqNumEpochs N) → Fin (2 * N + 1)
  -- Fingerprint of `X`.
  hx : ZMod (pqHashPrime U N)
  -- Fingerprint of `Y`.
  hy : ZMod (pqHashPrime U N)
  -- Fingerprint of `Z`.
  hz : ZMod (pqHashPrime U N)

noncomputable instance pqStreamRep_decidableEq (U N : Nat) : DecidableEq (PQStreamRep U N) :=
  Classical.decEq _

/-- Canonical product type isomorphic to `PQStreamRep U N` for exact cardinality computation. -/
abbrev PQStreamCode (U N : Nat) : Type :=
  Fin (N + 1) × Bool ×
    (Fin (U + 1) × Fin (U + 1) ×
      Fin (pqBlockLen N + 1) × (Fin (pqBlockLen N) → Fin (U + 1)) ×
      Fin (pqBlockLen N + 1) × (Fin (pqBlockLen N) → Fin (U + 1))) ×
    ((Fin (pqNumEpochs N) → Fin (U + 1)) ×
      (Fin (pqNumEpochs N) → Fin (2 * N + 1)) ×
      (Fin (pqNumEpochs N) → Fin (2 * N + 1)) ×
      ZMod (pqHashPrime U N) × ZMod (pqHashPrime U N) × ZMod (pqHashPrime U N))

/-- Equivalence between `PQStreamRep U N` and `PQStreamCode U N`. -/
noncomputable def pqStreamRepEquiv (U N : Nat) : PQStreamRep U N ≃ PQStreamCode U N where
  toFun st :=
    (st.pos, st.bad, (st.scF, st.scW, st.scELen, st.scE, st.scILen, st.scI),
      (st.f, st.yAtF, st.zAtF, st.hx, st.hy, st.hz))
  invFun c :=
    { pos := c.1
      bad := c.2.1
      scF := c.2.2.1.1
      scW := c.2.2.1.2.1
      scELen := c.2.2.1.2.2.1
      scE := c.2.2.1.2.2.2.1
      scILen := c.2.2.1.2.2.2.2.1
      scI := c.2.2.1.2.2.2.2.2
      f := c.2.2.2.1
      yAtF := c.2.2.2.2.1
      zAtF := c.2.2.2.2.2.1
      hx := c.2.2.2.2.2.2.1
      hy := c.2.2.2.2.2.2.2.1
      hz := c.2.2.2.2.2.2.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance pqStreamRep_fintype (U N : Nat) : Fintype (PQStreamRep U N) :=
  Fintype.ofEquiv (PQStreamCode U N) (pqStreamRepEquiv U N).symm

/-- Initial `PQStreamRep U N` state corresponding to `pos = 0`, `bad = false`, empty `SUB-CHECK`,
and `pqHashInit`. -/
noncomputable def pqStreamInit (U N : Nat) : PQStreamRep U N :=
  { pos := 0
    bad := false
    scF := 0
    scW := 0
    scELen := 0
    scE := fun _ => 0
    scILen := 0
    scI := fun _ => 0
    f := fun _ => 0
    yAtF := fun _ => ⟨N, by omega⟩
    zAtF := fun _ => ⟨N, by omega⟩
    hx := 0
    hy := 0
    hz := 0 }

noncomputable instance pqStreamRep_nonempty (U N : Nat) : Nonempty (PQStreamRep U N) :=
  ⟨pqStreamInit U N⟩

/-- Exact space complexity in bits for our 1-pass `PQ(U)` streaming algorithm on length-`N`
streams: `⌈log₂ |PQStreamRep U N|⌉`. -/
noncomputable def pqStreamBits (U N : Nat) : Nat :=
  Nat.clog 2 (Fintype.card (PQStreamRep U N))

private theorem pqStreamRep_card_eq (U N : Nat) :
    Fintype.card (PQStreamRep U N) =
      (N + 1) * 2 * ((U + 1) ^ 2 * (pqBlockLen N + 1) ^ 2 * (U + 1) ^ (2 * pqBlockLen N)) *
        ((U + 1) ^ pqNumEpochs N * (2 * N + 1) ^ (2 * pqNumEpochs N) * pqHashPrime U N ^ 3) := by
  rw [Fintype.card_congr (pqStreamRepEquiv U N)]
  simp only [PQStreamCode, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fun, ZMod.card]
  ring

/-- Unpacks the bounded `SUB-CHECK` fields of `PQStreamRep U N` into `SubCheckState`. -/
noncomputable def pqStreamUnpackSC {U N : Nat} (st : PQStreamRep U N) : SubCheckState :=
  { f := st.scF.1
    w := st.scW.1
    E := ((List.finRange (pqBlockLen N)).take st.scELen.1).map fun j => (st.scE j).1
    I := ((List.finRange (pqBlockLen N)).take st.scILen.1).map fun j => (st.scI j).1 }

/-- Unpacks the bounded hash fields of `PQStreamRep U N` into `PQHashState`. -/
noncomputable def pqStreamUnpackHash {U N : Nat} (st : PQStreamRep U N) :
    PQHashState (pqNumEpochs N) U (pqHashPrime U N) :=
  { f := fun k => (st.f k).1
    yAtF := fun k => (st.yAtF k).1 - (N : Int)
    zAtF := fun k => (st.zAtF k).1 - (N : Int)
    hx := st.hx
    hy := st.hy
    hz := st.hz }

private def clampNatFin (M x : Nat) [NeZero M] : Fin M :=
  if h : x < M then ⟨x, h⟩ else 0

private def clampIntFin (N : Nat) (x : Int) : Fin (2 * N + 1) :=
  let v := x + N
  if h : 0 ≤ v ∧ v < 2 * N + 1 then ⟨v.toNat, by omega⟩ else ⟨N, by omega⟩

private def packNatList {B U : Nat} (l : List Nat) : Fin (B + 1) × (Fin B → Fin (U + 1)) :=
  (clampNatFin (B + 1) l.length,
    fun j => match l[j.1]? with
      | none => 0
      | some v => clampNatFin (U + 1) v)

private theorem unpack_packNatList {B U : Nat} (l : List Nat) (hl : l.length ≤ B)
    (hkeys : ∀ v ∈ l, v ≤ U) :
    ((List.finRange B).take (packNatList (B := B) (U := U) l).1.1).map
      (fun j => ((packNatList (B := B) (U := U) l).2 j).1) = l := by
  have hlen : (packNatList (B := B) (U := U) l).1.1 = l.length := by
    simp [packNatList, clampNatFin, Nat.lt_succ_of_le hl]
  refine List.ext_getElem (by simp [hlen, hl]) fun i hi1 hi2 => ?_
  have hi_l : i < l.length := hi2
  simp only [List.getElem_map, List.getElem_take, List.getElem_finRange, packNatList,
    Fin.val_cast]
  have hget : l[i]? = some l[i] := List.getElem?_eq_getElem hi_l
  rw [hget]
  dsimp only
  have hvi : l[i] ≤ U := hkeys l[i] (List.getElem_mem hi_l)
  simp only [clampNatFin, Nat.lt_succ_of_le hvi, ↓reduceDIte]

private theorem clampIntFin_val (N : Nat) (x : Int) (hx1 : -(N : Int) ≤ x) (hx2 : x ≤ N) :
    ((clampIntFin N x).1 : Int) - (N : Int) = x := by
  unfold clampIntFin
  dsimp only
  split_ifs with h
  · have hnn : ((x + N).toNat : Int) = x + N := Int.toNat_of_nonneg h.1
    change ((x + N).toNat : Int) - (N : Int) = x
    omega
  · exfalso; apply h; omega

/-- Packs `(pos, bad, sc, h)` back into `PQStreamRep U N`. -/
noncomputable def pqStreamPack {U N : Nat} (pos : Nat) (bad : Bool) (sc : SubCheckState)
    (h : PQHashState (pqNumEpochs N) U (pqHashPrime U N)) : PQStreamRep U N :=
  let pE := packNatList (B := pqBlockLen N) (U := U) sc.E
  let pI := packNatList (B := pqBlockLen N) (U := U) sc.I
  { pos := clampNatFin (N + 1) pos
    bad := bad
    scF := clampNatFin (U + 1) sc.f
    scW := clampNatFin (U + 1) sc.w
    scELen := pE.1
    scE := pE.2
    scILen := pI.1
    scI := pI.2
    f := fun k => clampNatFin (U + 1) (h.f k)
    yAtF := fun k => clampIntFin N (h.yAtF k)
    zAtF := fun k => clampIntFin N (h.zAtF k)
    hx := h.hx
    hy := h.hy
    hz := h.hz }

private theorem pqStreamPack_unpackSC {U N : Nat} (pos : Nat) (bad : Bool) (sc : SubCheckState)
    (h : PQHashState (pqNumEpochs N) U (pqHashPrime U N))
    (hfU : sc.f ≤ U) (hwU : sc.w ≤ U)
    (hEU : ∀ v ∈ sc.E, v ≤ U) (hIU : ∀ v ∈ sc.I, v ≤ U)
    (hEL : sc.E.length ≤ pqBlockLen N) (hIL : sc.I.length ≤ pqBlockLen N) :
    pqStreamUnpackSC (pqStreamPack (U := U) (N := N) pos bad sc h) = sc := by
  rcases sc with ⟨f, w, E, I⟩
  dsimp only at hfU hwU hEU hIU hEL hIL
  simp only [pqStreamUnpackSC, pqStreamPack, clampNatFin, Nat.lt_succ_of_le hfU,
    Nat.lt_succ_of_le hwU, ↓reduceDIte]
  congr 1
  · exact unpack_packNatList E hEL hEU
  · exact unpack_packNatList I hIL hIU

private theorem pqStreamPack_unpackHash {U N : Nat} (pos : Nat) (bad : Bool) (sc : SubCheckState)
    (h : PQHashState (pqNumEpochs N) U (pqHashPrime U N))
    (hfU : ∀ k, h.f k ≤ U)
    (hyB : ∀ k, -(N : Int) ≤ h.yAtF k ∧ h.yAtF k ≤ N)
    (hzB : ∀ k, -(N : Int) ≤ h.zAtF k ∧ h.zAtF k ≤ N) :
    pqStreamUnpackHash (pqStreamPack (U := U) (N := N) pos bad sc h) = h := by
  rcases h with ⟨f, y, z, hx, hy, hz⟩
  dsimp only at hfU hyB hzB
  simp only [pqStreamUnpackHash, pqStreamPack]
  congr 1
  · funext k; simp [clampNatFin, Nat.lt_succ_of_le (hfU k)]
  · funext k; exact clampIntFin_val N (y k) (hyB k).1 (hyB k).2
  · funext k; exact clampIntFin_val N (z k) (hzB k).1 (hzB k).2

/-- Single streaming step of our 1-pass `PQ(U)` algorithm on `PQStreamRep U N`. -/
noncomputable def pqStreamStep {U N : Nat} (α : ZMod (pqHashPrime U N)) (op : PQOp)
    (st : PQStreamRep U N) : PQStreamRep U N :=
  if st.bad ∨ N ≤ st.pos.1 ∨ ¬ (1 ≤ op.val ∧ op.val ≤ U) then
    { st with bad := true }
  else
    let sc₀ := pqStreamUnpackSC st
    match subCheckStep sc₀ op with
    | none => { st with bad := true }
    | some sc₁ =>
      let pos' := st.pos.1 + 1
      let B := pqBlockLen N
      let bIdx := st.pos.1 / B
      let h₀ := pqStreamUnpackHash st
      if pos' % B = 0 ∨ pos' = N then
        if hb : 2 * bIdx + 2 < pqNumEpochs N then
          let i₁ : Fin (pqNumEpochs N) := ⟨2 * bIdx + 1, by omega⟩
          let i₂ : Fin (pqNumEpochs N) := ⟨2 * bIdx + 2, hb⟩
          let segB : List Nat := if 0 < sc₁.w then [sc₁.w] else []
          let flushOps : List (Fin (pqNumEpochs N) × Bool × Nat) :=
            (sc₁.E.map fun u => (i₁, false, u)) ++
            (segB.map fun u => (i₁, true, u)) ++
            (segB.map fun u => (i₂, false, u)) ++
            ((sortNatList sc₁.I).map fun u => (i₂, true, u))
          pqStreamPack pos' false subCheckInit (pqHashRun α h₀ flushOps)
        else
          { st with bad := true }
      else
        pqStreamPack pos' false sc₁ h₀

private noncomputable def pqRepToBits {U N : Nat} (st : PQStreamRep U N) :
    Fin (pqStreamBits U N) → Bool :=
  let s := pqStreamBits U N
  let hle : Fintype.card (PQStreamRep U N) ≤ 2 ^ s := Nat.le_pow_clog (by decide) _
  let eBool : (Fin s → Bool) ≃ Fin (2 ^ s) := Fintype.equivFinOfCardEq (by simp)
  let eRep := Fintype.equivFin (PQStreamRep U N)
  let b₀ := eBool (fun _ => false)
  let r₀ := eRep (pqStreamInit U N)
  eBool.symm ((Equiv.swap b₀ 0) (Fin.castLE hle ((Equiv.swap r₀ 0) (eRep st))))

private noncomputable def pqBitsToRep {U N : Nat} (bits : Fin (pqStreamBits U N) → Bool) :
    PQStreamRep U N :=
  let s := pqStreamBits U N
  let eBool : (Fin s → Bool) ≃ Fin (2 ^ s) := Fintype.equivFinOfCardEq (by simp)
  let eRep := Fintype.equivFin (PQStreamRep U N)
  let b₀ := eBool (fun _ => false)
  let r₀ := eRep (pqStreamInit U N)
  let k := (Equiv.swap b₀ 0) (eBool bits)
  if hk : k.1 < Fintype.card (PQStreamRep U N) then
    eRep.symm ((Equiv.swap r₀ 0).symm ⟨k.1, hk⟩)
  else
    pqStreamInit U N

private theorem pqBitsToRep_init {U N : Nat} :
    pqBitsToRep (U := U) (N := N) (fun _ => false) = pqStreamInit U N := by
  unfold pqBitsToRep
  dsimp only
  simp only [Equiv.swap_apply_left]
  have hpos : 0 < Fintype.card (PQStreamRep U N) := Fintype.card_pos
  simp [hpos]

private theorem pqBitsToRep_pqRepToBits {U N : Nat} (st : PQStreamRep U N) :
    pqBitsToRep (pqRepToBits st) = st := by
  unfold pqBitsToRep pqRepToBits pqStreamBits
  dsimp only
  simp only [Equiv.apply_symm_apply, Equiv.swap_apply_self]
  split_ifs with hk
  · have heq : (⟨(Fin.castLE (Nat.le_pow_clog (by decide) (Fintype.card (PQStreamRep U N)))
        ((Equiv.swap (Fintype.equivFin (PQStreamRep U N) (pqStreamInit U N)) 0)
          (Fintype.equivFin (PQStreamRep U N) st))).1, hk⟩ :
        Fin (Fintype.card (PQStreamRep U N))) =
        (Equiv.swap (Fintype.equivFin (PQStreamRep U N) (pqStreamInit U N)) 0)
          (Fintype.equivFin (PQStreamRep U N) st) :=
      Fin.ext (by simp)
    rw [heq]
    simp
  · exfalso; apply hk
    rw [Fin.val_castLE]
    exact Fin.is_lt _

/-- Complete `1`-pass randomized streaming algorithm for `PQ(U)` on streams of length `N`
(`CCK10 Theorem 4.5`). -/
noncomputable def pqStreamAlg (U N : Nat) : StreamAlg PQOp 1 (pqStreamBits U N) where
  Coin := ZMod (pqHashPrime U N)
  coinDist := unifProbDist (ZMod (pqHashPrime U N))
  step α op bits := pqRepToBits (pqStreamStep α op (pqBitsToRep bits))
  out _ bits :=
    let st := pqBitsToRep bits
    (!st.bad) && (st.pos.1 == N) && (st.hx == st.hz) && (st.hx == st.hy)

private theorem pqStreamAlg_evalOut_eq {U N : Nat} (w : List PQOp) (α : ZMod (pqHashPrime U N)) :
    let st := w.foldl (fun acc op => pqStreamStep α op acc) (pqStreamInit U N)
    (pqStreamAlg U N).evalOut w α =
      ((!st.bad) && (st.pos.1 == N) && (st.hx == st.hz) && (st.hx == st.hy)) := by
  have hrun : ∀ (l : List PQOp) (st : PQStreamRep U N),
      (pqStreamAlg U N).runWord α (pqRepToBits st) l =
        pqRepToBits (l.foldl (fun acc op => pqStreamStep α op acc) st) := by
    intro l
    induction l with
    | nil => intro st; rfl
    | cons op l ih =>
      intro st
      simp only [StreamAlg.runWord, List.foldl_cons, pqStreamAlg]
      rw [pqBitsToRep_pqRepToBits]
      exact ih (pqStreamStep α op st)
  have hinit : (fun _ : Fin (pqStreamBits U N) => false) = pqRepToBits (pqStreamInit U N) := by
    unfold pqRepToBits pqStreamBits
    dsimp only
    simp only [Equiv.swap_apply_left]
    have hcast0 : ∀ h : Fintype.card (PQStreamRep U N) ≤
        2 ^ Nat.clog 2 (Fintype.card (PQStreamRep U N)),
        Fin.castLE h (0 : Fin (Fintype.card (PQStreamRep U N))) = 0 := fun _ => Fin.ext rfl
    rw [hcast0, Equiv.swap_apply_right, Equiv.symm_apply_apply]
  simp only [StreamAlg.evalOut, StreamAlg.runPasses, StreamAlg.runPassesAux]
  rw [hinit, hrun]
  dsimp only [pqStreamAlg]
  rw [pqBitsToRep_pqRepToBits]

private def blockSlice (w : List PQOp) (B b : Nat) : List PQOp :=
  (w.drop (b * B)).take B

private theorem blockSlice_mem {w : List PQOp} {B b : Nat} {op : PQOp}
    (hop : op ∈ blockSlice w B b) : op ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take hop)

private theorem pqBlockLen_pos (N : Nat) : 0 < pqBlockLen N :=
  lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

private theorem pqBlock_index_lt {N pos : Nat} (hpos : pos < N) :
    pos / pqBlockLen N < pqNumBlocks N := by
  have hB : 0 < pqBlockLen N := pqBlockLen_pos N
  unfold pqNumBlocks
  have hdiv : pos / pqBlockLen N ≤ (N - 1) / pqBlockLen N := Nat.div_le_div_right (by omega)
  have hnum : (N + pqBlockLen N - 1) / pqBlockLen N = (N - 1) / pqBlockLen N + 1 := by
    rw [show N + pqBlockLen N - 1 = (N - 1) + pqBlockLen N by omega, Nat.add_div_right _ hB]
  omega

private theorem blockSlice_flatten_eq {w : List PQOp} {N : Nat} (hw : w.length = N) :
    ((List.finRange (pqNumBlocks N)).map (fun b : Fin (pqNumBlocks N) =>
      blockSlice w (pqBlockLen N) b.1)).flatten = w := by
  let B := pqBlockLen N
  have hB : 0 < B := pqBlockLen_pos N
  have hpref : ∀ (m : Nat), m ≤ pqNumBlocks N →
      ((List.finRange m).map (fun b : Fin m => blockSlice w B b.1)).flatten =
        w.take (m * B) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_le : m ≤ pqNumBlocks N := Nat.le_of_succ_le hm
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, List.map_map]
      have hsub : (List.map (blockSlice w B ∘ fun (x : Fin m) => (x.castSucc : Nat))
          (List.finRange m)).flatten = w.take (m * B) := by
        simpa [Function.comp_def] using ih hm_le
      change ((List.finRange m).map (fun b : Fin m => blockSlice w B b.1)).flatten ++
          blockSlice w B m = w.take ((m + 1) * B)
      rw [ih hm_le, Nat.succ_mul, List.take_add, blockSlice]
  have hcov : N ≤ pqNumBlocks N * B := by
    change N ≤ ((N + B - 1) / B) * B
    have hdiv := Nat.lt_div_mul_add (a := N + B - 1) hB
    omega
  rw [hpref (pqNumBlocks N) le_rfl, List.take_of_length_le (by omega)]

private noncomputable def prefixEpochs (_U N : Nat) (w : List PQOp) (kDone : Nat) :
    Fin (pqNumEpochs N) → Epoch :=
  fun j =>
    if j.1 = 0 then ([], [])
    else
      let b := (j.1 - 1) / 2
      if b < kDone then
        match subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b) with
        | none => ([], [])
        | some sc =>
          if j.1 % 2 = 1 then (sc.E, if 0 < sc.w then [sc.w] else [])
          else ((if 0 < sc.w then [sc.w] else []), sortNatList sc.I)
      else ([], [])

private def blockFlushOps (_U N b : Nat) (sc : SubCheckState) :
    List (Fin (pqNumEpochs N) × Bool × Nat) :=
  if hb : 2 * b + 2 < pqNumEpochs N then
    let i₁ : Fin (pqNumEpochs N) := ⟨2 * b + 1, by omega⟩
    let i₂ : Fin (pqNumEpochs N) := ⟨2 * b + 2, hb⟩
    let segB : List Nat := if 0 < sc.w then [sc.w] else []
    (sc.E.map fun u => (i₁, false, u)) ++ (segB.map fun u => (i₁, true, u)) ++
      (segB.map fun u => (i₂, false, u)) ++ ((sortNatList sc.I).map fun u => (i₂, true, u))
  else []

private theorem subCheckStep_f_le_U {U : Nat} {sc sc' : SubCheckState} {op : PQOp}
    (hst : subCheckStep sc op = some sc') (hop : op.val ≤ U) (hf : sc.f ≤ U) :
    sc'.f ≤ U := by
  cases op with
  | ins u => simp only [subCheckStep] at hst; split_ifs at hst; cases hst; exact hf
  | ext v =>
    simp only [subCheckStep] at hst
    split_ifs at hst with _ _ _ _ <;> cases hst
    · exact hf
    · exact hop

private theorem subCheckRun_f_le_U {U : Nat} :
    ∀ (l : List PQOp) (sc₀ sc₁ : SubCheckState),
      subCheckRun (some sc₀) l = some sc₁ →
      (∀ op ∈ l, op.val ≤ U) → sc₀.f ≤ U → sc₁.f ≤ U := by
  intro l
  induction l with
  | nil => intro _ _ h _ hf; cases h; exact hf
  | cons op l ih =>
    intro sc₀ sc₁ h hl hf
    simp only [subCheckRun, List.foldl_cons, Option.bind_some] at h
    cases hst : subCheckStep sc₀ op with
    | none => rw [hst] at h; change subCheckRun none l = some sc₁ at h; rw [subCheckRun_none] at h; cases h
    | some sc_mid =>
      rw [hst] at h
      exact ih sc_mid sc₁ h (fun o ho => hl o (List.mem_cons_of_mem _ ho))
        (subCheckStep_f_le_U hst (hl op (List.mem_cons_self ..)) hf)

private theorem prefixEpochs_valid {U N : Nat} (w : List PQOp) (kDone : Nat)
    (hk : kDone ≤ pqNumBlocks N) (hw : ∀ op ∈ w, 1 ≤ op.val ∧ op.val ≤ U) :
    ValidEpochForm U (pqNumEpochs N) (prefixEpochs U N w kDone) := by
  refine ⟨by unfold pqNumEpochs; omega, fun _ => ?_, fun _ => ?_, fun j => ?_,
    fun j u hu => ?_, fun j u hu => ?_⟩
  · simp [prefixEpochs]
  · simp only [prefixEpochs]
    have hne : pqNumEpochs N - 1 ≠ 0 := by unfold pqNumEpochs; omega
    have hnot : ¬ (pqNumEpochs N - 1 - 1) / 2 < kDone := by
      unfold pqNumEpochs at *
      omega
    simp [hne, hnot]
  · by_cases h0 : j.1 = 0
    · simp [prefixEpochs, h0]
    · by_cases hbk : (j.1 - 1) / 2 < kDone
      · simp only [prefixEpochs, h0, hbk, ↓reduceIte]
        cases hrun : subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) ((j.1 - 1) / 2)) with
        | none => simp
        | some sc =>
          by_cases hm : j.1 % 2 = 1
          · simp only [hm, ↓reduceIte]
            exact (subCheckRun_invs _ _ _ hrun (by simp [subCheckInit])
              (fun _ he => by simp [subCheckInit] at he)).2.1
          · simp only [hm, ↓reduceIte]
            split_ifs <;> simp
      · simp [prefixEpochs, h0, hbk]
  · by_cases h0 : j.1 = 0
    · simp [prefixEpochs, h0] at hu
    · by_cases hbk : (j.1 - 1) / 2 < kDone
      · simp only [prefixEpochs, h0, hbk, ↓reduceIte] at hu
        cases hrun : subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) ((j.1 - 1) / 2)) with
        | none => rw [hrun] at hu; simp at hu
        | some sc =>
          rw [hrun] at hu
          have hblk : ∀ op ∈ blockSlice w (pqBlockLen N) ((j.1 - 1) / 2), 1 ≤ op.val ∧ op.val ≤ U :=
            fun op hop => hw op (blockSlice_mem hop)
          have hks := subCheck_keys_prop (fun x => 1 ≤ x ∧ x ≤ U)
            (blockSlice w (pqBlockLen N) ((j.1 - 1) / 2)) subCheckInit sc hrun hblk
            (fun _ he => by simp [subCheckInit] at he)
            (fun _ hi => by simp [subCheckInit] at hi)
            (fun hw0 => by simp [subCheckInit] at hw0)
          by_cases hm : j.1 % 2 = 1
          · simp only [hm, ↓reduceIte] at hu
            exact hks.1 u hu
          · simp only [hm, ↓reduceIte] at hu
            split_ifs at hu with hwpos
            · simp only [List.mem_singleton] at hu; subst hu; exact hks.2.2 hwpos
            · simp at hu
      · simp [prefixEpochs, h0, hbk] at hu
  · by_cases h0 : j.1 = 0
    · simp [prefixEpochs, h0] at hu
    · by_cases hbk : (j.1 - 1) / 2 < kDone
      · simp only [prefixEpochs, h0, hbk, ↓reduceIte] at hu
        cases hrun : subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) ((j.1 - 1) / 2)) with
        | none => rw [hrun] at hu; simp at hu
        | some sc =>
          rw [hrun] at hu
          have hblk : ∀ op ∈ blockSlice w (pqBlockLen N) ((j.1 - 1) / 2), 1 ≤ op.val ∧ op.val ≤ U :=
            fun op hop => hw op (blockSlice_mem hop)
          have hks := subCheck_keys_prop (fun x => 1 ≤ x ∧ x ≤ U)
            (blockSlice w (pqBlockLen N) ((j.1 - 1) / 2)) subCheckInit sc hrun hblk
            (fun _ he => by simp [subCheckInit] at he)
            (fun _ hi => by simp [subCheckInit] at hi)
            (fun hw0 => by simp [subCheckInit] at hw0)
          by_cases hm : j.1 % 2 = 1
          · simp only [hm, ↓reduceIte] at hu
            split_ifs at hu with hwpos
            · simp only [List.mem_singleton] at hu; subst hu; exact hks.2.2 hwpos
            · simp at hu
          · simp only [hm, ↓reduceIte] at hu
            exact hks.2.1 u ((sortNatList_mem sc.I u).mp hu)
      · simp [prefixEpochs, h0, hbk] at hu

private theorem finRange_flatMap_prefix {α : Type} :
    ∀ (k m : Nat) (φ : Fin (m + k) → List α),
      (∀ j : Fin (m + k), m ≤ j.1 → φ j = []) →
      (List.finRange (m + k)).flatMap φ =
        (List.finRange m).flatMap (fun j => φ ⟨j.1, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro m φ _
    rfl
  | succ k ih =>
    intro m φ hz
    have hsplit : (List.finRange (m + (k + 1))) =
        (List.finRange (m + k)).map (fun j => ⟨j.1, by omega⟩) ++ [⟨m + k, by omega⟩] := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      apply Fin.ext
      by_cases hi : i < m + k
      · simp [List.getElem_append_left, hi]
      · have hieq : i = m + k := by simp at hi1; omega
        subst hieq
        simp [List.getElem_append_right]
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlast : φ ⟨m + k, by omega⟩ = [] := hz ⟨m + k, by omega⟩ (by simp)
    rw [hlast, List.append_nil, List.flatMap_map]
    exact ih m (fun j => φ ⟨j.1, by omega⟩) fun j hj => hz ⟨j.1, by omega⟩ hj

private def epochTagged {r : Nat} (ep : Fin r → Epoch) (j : Fin r) : List (Fin r × Bool × Nat) :=
  ((ep j).1.map fun u => (j, false, u)) ++ ((ep j).2.map fun u => (j, true, u))

private theorem taggedOps_prefixEpochs_succ {U N k : Nat} {w : List PQOp} {sc : SubCheckState}
    (hk : k < pqNumBlocks N)
    (hsc : subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) k) = some sc) :
    taggedOps (prefixEpochs U N w (k + 1)) =
      taggedOps (prefixEpochs U N w k) ++ blockFlushOps U N k sc := by
  have h1_le : 2 * k + 1 ≤ pqNumEpochs N := by unfold pqNumEpochs; omega
  have h3_le : 2 * k + 3 ≤ pqNumEpochs N := by unfold pqNumEpochs; omega
  let r := pqNumEpochs N
  have hzero_k : ∀ j : Fin r, 2 * k + 1 ≤ j.1 →
      epochTagged (prefixEpochs U N w k) j = [] := fun j hj => by
    have hne : j.1 ≠ 0 := by omega
    have hnb : ¬ (j.1 - 1) / 2 < k := by omega
    simp [epochTagged, prefixEpochs, hne, hnb]
  have hzero_k1 : ∀ j : Fin r, 2 * k + 3 ≤ j.1 →
      epochTagged (prefixEpochs U N w (k + 1)) j = [] := fun j hj => by
    have hne : j.1 ≠ 0 := by omega
    have hnb : ¬ (j.1 - 1) / 2 < k + 1 := by omega
    simp [epochTagged, prefixEpochs, hne, hnb]
  have ht_k : taggedOps (prefixEpochs U N w k) =
      (List.finRange (2 * k + 1)).flatMap
        (fun j => epochTagged (prefixEpochs U N w k) ⟨j.1, lt_of_lt_of_le j.isLt h1_le⟩) := by
    have hsub := finRange_flatMap_prefix (r - (2 * k + 1)) (2 * k + 1)
      (fun j => epochTagged (prefixEpochs U N w k) ⟨j.1, by omega⟩)
      (fun j hj => hzero_k ⟨j.1, by omega⟩ hj)
    change (List.finRange r).flatMap (epochTagged (prefixEpochs U N w k)) = _
    conv_lhs => rw [show List.finRange r = (List.finRange ((2 * k + 1) + (r - (2 * k + 1)))).map
      (fun j => ⟨j.1, by omega⟩) by
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => by simp [List.getElem_finRange]]
    rw [List.flatMap_map]
    exact hsub
  have ht_k1 : taggedOps (prefixEpochs U N w (k + 1)) =
      (List.finRange (2 * k + 3)).flatMap
        (fun j => epochTagged (prefixEpochs U N w (k + 1)) ⟨j.1, lt_of_lt_of_le j.isLt h3_le⟩) := by
    have hsub := finRange_flatMap_prefix (r - (2 * k + 3)) (2 * k + 3)
      (fun j => epochTagged (prefixEpochs U N w (k + 1)) ⟨j.1, by omega⟩)
      (fun j hj => hzero_k1 ⟨j.1, by omega⟩ hj)
    change (List.finRange r).flatMap (epochTagged (prefixEpochs U N w (k + 1))) = _
    conv_lhs => rw [show List.finRange r = (List.finRange ((2 * k + 3) + (r - (2 * k + 3)))).map
      (fun j => ⟨j.1, by omega⟩) by
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => by simp [List.getElem_finRange]]
    rw [List.flatMap_map]
    exact hsub
  have hf3 : List.finRange (2 * k + 3) =
      ((List.finRange (2 * k + 1)).map Fin.castSucc).map Fin.castSucc ++
        [(Fin.last (2 * k + 1)).castSucc, Fin.last (2 * k + 2)] := by
    rw [@List.finRange_succ_last (2 * k + 2), @List.finRange_succ_last (2 * k + 1),
      List.map_append, List.map_singleton, List.append_assoc]
    rfl
  rw [ht_k1, ht_k, hf3, List.flatMap_append, List.flatMap_map, List.flatMap_map,
    List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hagree : (List.finRange (2 * k + 1)).flatMap
      (fun x => epochTagged (prefixEpochs U N w (k + 1))
        ⟨(x.castSucc.castSucc).1, lt_of_lt_of_le x.castSucc.castSucc.isLt h3_le⟩) =
      (List.finRange (2 * k + 1)).flatMap
        (fun j => epochTagged (prefixEpochs U N w k) ⟨j.1, lt_of_lt_of_le j.isLt h1_le⟩) := by
    refine List.flatMap_congr fun j _ => ?_
    have hj : j.1 < 2 * k + 1 := j.isLt
    by_cases hj0 : j.1 = 0
    · simp [epochTagged, prefixEpochs, hj0]
    · have hjb1 : ((j.1 - 1) / 2 < k + 1) ↔ ((j.1 - 1) / 2 < k) := by omega
      simp [epochTagged, prefixEpochs, hj0, hjb1]
  have hb2 : 2 * k + 2 < r := by unfold r pqNumEpochs; omega
  have hlast1 : epochTagged (prefixEpochs U N w (k + 1))
      ⟨(Fin.last (2 * k + 1)).castSucc.1, lt_of_lt_of_le (Fin.last (2 * k + 1)).castSucc.isLt h3_le⟩ =
      (sc.E.map fun u => (⟨2 * k + 1, by omega⟩, false, u)) ++
      ((if 0 < sc.w then [sc.w] else []).map fun u => (⟨2 * k + 1, by omega⟩, true, u)) := by
    have hne1 : 2 * k + 1 ≠ 0 := by omega
    have hdiv1 : ((2 * k + 1 - 1) / 2) = k := by omega
    have hmod1 : (2 * k + 1) % 2 = 1 := by omega
    simp only [epochTagged, prefixEpochs, Fin.val_castSucc, Fin.val_last, hne1, ↓reduceIte,
      hdiv1, Nat.lt_succ_self, hsc, hmod1]
  have hlast2 : epochTagged (prefixEpochs U N w (k + 1))
      ⟨(Fin.last (2 * k + 2)).1, lt_of_lt_of_le (Fin.last (2 * k + 2)).isLt h3_le⟩ =
      ((if 0 < sc.w then [sc.w] else []).map fun u => (⟨2 * k + 2, hb2⟩, false, u)) ++
      ((sortNatList sc.I).map fun u => (⟨2 * k + 2, hb2⟩, true, u)) := by
    have hne2 : 2 * k + 2 ≠ 0 := by omega
    have hdiv2 : ((2 * k + 2 - 1) / 2) = k := by omega
    have hmod2 : (2 * k + 2) % 2 ≠ 1 := by omega
    simp only [epochTagged, prefixEpochs, Fin.val_last, hne2, ↓reduceIte, hdiv2,
      Nat.lt_succ_self, hsc, hmod2]
  have hb2' : 2 * k + 2 < pqNumEpochs N := hb2
  have hflush : blockFlushOps U N k sc =
      epochTagged (prefixEpochs U N w (k + 1))
        ⟨(Fin.last (2 * k + 1)).castSucc.1, lt_of_lt_of_le (Fin.last (2 * k + 1)).castSucc.isLt h3_le⟩ ++
      epochTagged (prefixEpochs U N w (k + 1))
        ⟨(Fin.last (2 * k + 2)).1, lt_of_lt_of_le (Fin.last (2 * k + 2)).isLt h3_le⟩ := by
    rw [hlast1, hlast2]
    simp only [blockFlushOps, hb2', ↓reduceDIte, List.append_assoc]
  rw [← hflush]
  congr 1

private theorem taggedOps_prefixEpochs_zero (U N : Nat) (w : List PQOp) :
    taggedOps (prefixEpochs U N w 0) = [] := by
  unfold taggedOps
  rw [List.flatMap_eq_nil_iff]
  intro j _
  simp [prefixEpochs]

private theorem taggedOps_prefixEpochs_len_le {U N : Nat} (w : List PQOp) :
    ∀ kDone, kDone ≤ pqNumBlocks N →
      (∀ b, b < kDone → ∃ sc, subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b) = some sc) →
      (taggedOps (prefixEpochs U N w kDone)).length ≤ kDone * pqBlockLen N := by
  intro kDone
  induction kDone with
  | zero =>
    intro _ _
    simp [taggedOps_prefixEpochs_zero]
  | succ k ih =>
    intro hk hblk
    obtain ⟨sc, hsc⟩ := hblk k (Nat.lt_succ_self k)
    rw [taggedOps_prefixEpochs_succ hk hsc, List.length_append]
    have hih := ih (Nat.le_of_succ_le hk) fun b hb => hblk b (Nat.lt_succ_of_lt hb)
    have hflush_len : (blockFlushOps U N k sc).length ≤ pqBlockLen N := by
      have hb : 2 * k + 2 < pqNumEpochs N := by unfold pqNumEpochs; omega
      unfold blockFlushOps
      simp only [hb, ↓reduceDIte, List.length_append, List.length_map, sortNatList_length]
      have hinv := (subCheckRun_invs (blockSlice w (pqBlockLen N) k) subCheckInit sc hsc
        (by simp [subCheckInit]) (fun _ he => by simp [subCheckInit] at he)).2.2.2
      have hbl : (blockSlice w (pqBlockLen N) k).length ≤ pqBlockLen N := by
        unfold blockSlice; exact List.length_take_le _ _
      simp only [subCheckInit, List.length_nil] at hinv
      by_cases hwp : 0 < sc.w <;> simp [hwp] at hinv ⊢ <;> omega
    rw [Nat.succ_mul]
    exact Nat.add_le_add hih hflush_len

private theorem epochsToList_prefixEpochs_full {U N : Nat} (w : List PQOp)
    (hblk : ∀ b : Fin (pqNumBlocks N),
      ∃ sc, subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b.1) = some sc) :
    epochsToList (prefixEpochs U N w (pqNumBlocks N)) =
      ((List.finRange (pqNumBlocks N)).map fun b : Fin (pqNumBlocks N) =>
        match subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b.1) with
        | some sc => subCheckOut sc
        | none => []).flatten := by
  have hk_full : ∀ k, k ≤ pqNumBlocks N →
      (taggedOps (prefixEpochs U N w k)).map taggedToPQOp =
        ((List.finRange k).map fun b : Fin k =>
          match subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b.1) with
          | some sc => subCheckOut sc
          | none => []).flatten := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [taggedOps_prefixEpochs_zero]
    | succ k ih =>
      intro hk
      obtain ⟨sc, hsc⟩ := hblk ⟨k, hk⟩
      rw [taggedOps_prefixEpochs_succ hk hsc, List.map_append,
        ih (Nat.le_of_succ_le hk), List.finRange_succ_last, List.map_append,
        List.map_singleton, List.flatten_append, List.flatten_singleton, List.map_map]
      have hsub : ((List.finRange k).map ((fun b : Fin (k + 1) =>
          match subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b.1) with
          | some sc => subCheckOut sc | none => []) ∘ Fin.castSucc)).flatten =
          ((List.finRange k).map fun b : Fin k =>
          match subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b.1) with
          | some sc => subCheckOut sc | none => []).flatten := rfl
      rw [hsub]
      congr 1
      have hb2 : 2 * k + 2 < pqNumEpochs N := by unfold pqNumEpochs; omega
      have hmap_flush : (blockFlushOps U N k sc).map taggedToPQOp = subCheckOut sc := by
        simp only [blockFlushOps, hb2, ↓reduceDIte, List.map_append, List.map_map,
          Function.comp_def, taggedToPQOp, subCheckOut, subCheckSegB, subCheckSegC]
        split_ifs <;> simp [List.append_assoc]
      rw [hmap_flush]
      simp only [Fin.val_last]
      rw [hsc]
  rw [← taggedOps_map_toPQOp]
  exact hk_full (pqNumBlocks N) le_rfl

private theorem validPQ_blocks_flatten_iff :
    ∀ (blocks : List (List PQOp)) (σ_pref : List PQOp),
      (∀ op ∈ σ_pref, 1 ≤ op.val) →
      (∀ blk ∈ blocks, ∀ op ∈ blk, 1 ≤ op.val) →
      (∀ blk ∈ blocks, ∃ sc, subCheckRun (some subCheckInit) blk = some sc) →
      (ValidPQ (σ_pref ++ blocks.flatten) ↔
        ValidPQ (σ_pref ++ (blocks.map fun blk =>
          match subCheckRun (some subCheckInit) blk with
          | some sc => subCheckOut sc
          | none => []).flatten)) := by
  intro blocks
  induction blocks with
  | nil => intro _ _ _ _; simp
  | cons blk rest ih =>
    intro σ_pref hpref hblks hscs
    obtain ⟨sc, hsc⟩ := hscs blk (List.mem_cons_self ..)
    have hblk_pos : ∀ op ∈ blk, 1 ≤ op.val := hblks blk (List.mem_cons_self ..)
    have hrest_pos : ∀ b ∈ rest, ∀ op ∈ b, 1 ≤ op.val :=
      fun b hb => hblks b (List.mem_cons_of_mem _ hb)
    have hrest_scs : ∀ b ∈ rest, ∃ sc', subCheckRun (some subCheckInit) b = some sc' :=
      fun b hb => hscs b (List.mem_cons_of_mem _ hb)
    have hlem := (lem_4_10_sub_check_exact blk hblk_pos).2.2 sc hsc
    have hsub_pos : ∀ op ∈ subCheckOut sc, 1 ≤ op.val := by
      intro op hop
      simp only [subCheckOut, subCheckSegB, subCheckSegC, List.mem_append, List.mem_map] at hop
      rcases hop with (((⟨u, hu, rfl⟩ | hu) | hu) | ⟨u, hu, rfl⟩)
      · exact hlem.2.1 u hu
      · split_ifs at hu with hw
        · simp only [List.mem_singleton] at hu; subst hu; exact hlem.2.2.2.1 hw
        · simp at hu
      · split_ifs at hu with hw
        · simp only [List.mem_singleton] at hu; subst hu; exact hlem.2.2.2.1 hw
        · simp at hu
      · exact hlem.2.2.1 u ((sortNatList_mem sc.I u).mp hu)
    have hpref'_pos : ∀ op ∈ σ_pref ++ subCheckOut sc, 1 ≤ op.val := by
      intro op hop
      rw [List.mem_append] at hop
      rcases hop with hp | ho
      · exact hpref op hp
      · exact hsub_pos op ho
    simp only [List.flatten_cons, List.map_cons, hsc]
    have h1 := hlem.2.2.2.2.2 σ_pref rest.flatten hpref
    simp only [List.append_assoc] at h1 ⊢
    exact h1.trans (by
      simpa only [List.append_assoc] using
        ih (σ_pref ++ subCheckOut sc) hpref'_pos hrest_pos hrest_scs)

private theorem subCheckRun_prefix_none {σ₁ σ₂ : List PQOp}
    (h : subCheckRun (some subCheckInit) σ₁ = none) :
    subCheckRun (some subCheckInit) (σ₁ ++ σ₂) = none := by
  rw [subCheckRun_append, h, subCheckRun_none]

private def flushedCount (N pos : Nat) : Nat :=
  let B := pqBlockLen N
  if pos = N ∨ pos % B = 0 then (pos + B - 1) / B else pos / B

private def curPrefixSlice (w : List PQOp) (N pos : Nat) : List PQOp :=
  let B := pqBlockLen N
  if pos = N ∨ pos % B = 0 then [] else (blockSlice w B (pos / B)).take (pos % B)

private theorem flushedCount_zero (N : Nat) : flushedCount N 0 = 0 := by
  unfold flushedCount
  have hB := pqBlockLen_pos N
  simp only [Nat.zero_mod, or_true, ↓reduceIte, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

private theorem flushedCount_full (N : Nat) :
    flushedCount N N = pqNumBlocks N := by
  simp [flushedCount, pqNumBlocks]

private theorem curPrefixSlice_zero (w : List PQOp) (N : Nat) :
    curPrefixSlice w N 0 = [] := by
  simp [curPrefixSlice]

private theorem curPrefixSlice_full (w : List PQOp) (N : Nat) :
    curPrefixSlice w N N = [] := by
  simp [curPrefixSlice]

private theorem blockSlice_take_succ {w : List PQOp} {N pos : Nat}
    (hw : w.length = N) (hpos : pos < N) :
    (blockSlice w (pqBlockLen N) (pos / pqBlockLen N)).take (pos % pqBlockLen N) ++ [w[pos]] =
      (blockSlice w (pqBlockLen N) (pos / pqBlockLen N)).take (pos % pqBlockLen N + 1) := by
  let B := pqBlockLen N
  have hB : 0 < B := pqBlockLen_pos N
  have hrem_lt : pos % B < B := Nat.mod_lt pos hB
  have hdiv_mod : (pos / B) * B + pos % B = pos := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hlen_drop : (w.drop ((pos / B) * B)).length = N - (pos / B) * B := by
    rw [List.length_drop, hw]
  have hrem_lt_blk : pos % B < (List.take B (w.drop ((pos / B) * B))).length := by
    rw [List.length_take, hlen_drop]
    omega
  rw [show blockSlice w B (pos / B) = List.take B (w.drop ((pos / B) * B)) from rfl]
  rw [List.take_succ_eq_append_getElem hrem_lt_blk]
  congr 2
  rw [List.getElem_take, List.getElem_drop]
  congr 1
  omega

private theorem pqStreamRun_inv {U N : Nat} (hN : 1 ≤ N) (w : List PQOp) (hw : w.length = N)
    (α : ZMod (pqHashPrime U N)) :
    ∀ (pos : Nat), pos ≤ N →
      let st := (w.take pos).foldl (fun acc op => pqStreamStep α op acc) (pqStreamInit U N)
      let kDone := flushedCount N pos
      let cur := curPrefixSlice w N pos
      if st.bad then
        (¬ (∀ op ∈ w.take pos, 1 ≤ op.val ∧ op.val ≤ U)) ∨
        (∃ b, b < kDone ∧ subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b) = none) ∨
        (subCheckRun (some subCheckInit) cur = none)
      else
        st.pos.1 = pos ∧
        (∀ op ∈ w.take pos, 1 ≤ op.val ∧ op.val ≤ U) ∧
        (∀ b, b < kDone → ∃ sc, subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b) = some sc) ∧
        (∃ sc, subCheckRun (some subCheckInit) cur = some sc ∧ pqStreamUnpackSC st = sc) ∧
        pqStreamUnpackHash st = pqHashRun α (pqHashInit (pqNumEpochs N) U (pqHashPrime U N))
          (taggedOps (prefixEpochs U N w kDone)) := by
  let B := pqBlockLen N
  have hB : 0 < B := pqBlockLen_pos N
  intro pos
  induction pos with
  | zero =>
    intro _
    simp only [List.take_zero, List.foldl_nil, pqStreamInit, Bool.false_eq_true, ↓reduceIte,
      Fin.val_zero, flushedCount_zero, curPrefixSlice_zero, taggedOps_prefixEpochs_zero,
      pqHashRun]
    refine ⟨trivial, fun _ h => by simp at h, fun _ h => absurd h (Nat.not_lt_zero _),
      ⟨subCheckInit, rfl, by simp [pqStreamUnpackSC, subCheckInit]⟩, ?_⟩
    unfold pqStreamUnpackHash pqHashInit
    congr 1
    · funext k; simp
    · funext k; simp
  | succ pos ih =>
    intro hpos'
    have hpos : pos ≤ N := Nat.le_of_succ_le hpos'
    have hpos_lt : pos < N := hpos'
    have htake : w.take (pos + 1) = w.take pos ++ [w[pos]] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hih := ih hpos
    let st₀ := (w.take pos).foldl (fun acc op => pqStreamStep α op acc) (pqStreamInit U N)
    let op := w[pos]
    have hfl_eq : flushedCount N pos = pos / B := by
      unfold flushedCount
      dsimp only
      split_ifs with h
      · rcases h with hposN | hmod
        · exact absurd (hposN ▸ hpos_lt) (Nat.lt_irrefl _)
        · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
          rw [hq, show B * q + B - 1 = (B - 1) + B * q by omega,
            Nat.add_mul_div_left _ _ hB, Nat.mul_div_right _ hB,
            Nat.div_eq_of_lt (by omega : B - 1 < B), Nat.zero_add]
      · rfl
    have hcur_eq : curPrefixSlice w N pos = (blockSlice w B (pos / B)).take (pos % B) := by
      unfold curPrefixSlice
      dsimp only
      split_ifs with h
      · rcases h with hposN | hmod
        · exact absurd (hposN ▸ hpos_lt) (Nat.lt_irrefl _)
        · have hmodB : pos % B = 0 := hmod
          rw [hmodB]; simp
      · rfl
    have hcur_step : curPrefixSlice w N pos ++ [op] =
        (blockSlice w B (pos / B)).take (pos % B + 1) := by
      rw [hcur_eq]; exact blockSlice_take_succ hw hpos_lt
    cases hbad₀ : st₀.bad with
    | true =>
      dsimp only at hih
      change (if st₀.bad = true then _ else _) at hih
      rw [hbad₀] at hih
      simp only [↓reduceIte] at hih
      have hbad₁ : (pqStreamStep α op st₀).bad = true := by
        simp [pqStreamStep, hbad₀]
      change (if (pqStreamStep α op st₀).bad = true then _ else _)
      rw [hbad₁]
      simp only [↓reduceIte]
      rcases hih with hkeys0 | ⟨b, hb, hnone⟩ | hcur_none
      · left; exact fun h => hkeys0 fun o ho => h o (List.mem_append_left _ ho)
      · right; left
        have hfl_mono : flushedCount N pos ≤ flushedCount N (pos + 1) := by
          rw [hfl_eq]
          unfold flushedCount
          dsimp only
          split_ifs with h1
          · exact Nat.div_le_div_right (by omega)
          · exact Nat.div_le_div_right (by omega)
        exact ⟨b, lt_of_lt_of_le hb hfl_mono, hnone⟩
      · rw [hcur_eq] at hcur_none
        have hnone_blk : subCheckRun (some subCheckInit) (blockSlice w B (pos / B)) = none := by
          conv_lhs => rw [← List.take_append_drop (pos % B) (blockSlice w B (pos / B))]
          exact subCheckRun_prefix_none hcur_none
        by_cases hflush : (pos + 1) % B = 0 ∨ pos + 1 = N
        · right; left
          refine ⟨pos / B, ?_, hnone_blk⟩
          have hflush' : pos + 1 = N ∨ (pos + 1) % pqBlockLen N = 0 := hflush.symm
          unfold flushedCount
          dsimp only
          simp only [hflush', ↓reduceIte]
          have hnum : pos + 1 + pqBlockLen N - 1 = pos + B := by
            change pos + 1 + B - 1 = pos + B; omega
          rw [hnum, Nat.add_div_right _ hB]
          exact Nat.lt_succ_self _
        · right; right
          have hnflush' : ¬ (pos + 1 = N ∨ (pos + 1) % pqBlockLen N = 0) :=
            fun h => hflush h.symm
          unfold curPrefixSlice
          dsimp only
          simp only [hnflush', ↓reduceIte]
          have h1 : pos % B + 1 < B := by
            have hlt : pos % B < B := Nat.mod_lt pos hB
            by_contra hge
            have heqB : pos % B + 1 = B := by omega
            have : (pos + 1) % B = 0 := by
              have hdm : B * (pos / B) + pos % B = pos := Nat.div_add_mod pos B
              rw [show pos + 1 = (pos / B + 1) * B by
                rw [Nat.succ_mul, Nat.mul_comm (pos / B) B]; omega, Nat.mul_mod_left]
            exact hflush (Or.inl this)
          have hdiv' : (pos + 1) / B = pos / B := by
            have hdm : B * (pos / B) + pos % B = pos := Nat.div_add_mod pos B
            rw [show pos + 1 = (pos / B) * B + (pos % B + 1) by
              rw [Nat.mul_comm (pos / B) B]; omega]
            rw [Nat.add_comm ((pos / B) * B), Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h1,
              Nat.zero_add]
          have hmod' : (pos + 1) % B = pos % B + 1 := by
            rw [Nat.add_mod, show 1 % B = 1 from Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt h1]
          rw [hdiv', hmod', ← hcur_step]
          rw [← hcur_eq] at hcur_none
          exact subCheckRun_prefix_none hcur_none
    | false =>
      dsimp only at hih
      change (if st₀.bad = true then _ else _) at hih
      rw [hbad₀] at hih
      simp only [Bool.false_eq_true, ↓reduceIte] at hih
      rcases hih with ⟨hst_pos, hkeys₀, hblks₀, ⟨sc₀, hsc₀_run, hsc₀_unpack⟩, hhash₀⟩
      rw [hfl_eq] at hblks₀ hhash₀
      have hst_pos' : st₀.pos.1 = pos := hst_pos
      have hsc₀' : pqStreamUnpackSC st₀ = sc₀ := hsc₀_unpack
      have hhash₀' : pqStreamUnpackHash st₀ =
          pqHashRun α (pqHashInit (pqNumEpochs N) U (pqHashPrime U N))
            (taggedOps (prefixEpochs U N w (pos / B))) := hhash₀
      by_cases hop_rng : 1 ≤ op.val ∧ op.val ≤ U
      · have hkeys₁ : ∀ o ∈ w.take (pos + 1), 1 ≤ o.val ∧ o.val ≤ U := by
          intro o ho
          rw [htake, List.mem_append, List.mem_singleton] at ho
          rcases ho with ho₀ | rfl
          · exact hkeys₀ o ho₀
          · exact hop_rng
        have hstep_cond : ¬ (st₀.bad ∨ N ≤ st₀.pos.1 ∨ ¬ (1 ≤ op.val ∧ op.val ≤ U)) := by
          simp [hbad₀, hst_pos', hop_rng, not_le.mpr hpos_lt]
        have hcur_all_keys : ∀ o ∈ curPrefixSlice w N pos, 1 ≤ o.val ∧ o.val ≤ U := by
          intro o ho
          rw [hcur_eq] at ho
          exact hkeys₀ o (by
            have hdm : (pos / B) * B + pos % B = pos := by
              rw [Nat.mul_comm, Nat.div_add_mod]
            have hlen : (blockSlice w B (pos / B)).take (pos % B) =
                (w.take pos).drop ((pos / B) * B) := by
              unfold blockSlice
              rw [List.take_take, List.drop_take, min_eq_left (Nat.mod_lt pos hB).le]
              congr 1; omega
            rw [hlen] at ho
            exact List.mem_of_mem_drop ho)
        have hsc₁_eq : subCheckRun (some subCheckInit) (curPrefixSlice w N pos ++ [op]) =
            subCheckStep sc₀ op := by
          rw [subCheckRun_append, hsc₀_run]; rfl
        cases hstep_sc : subCheckStep sc₀ op with
        | none =>
          have hbad₁ : (pqStreamStep α op st₀).bad = true := by
            simp only [pqStreamStep, hstep_cond, ↓reduceIte, hsc₀', hstep_sc]
          change (if (pqStreamStep α op st₀).bad = true then _ else _)
          rw [hbad₁]
          simp only [↓reduceIte]
          have hnone1 : subCheckRun (some subCheckInit) (curPrefixSlice w N pos ++ [op]) = none := by
            rw [hsc₁_eq, hstep_sc]
          have hnone_blk : subCheckRun (some subCheckInit) (blockSlice w B (pos / B)) = none := by
            have htake1 : (blockSlice w B (pos / B)).take (pos % B + 1) ++
                (blockSlice w B (pos / B)).drop (pos % B + 1) = blockSlice w B (pos / B) :=
              List.take_append_drop _ _
            rw [← htake1, ← hcur_step]
            exact subCheckRun_prefix_none hnone1
          by_cases hflush : (pos + 1) % B = 0 ∨ pos + 1 = N
          · right; left
            refine ⟨pos / B, ?_, hnone_blk⟩
            have hflush' : pos + 1 = N ∨ (pos + 1) % pqBlockLen N = 0 := hflush.symm
            unfold flushedCount
            dsimp only
            simp only [hflush', ↓reduceIte]
            have hnum : pos + 1 + pqBlockLen N - 1 = pos + B := by
              change pos + 1 + B - 1 = pos + B; omega
            rw [hnum, Nat.add_div_right _ hB]
            exact Nat.lt_succ_self _
          · right; right
            have hnflush' : ¬ (pos + 1 = N ∨ (pos + 1) % pqBlockLen N = 0) :=
              fun h => hflush h.symm
            unfold curPrefixSlice
            dsimp only
            simp only [hnflush', ↓reduceIte]
            have h1 : pos % B + 1 < B := by
              have hlt : pos % B < B := Nat.mod_lt pos hB
              by_contra hge
              have heqB : pos % B + 1 = B := by omega
              have : (pos + 1) % B = 0 := by
                have hdm : B * (pos / B) + pos % B = pos := Nat.div_add_mod pos B
                rw [show pos + 1 = (pos / B + 1) * B by
                  rw [Nat.succ_mul, Nat.mul_comm (pos / B) B]; omega, Nat.mul_mod_left]
              exact hflush (Or.inl this)
            have hdiv' : (pos + 1) / B = pos / B := by
              have hdm : B * (pos / B) + pos % B = pos := Nat.div_add_mod pos B
              rw [show pos + 1 = (pos / B) * B + (pos % B + 1) by
                rw [Nat.mul_comm (pos / B) B]; omega]
              rw [Nat.add_comm ((pos / B) * B), Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h1,
                Nat.zero_add]
            have hmod' : (pos + 1) % B = pos % B + 1 := by
              rw [Nat.add_mod, show 1 % B = 1 from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1]
            rw [hdiv', hmod', ← hcur_step]
            exact hnone1
        | some sc₁ =>
          have hsc₁_run : subCheckRun (some subCheckInit) (curPrefixSlice w N pos ++ [op]) = some sc₁ := by
            rw [hsc₁_eq, hstep_sc]
          have hcur₁_keys : ∀ o ∈ curPrefixSlice w N pos ++ [op], 1 ≤ o.val ∧ o.val ≤ U := by
            intro o ho
            rw [List.mem_append, List.mem_singleton] at ho
            rcases ho with ho₀ | rfl
            · exact hcur_all_keys o ho₀
            · exact hop_rng
          have hsc₁_ks := subCheck_keys_prop (fun x => 1 ≤ x ∧ x ≤ U)
            (curPrefixSlice w N pos ++ [op]) subCheckInit sc₁ hsc₁_run hcur₁_keys
            (fun _ he => by simp [subCheckInit] at he) (fun _ hi => by simp [subCheckInit] at hi)
            (fun hw0 => by simp [subCheckInit] at hw0)
          have hsc₁_fU : sc₁.f ≤ U := subCheckRun_f_le_U (curPrefixSlice w N pos ++ [op])
            subCheckInit sc₁ hsc₁_run (fun o ho => (hcur₁_keys o ho).2) (by simp [subCheckInit])
          have hsc₁_invs := (subCheckRun_invs (curPrefixSlice w N pos ++ [op]) subCheckInit sc₁
            hsc₁_run (by simp [subCheckInit]) (fun _ he => by simp [subCheckInit] at he)).2.2.2
          have hcur₁_len : (curPrefixSlice w N pos ++ [op]).length ≤ B := by
            rw [hcur_step, List.length_take]
            exact le_trans (min_le_right _ _) (by unfold blockSlice; exact List.length_take_le _ _)
          have hcur_len_eq : (curPrefixSlice w N pos ++ [op]).length = (curPrefixSlice w N pos).length + 1 := by
            simp
          have hsc₁_Elen : sc₁.E.length ≤ B := by
            simp only [subCheckInit, List.length_nil, Nat.lt_irrefl, ↓reduceIte, zero_add] at hsc₁_invs
            by_cases hwp : 0 < sc₁.w <;> simp [hwp] at hsc₁_invs <;> omega
          have hsc₁_Ilen : sc₁.I.length ≤ B := by
            simp only [subCheckInit, List.length_nil, Nat.lt_irrefl, ↓reduceIte, zero_add] at hsc₁_invs
            by_cases hwp : 0 < sc₁.w <;> simp [hwp] at hsc₁_invs <;> omega
          by_cases hflush : (pos + 1) % B = 0 ∨ pos + 1 = N
          · have hb_lt : pos / B < pqNumBlocks N := pqBlock_index_lt hpos_lt
            have hb2 : 2 * (pos / B) + 2 < pqNumEpochs N := by unfold pqNumEpochs; omega
            have hslice_eq : curPrefixSlice w N pos ++ [op] = blockSlice w B (pos / B) := by
              rw [hcur_step]
              refine List.take_of_length_le ?_
              unfold blockSlice
              rw [List.length_take, List.length_drop, hw]
              rcases hflush with hmod' | heq'
              · have hge : pos % B + 1 = B := by
                  have hlt := Nat.mod_lt pos hB
                  by_contra hne
                  have hmod1 : (pos + 1) % B = pos % B + 1 := by
                    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < B),
                      Nat.mod_eq_of_lt (by omega : pos % B + 1 < B)]
                  omega
                rw [hge]; exact min_le_left _ _
              · have hdiv_pos : (pos / B) * B + pos % B = pos := by
                  rw [Nat.mul_comm, Nat.div_add_mod]
                omega
            have hblk_k : subCheckRun (some subCheckInit) (blockSlice w B (pos / B)) = some sc₁ := by
              rw [← hslice_eq]; exact hsc₁_run
            have hfl₁ : flushedCount N (pos + 1) = pos / B + 1 := by
              have hflush' : pos + 1 = N ∨ (pos + 1) % pqBlockLen N = 0 := hflush.symm
              unfold flushedCount
              dsimp only
              simp only [hflush', ↓reduceIte]
              have hnum : pos + 1 + pqBlockLen N - 1 = pos + B := by
                change pos + 1 + B - 1 = pos + B; omega
              rw [hnum, Nat.add_div_right _ hB]
            have hcur₁_eq : curPrefixSlice w N (pos + 1) = [] := by
              have hflush' : pos + 1 = N ∨ (pos + 1) % pqBlockLen N = 0 := hflush.symm
              unfold curPrefixSlice
              dsimp only
              simp only [hflush', ↓reduceIte]
            have hblk_mem_pref : ∀ (j : Fin (pqNumEpochs N)),
                j.1 ≠ 0 → (j.1 - 1) / 2 < pos / B + 1 →
                ∀ o ∈ blockSlice w B ((j.1 - 1) / 2), 1 ≤ o.val ∧ o.val ≤ U := by
              intro j _ hbk o ho
              apply hkeys₁
              cases hlast_eq : (pos + 1 == N) with
              | true =>
                have : pos + 1 = N := by simpa using hlast_eq
                rw [this, List.take_of_length_le hw.le]
                exact blockSlice_mem ho
              | false =>
                have hneN : pos + 1 ≠ N := by simpa using hlast_eq
                have hmod' : (pos + 1) % B = 0 := Or.resolve_right hflush hneN
                obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod'
                have hq1 : 1 ≤ q :=
                  Nat.pos_of_ne_zero fun hq0 => by rw [hq0, mul_zero] at hq; omega
                have hqb : (q - 1) * B + B = q * B := by
                  rw [← Nat.add_one_mul, Nat.sub_add_cancel hq1]
                have hq' : pos + 1 = q * B := by rw [hq, Nat.mul_comm]
                have hpB : pos / B = q - 1 := by
                  rw [show pos = (q - 1) * B + (B - 1) by omega,
                    Nat.add_comm ((q - 1) * B), Nat.add_mul_div_right _ _ hB,
                    Nat.div_eq_of_lt (by omega : B - 1 < B), Nat.zero_add]
                have hsub_le : ((j.1 - 1) / 2) * B + B ≤ pos + 1 := by
                  have hle2 : ((j.1 - 1) / 2 + 1) * B ≤ (pos / B + 1) * B :=
                    Nat.mul_le_mul_right B hbk
                  rw [hpB, Nat.sub_add_cancel hq1, ← hq'] at hle2
                  linarith
                have htake_blk2 : blockSlice w B ((j.1 - 1) / 2) =
                    ((w.take (pos + 1)).drop (((j.1 - 1) / 2) * B)).take B := by
                  unfold blockSlice
                  rw [List.drop_take, List.take_take, min_eq_left (by omega)]
                rw [htake_blk2] at ho
                exact List.mem_of_mem_drop (List.mem_of_mem_take ho)
            have hform₁ : ValidEpochForm U (pqNumEpochs N) (prefixEpochs U N w (pos / B + 1)) := by
              refine ⟨by unfold pqNumEpochs; omega, fun _ => by simp [prefixEpochs],
                fun _ => by
                  simp only [prefixEpochs]
                  have hne : pqNumEpochs N - 1 ≠ 0 := by unfold pqNumEpochs; omega
                  have hnot : ¬ (pqNumEpochs N - 1 - 1) / 2 < pos / B + 1 := by
                    unfold pqNumEpochs; omega
                  simp [hne, hnot],
                fun j => ?_, fun j u hu => ?_, fun j u hu => ?_⟩
              · by_cases h0 : j.1 = 0
                · simp [prefixEpochs, h0]
                · by_cases hbk : (j.1 - 1) / 2 < pos / B + 1
                  · simp only [prefixEpochs, h0, hbk, ↓reduceIte]
                    cases hr : subCheckRun (some subCheckInit) (blockSlice w B ((j.1 - 1) / 2)) with
                    | none => simp
                    | some scj =>
                      by_cases hm : j.1 % 2 = 1
                      · simp only [hm, ↓reduceIte]
                        exact (subCheckRun_invs _ _ _ hr (by simp [subCheckInit])
                          (fun _ he => by simp [subCheckInit] at he)).2.1
                      · simp only [hm, ↓reduceIte]; split_ifs <;> simp
                  · simp [prefixEpochs, h0, hbk]
              · by_cases h0 : j.1 = 0
                · simp [prefixEpochs, h0] at hu
                · by_cases hbk : (j.1 - 1) / 2 < pos / B + 1
                  · simp only [prefixEpochs, h0, hbk, ↓reduceIte] at hu
                    cases hr : subCheckRun (some subCheckInit) (blockSlice w B ((j.1 - 1) / 2)) with
                    | none => rw [hr] at hu; simp at hu
                    | some scj =>
                      rw [hr] at hu
                      have hksj := subCheck_keys_prop (fun x => 1 ≤ x ∧ x ≤ U) _ subCheckInit scj hr
                        (hblk_mem_pref j h0 hbk) (fun _ he => by simp [subCheckInit] at he)
                        (fun _ hi => by simp [subCheckInit] at hi)
                        (fun hw0 => by simp [subCheckInit] at hw0)
                      by_cases hm : j.1 % 2 = 1
                      · simp only [hm, ↓reduceIte] at hu; exact hksj.1 u hu
                      · simp only [hm, ↓reduceIte] at hu
                        split_ifs at hu with hwpos
                        · simp only [List.mem_singleton] at hu; subst hu; exact hksj.2.2 hwpos
                        · simp at hu
                  · simp [prefixEpochs, h0, hbk] at hu
              · by_cases h0 : j.1 = 0
                · simp [prefixEpochs, h0] at hu
                · by_cases hbk : (j.1 - 1) / 2 < pos / B + 1
                  · simp only [prefixEpochs, h0, hbk, ↓reduceIte] at hu
                    cases hr : subCheckRun (some subCheckInit) (blockSlice w B ((j.1 - 1) / 2)) with
                    | none => rw [hr] at hu; simp at hu
                    | some scj =>
                      rw [hr] at hu
                      have hksj := subCheck_keys_prop (fun x => 1 ≤ x ∧ x ≤ U) _ subCheckInit scj hr
                        (hblk_mem_pref j h0 hbk) (fun _ he => by simp [subCheckInit] at he)
                        (fun _ hi => by simp [subCheckInit] at hi)
                        (fun hw0 => by simp [subCheckInit] at hw0)
                      by_cases hm : j.1 % 2 = 1
                      · simp only [hm, ↓reduceIte] at hu
                        split_ifs at hu with hwpos
                        · simp only [List.mem_singleton] at hu; subst hu; exact hksj.2.2 hwpos
                        · simp at hu
                      · simp only [hm, ↓reduceIte] at hu
                        exact hksj.2.1 u ((sortNatList_mem scj.I u).mp hu)
                  · simp [prefixEpochs, h0, hbk] at hu
            have hpref₁_eq : taggedOps (prefixEpochs U N w (pos / B + 1)) =
                taggedOps (prefixEpochs U N w (pos / B)) ++ blockFlushOps U N (pos / B) sc₁ :=
              taggedOps_prefixEpochs_succ hb_lt hblk_k
            have hblks₁ : ∀ b, b < pos / B + 1 →
                ∃ sc, subCheckRun (some subCheckInit) (blockSlice w B b) = some sc := fun b hb => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb0 | rfl
              · exact hblks₀ b hb0
              · exact ⟨sc₁, hblk_k⟩
            have hpref₁_len : (taggedOps (prefixEpochs U N w (pos / B + 1))).length ≤ N := by
              rw [hpref₁_eq, List.length_append]
              have hlen0 : (taggedOps (prefixEpochs U N w (pos / B))).length ≤ (pos / B) * B :=
                taggedOps_prefixEpochs_len_le (U := U) w (pos / B)
                  (le_of_lt hb_lt) hblks₀
              have hlen_flush : (blockFlushOps U N (pos / B) sc₁).length ≤ (blockSlice w B (pos / B)).length := by
                unfold blockFlushOps
                simp only [hb2, ↓reduceDIte, List.length_append, List.length_map, sortNatList_length]
                have hinv := (subCheckRun_invs (blockSlice w B (pos / B)) subCheckInit sc₁ hblk_k
                  (by simp [subCheckInit]) (fun _ he => by simp [subCheckInit] at he)).2.2.2
                simp only [subCheckInit, List.length_nil] at hinv
                by_cases hwp : 0 < sc₁.w <;> simp [hwp] at hinv ⊢ <;> omega
              have hblk_len : (blockSlice w B (pos / B)).length ≤ N - (pos / B) * B := by
                unfold blockSlice; rw [List.length_take, List.length_drop, hw]; exact min_le_right _ _
              have hmul0 : (pos / B) * B ≤ pos := Nat.div_mul_le_self pos B
              omega
            have hstep_eq : pqStreamStep α op st₀ =
                pqStreamPack (pos + 1) false subCheckInit
                  (pqHashRun α (pqStreamUnpackHash st₀) (blockFlushOps U N (pos / B) sc₁)) := by
              have hflush_st : (st₀.pos.1 + 1) % pqBlockLen N = 0 ∨ st₀.pos.1 + 1 = N := by
                rw [hst_pos']; exact hflush
              have hb2_st : 2 * (st₀.pos.1 / pqBlockLen N) + 2 < pqNumEpochs N := by
                rw [hst_pos']; exact hb2
              have hhb2_pq : 2 * (pos / B) + 2 < pqNumEpochs N := hb2
              have hstep_cond' : ¬ (st₀.bad = true ∨ N ≤ st₀.pos.1 ∨ ¬ (1 ≤ op.val ∧ op.val ≤ U)) :=
                hstep_cond
              unfold pqStreamStep blockFlushOps
              rw [ite_ff hstep_cond']
              dsimp only
              rw [hsc₀', hstep_sc]
              dsimp only
              rw [ite_tt hflush_st]
              simp only [hb2_st, hhb2_pq, ↓reduceDIte]
              have hpos_eq : st₀.pos.1 + 1 = pos + 1 := congrArg (· + 1) hst_pos'
              have he1 : (⟨2 * (st₀.pos.1 / pqBlockLen N) + 1, by omega⟩ : Fin (pqNumEpochs N)) =
                  (⟨2 * (pos / B) + 1, by omega⟩ : Fin (pqNumEpochs N)) := by
                apply Fin.ext
                change 2 * (st₀.pos.1 / B) + 1 = 2 * (pos / B) + 1
                rw [hst_pos']
              have he2 : (⟨2 * (st₀.pos.1 / pqBlockLen N) + 2, hb2_st⟩ : Fin (pqNumEpochs N)) =
                  (⟨2 * (pos / B) + 2, hhb2_pq⟩ : Fin (pqNumEpochs N)) := by
                apply Fin.ext
                change 2 * (st₀.pos.1 / B) + 2 = 2 * (pos / B) + 2
                rw [hst_pos']
              have hm1 : (sc₁.E.map fun u =>
                  ((⟨2 * (st₀.pos.1 / pqBlockLen N) + 1, by omega⟩ : Fin (pqNumEpochs N)), false, u)) =
                  sc₁.E.map fun u =>
                    ((⟨2 * (pos / B) + 1, by omega⟩ : Fin (pqNumEpochs N)), false, u) :=
                List.map_congr_left fun u _ => Prod.ext he1 rfl
              have hm2 : ((if 0 < sc₁.w then [sc₁.w] else []).map fun u =>
                  ((⟨2 * (st₀.pos.1 / pqBlockLen N) + 1, by omega⟩ : Fin (pqNumEpochs N)), true, u)) =
                  (if 0 < sc₁.w then [sc₁.w] else []).map fun u =>
                    ((⟨2 * (pos / B) + 1, by omega⟩ : Fin (pqNumEpochs N)), true, u) :=
                List.map_congr_left fun u _ => Prod.ext he1 rfl
              have hm3 : ((if 0 < sc₁.w then [sc₁.w] else []).map fun u =>
                  ((⟨2 * (st₀.pos.1 / pqBlockLen N) + 2, hb2_st⟩ : Fin (pqNumEpochs N)), false, u)) =
                  (if 0 < sc₁.w then [sc₁.w] else []).map fun u =>
                    ((⟨2 * (pos / B) + 2, hhb2_pq⟩ : Fin (pqNumEpochs N)), false, u) :=
                List.map_congr_left fun u _ => Prod.ext he2 rfl
              have hm4 : ((sortNatList sc₁.I).map fun u =>
                  ((⟨2 * (st₀.pos.1 / pqBlockLen N) + 2, hb2_st⟩ : Fin (pqNumEpochs N)), true, u)) =
                  (sortNatList sc₁.I).map fun u =>
                    ((⟨2 * (pos / B) + 2, hhb2_pq⟩ : Fin (pqNumEpochs N)), true, u) :=
                List.map_congr_left fun u _ => Prod.ext he2 rfl
              have hops_eq :
                  ((sc₁.E.map fun u =>
                      ((⟨2 * (st₀.pos.1 / pqBlockLen N) + 1, by omega⟩ : Fin (pqNumEpochs N)), false, u)) ++
                    ((if 0 < sc₁.w then [sc₁.w] else []).map fun u =>
                      ((⟨2 * (st₀.pos.1 / pqBlockLen N) + 1, by omega⟩ : Fin (pqNumEpochs N)), true, u)) ++
                    ((if 0 < sc₁.w then [sc₁.w] else []).map fun u =>
                      ((⟨2 * (st₀.pos.1 / pqBlockLen N) + 2, hb2_st⟩ : Fin (pqNumEpochs N)), false, u)) ++
                    ((sortNatList sc₁.I).map fun u =>
                      ((⟨2 * (st₀.pos.1 / pqBlockLen N) + 2, hb2_st⟩ : Fin (pqNumEpochs N)), true, u))) =
                  ((sc₁.E.map fun u =>
                      ((⟨2 * (pos / B) + 1, by omega⟩ : Fin (pqNumEpochs N)), false, u)) ++
                    ((if 0 < sc₁.w then [sc₁.w] else []).map fun u =>
                      ((⟨2 * (pos / B) + 1, by omega⟩ : Fin (pqNumEpochs N)), true, u)) ++
                    ((if 0 < sc₁.w then [sc₁.w] else []).map fun u =>
                      ((⟨2 * (pos / B) + 2, hhb2_pq⟩ : Fin (pqNumEpochs N)), false, u)) ++
                    ((sortNatList sc₁.I).map fun u =>
                      ((⟨2 * (pos / B) + 2, hhb2_pq⟩ : Fin (pqNumEpochs N)), true, u))) := by
                rw [hm1, hm2, hm3, hm4]
              exact congr
                (congrArg (fun p => pqStreamPack p false subCheckInit) hpos_eq)
                (congrArg (pqHashRun α (pqStreamUnpackHash st₀)) hops_eq)
            have hhash_eq : pqHashRun α (pqStreamUnpackHash st₀) (blockFlushOps U N (pos / B) sc₁) =
                pqHashRun α (pqHashInit (pqNumEpochs N) U (pqHashPrime U N))
                  (taggedOps (prefixEpochs U N w (pos / B + 1))) := by
              rw [hhash₀', hpref₁_eq, pqHashRun_append]
            have hex := pqHashRun_exact (prefixEpochs U N w (pos / B + 1)) hform₁ α
              (taggedOps (prefixEpochs U N w (pos / B + 1))) [] (by simp)
            have hkeys_full := taggedOps_all_keys (prefixEpochs U N w (pos / B + 1)) hform₁
            have hfU : ∀ k, (pqHashRun α (pqHashInit (pqNumEpochs N) U (pqHashPrime U N))
                (taggedOps (prefixEpochs U N w (pos / B + 1)))).f k ≤ U := by
              intro k; rw [hex.1]
              exact pqCheckRun_f_le_U _ (fun o ho => (hkeys_full o ho).2)
                (pqCheckInit (pqNumEpochs N) U) (fun _ => Nat.zero_le U) k
            have hbd := pqCheckRun_entry_bounds (taggedOps (prefixEpochs U N w (pos / B + 1)))
              (pqCheckInit (pqNumEpochs N) U) 0 (fun _ _ => by simp [pqCheckInit])
            have hyB : ∀ k, -(N : Int) ≤ (pqHashRun α (pqHashInit (pqNumEpochs N) U (pqHashPrime U N))
                (taggedOps (prefixEpochs U N w (pos / B + 1)))).yAtF k ∧
                (pqHashRun α (pqHashInit (pqNumEpochs N) U (pqHashPrime U N))
                  (taggedOps (prefixEpochs U N w (pos / B + 1)))).yAtF k ≤ N := fun k => by
              rw [hex.2.1 k]
              have hk' := hbd k ⟨(pqCheckRun (pqCheckInit (pqNumEpochs N) U)
                (taggedOps (prefixEpochs U N w (pos / B + 1)))).f k,
                Nat.lt_succ_of_le (by rw [← hex.1]; exact hfU k)⟩
              omega
            have hzB : ∀ k, -(N : Int) ≤ (pqHashRun α (pqHashInit (pqNumEpochs N) U (pqHashPrime U N))
                (taggedOps (prefixEpochs U N w (pos / B + 1)))).zAtF k ∧
                (pqHashRun α (pqHashInit (pqNumEpochs N) U (pqHashPrime U N))
                  (taggedOps (prefixEpochs U N w (pos / B + 1)))).zAtF k ≤ N := fun k => by
              rw [hex.2.2.1 k]
              have hk' := hbd k ⟨(pqCheckRun (pqCheckInit (pqNumEpochs N) U)
                (taggedOps (prefixEpochs U N w (pos / B + 1)))).f k,
                Nat.lt_succ_of_le (by rw [← hex.1]; exact hfU k)⟩
              omega
            change (if (pqStreamStep α op st₀).bad = true then _ else _)
            rw [hstep_eq, hhash_eq]
            let H₁ := pqHashRun α (pqHashInit (pqNumEpochs N) U (pqHashPrime U N))
              (taggedOps (prefixEpochs U N w (pos / B + 1)))
            have hpack_bad : (pqStreamPack (pos + 1) false subCheckInit H₁).bad = false := rfl
            have hpack_pos : (pqStreamPack (pos + 1) false subCheckInit H₁).pos.1 = pos + 1 := by
              simp [pqStreamPack, clampNatFin, Nat.lt_succ_of_le hpos']
            have hpack_sc : pqStreamUnpackSC (pqStreamPack (pos + 1) false subCheckInit H₁) =
                subCheckInit :=
              pqStreamPack_unpackSC (pos + 1) false subCheckInit H₁ (by simp [subCheckInit])
                (by simp [subCheckInit]) (fun _ h => by simp [subCheckInit] at h)
                (fun _ h => by simp [subCheckInit] at h) (by simp [subCheckInit])
                (by simp [subCheckInit])
            have hpack_hash : pqStreamUnpackHash (pqStreamPack (pos + 1) false subCheckInit H₁) = H₁ :=
              pqStreamPack_unpackHash (pos + 1) false subCheckInit H₁ hfU hyB hzB
            rw [hpack_bad, hfl₁, hcur₁_eq]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨hpack_pos, htake ▸ hkeys₁, hblks₁, ⟨subCheckInit, rfl, hpack_sc⟩, hpack_hash⟩
          · have h1 : pos % B + 1 < B := by
              have hlt := Nat.mod_lt pos hB
              by_contra hge
              have heqB : pos % B + 1 = B := by omega
              have : (pos + 1) % B = 0 := by
                have hdm : B * (pos / B) + pos % B = pos := Nat.div_add_mod pos B
                rw [show pos + 1 = (pos / B + 1) * B by rw [Nat.succ_mul]; rw [Nat.mul_comm (pos / B) B]; omega,
                  Nat.mul_mod_left]
              exact hflush (Or.inl this)
            have hdiv' : (pos + 1) / B = pos / B := by
              have hdm : B * (pos / B) + pos % B = pos := Nat.div_add_mod pos B
              rw [show pos + 1 = (pos / B) * B + (pos % B + 1) by rw [Nat.mul_comm (pos / B) B]; omega]
              rw [Nat.add_comm ((pos / B) * B), Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h1,
                Nat.zero_add]
            have hmod' : (pos + 1) % B = pos % B + 1 := by
              rw [Nat.add_mod, show 1 % B = 1 from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1]
            have hnflush' : ¬ (pos + 1 = N ∨ (pos + 1) % pqBlockLen N = 0) :=
              fun h => hflush h.symm
            have hfl₁ : flushedCount N (pos + 1) = pos / B := by
              unfold flushedCount; dsimp only; rw [ite_ff hnflush']; exact hdiv'
            have hcur₁_eq : curPrefixSlice w N (pos + 1) = curPrefixSlice w N pos ++ [op] := by
              unfold curPrefixSlice; dsimp only; rw [ite_ff hnflush']
              change (blockSlice w B ((pos + 1) / B)).take ((pos + 1) % B) = _
              rw [hdiv', hmod']; exact hcur_step.symm
            have hstep_eq : pqStreamStep α op st₀ =
                pqStreamPack (pos + 1) false sc₁ (pqStreamUnpackHash st₀) := by
              have hflush_st : ¬ ((st₀.pos.1 + 1) % pqBlockLen N = 0 ∨ st₀.pos.1 + 1 = N) := by
                rw [hst_pos']; exact hflush
              unfold pqStreamStep
              rw [ite_ff hstep_cond]
              dsimp only
              rw [hsc₀', hstep_sc]
              dsimp only
              rw [ite_ff hflush_st, hst_pos']
            have hpack_sc : pqStreamUnpackSC (pqStreamPack (pos + 1) false sc₁ (pqStreamUnpackHash st₀)) = sc₁ :=
              pqStreamPack_unpackSC (pos + 1) false sc₁ _ hsc₁_fU
                (if hw0 : 0 < sc₁.w then (hsc₁_ks.2.2 hw0).2 else by omega)
                (fun v hv => (hsc₁_ks.1 v hv).2) (fun v hv => (hsc₁_ks.2.1 v hv).2)
                hsc₁_Elen hsc₁_Ilen
            have hpack_hash : pqStreamUnpackHash (pqStreamPack (pos + 1) false sc₁ (pqStreamUnpackHash st₀)) =
                pqHashRun α (pqHashInit (pqNumEpochs N) U (pqHashPrime U N))
                  (taggedOps (prefixEpochs U N w (pos / B))) := by
              rw [pqStreamPack_unpackHash (pos + 1) false sc₁ (pqStreamUnpackHash st₀)
                (fun k => Nat.lt_succ_iff.mp (st₀.f k).isLt)
                (fun k => ⟨by have := (st₀.yAtF k).isLt; dsimp only [pqStreamUnpackHash]; omega,
                  by have := (st₀.yAtF k).isLt; dsimp only [pqStreamUnpackHash]; omega⟩)
                (fun k => ⟨by have := (st₀.zAtF k).isLt; dsimp only [pqStreamUnpackHash]; omega,
                  by have := (st₀.zAtF k).isLt; dsimp only [pqStreamUnpackHash]; omega⟩)]
              exact hhash₀'
            change (if (pqStreamStep α op st₀).bad = true then _ else _)
            rw [hstep_eq]
            have hpack_bad : (pqStreamPack (pos + 1) false sc₁ (pqStreamUnpackHash st₀)).bad = false := rfl
            have hpack_pos : (pqStreamPack (pos + 1) false sc₁ (pqStreamUnpackHash st₀)).pos.1 = pos + 1 := by
              simp [pqStreamPack, clampNatFin, Nat.lt_succ_of_le hpos']
            rw [hpack_bad, hfl₁, hcur₁_eq]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨hpack_pos, htake ▸ hkeys₁, hblks₀, ⟨sc₁, hsc₁_run, hpack_sc⟩, hpack_hash⟩
      · have hbad₁ : (pqStreamStep α op st₀).bad = true := by
          simp [pqStreamStep, hbad₀, hop_rng]
        change (if (pqStreamStep α op st₀).bad = true then _ else _)
        rw [hbad₁]
        simp only [↓reduceIte]
        left
        intro h
        exact hop_rng (h op (List.mem_append_right _ (List.mem_singleton_self _)))

/-- **Streaming Memory Bound (`pqStreamBits_le`):**
For `1 ≤ U` and `1 ≤ N`, `pqStreamAlg U N` uses at most
`36 * √N * (⌈log₂(U + 2)⌉ + ⌈log₂(N + 2)⌉ + 1)` bits (`CCK10` Theorem 4.5 space bound). -/
theorem pqStreamBits_le {U N : Nat} (_hU : 1 ≤ U) (hN : 1 ≤ N) :
    pqStreamBits U N ≤
      36 * Nat.sqrt N * (Nat.clog 2 (U + 2) + Nat.clog 2 (N + 2) + 1) := by
  let S := Nat.sqrt N
  let LU := Nat.clog 2 (U + 2)
  let LN := Nat.clog 2 (N + 2)
  have hS_pos : 1 ≤ S := by
    rw [Nat.le_sqrt]; omega
  have hB_eq : pqBlockLen N = S := by
    unfold pqBlockLen; exact max_eq_right hS_pos
  have hN_lt : N < (S + 1) ^ 2 := by
    rw [← Nat.sqrt_lt']; exact Nat.lt_succ_self S
  have hS_le_N : S ≤ N := Nat.sqrt_le_self N
  have hK_le_3S : pqNumBlocks N ≤ 3 * S := by
    unfold pqNumBlocks
    rw [hB_eq, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hS_pos]
    have hsq : N ≤ S * S + 2 * S := by
      have : (S + 1) ^ 2 = S * S + 2 * S + 1 := by ring
      omega
    have hSS : S ≤ S * S := Nat.le_mul_self S
    have h1 : N + S - 1 < N + S := by omega
    nlinarith
  have hK_le_N : pqNumBlocks N ≤ N := by
    unfold pqNumBlocks
    rw [hB_eq, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hS_pos]
    have hNS : N ≤ N * S := Nat.le_mul_of_pos_right N hS_pos
    have h1 : N + S - 1 < N + S := by omega
    nlinarith
  have hr_le_8S : pqNumEpochs N ≤ 8 * S := by
    unfold pqNumEpochs; omega
  have hr1_le_2N : pqNumEpochs N + 1 ≤ 4 * (N + 2) := by
    unfold pqNumEpochs; omega
  have hpow_U : U + 1 ≤ 2 ^ LU := (Nat.le_trans (by omega) (Nat.le_pow_clog (by decide) (U + 2)))
  have hpow_N : N + 1 ≤ 2 ^ LN := (Nat.le_trans (by omega) (Nat.le_pow_clog (by decide) (N + 2)))
  have hpow_N2 : N + 2 ≤ 2 ^ LN := Nat.le_pow_clog (by decide) (N + 2)
  have hpow_B : pqBlockLen N + 1 ≤ 2 ^ LN := by rw [hB_eq]; exact le_trans (by omega) hpow_N2
  have hpow_2N : 2 * N + 1 ≤ 2 ^ (LN + 1) := by
    calc 2 * N + 1 ≤ 2 * (N + 2) := by omega
      _ ≤ 2 * 2 ^ LN := Nat.mul_le_mul_left 2 hpow_N2
      _ = 2 ^ (LN + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp_le : pqHashPrime U N ≤ 2 ^ (LU + 3 * LN + 3) := by
    have h1 : 2 * N + 1 ≤ 2 ^ (LU + 3 * LN + 2) := by
      calc 2 * N + 1 ≤ 2 ^ (LN + 1) := hpow_2N
        _ ≤ 2 ^ (LU + 3 * LN + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (pqNumEpochs N + 1) * (U + 1) * max 1 (N ^ 2) ≤ 2 ^ (LU + 3 * LN + 2) := by
      have hmax : max 1 (N ^ 2) ≤ 2 ^ (2 * LN) := by
        rw [max_eq_right (by nlinarith)]
        calc N ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (2 ^ LN) ^ 2 := Nat.pow_le_pow_left hpow_N2 2
          _ = 2 ^ (2 * LN) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hr_pow : pqNumEpochs N + 1 ≤ 2 ^ (LN + 2) := by
        calc pqNumEpochs N + 1 ≤ 4 * (N + 2) := hr1_le_2N
          _ ≤ 4 * 2 ^ LN := Nat.mul_le_mul_left 4 hpow_N2
          _ = 2 ^ 2 * 2 ^ LN := by norm_num
          _ = 2 ^ (LN + 2) := by rw [← Nat.pow_add, Nat.add_comm]
      calc (pqNumEpochs N + 1) * (U + 1) * max 1 (N ^ 2)
          ≤ 2 ^ (LN + 2) * 2 ^ LU * 2 ^ (2 * LN) :=
            Nat.mul_le_mul (Nat.mul_le_mul hr_pow hpow_U) hmax
        _ = 2 ^ (LU + 3 * LN + 2) := by
            simp only [← Nat.pow_add]; congr 1; ring
    have hbd : pqHashPrimeBound U N ≤ 2 ^ (LU + 3 * LN + 2) := max_le h1 h2
    calc pqHashPrime U N ≤ 2 * pqHashPrimeBound U N := pqHashPrime_le U N
      _ ≤ 2 * 2 ^ (LU + 3 * LN + 2) := Nat.mul_le_mul_left 2 hbd
      _ = 2 ^ (LU + 3 * LN + 2) * 2 := Nat.mul_comm _ _
      _ = 2 ^ (LU + 3 * LN + 3) := (Nat.pow_succ 2 (LU + 3 * LN + 2)).symm
  have hcard_le : Fintype.card (PQStreamRep U N) ≤
      2 ^ (36 * S * (LU + LN + 1)) := by
    rw [pqStreamRep_card_eq]
    have hU2 : (U + 1) ^ 2 ≤ 2 ^ (2 * LU) := by
      calc (U + 1) ^ 2 ≤ (2 ^ LU) ^ 2 := Nat.pow_le_pow_left hpow_U 2
        _ = 2 ^ (2 * LU) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hB2 : (pqBlockLen N + 1) ^ 2 ≤ 2 ^ (2 * LN) := by
      calc (pqBlockLen N + 1) ^ 2 ≤ (2 ^ LN) ^ 2 := Nat.pow_le_pow_left hpow_B 2
        _ = 2 ^ (2 * LN) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hUB : (U + 1) ^ (2 * pqBlockLen N) ≤ 2 ^ (2 * S * LU) := by
      rw [hB_eq]
      calc (U + 1) ^ (2 * S) ≤ (2 ^ LU) ^ (2 * S) := Nat.pow_le_pow_left hpow_U (2 * S)
        _ = 2 ^ (2 * S * LU) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hUr : (U + 1) ^ pqNumEpochs N ≤ 2 ^ (8 * S * LU) := by
      calc (U + 1) ^ pqNumEpochs N ≤ (2 ^ LU) ^ pqNumEpochs N :=
            Nat.pow_le_pow_left hpow_U _
        _ = 2 ^ (pqNumEpochs N * LU) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (8 * S * LU) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right LU hr_le_8S)
    have hNr : (2 * N + 1) ^ (2 * pqNumEpochs N) ≤ 2 ^ (16 * S * (LN + 1)) := by
      calc (2 * N + 1) ^ (2 * pqNumEpochs N) ≤ (2 ^ (LN + 1)) ^ (2 * pqNumEpochs N) :=
            Nat.pow_le_pow_left hpow_2N _
        _ = 2 ^ (2 * pqNumEpochs N * (LN + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (16 * S * (LN + 1)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (LN + 1) (by omega))
    have hp3 : pqHashPrime U N ^ 3 ≤ 2 ^ (3 * LU + 9 * LN + 9) := by
      calc pqHashPrime U N ^ 3 ≤ (2 ^ (LU + 3 * LN + 3)) ^ 3 := Nat.pow_le_pow_left hp_le 3
        _ = 2 ^ (3 * LU + 9 * LN + 9) := by rw [← Nat.pow_mul]; congr 1; ring
    have hprod_le :
        (N + 1) * 2 * ((U + 1) ^ 2 * (pqBlockLen N + 1) ^ 2 * (U + 1) ^ (2 * pqBlockLen N)) *
          ((U + 1) ^ pqNumEpochs N * (2 * N + 1) ^ (2 * pqNumEpochs N) * pqHashPrime U N ^ 3) ≤
        2 ^ LN * 2 ^ 1 * (2 ^ (2 * LU) * 2 ^ (2 * LN) * 2 ^ (2 * S * LU)) *
          (2 ^ (8 * S * LU) * 2 ^ (16 * S * (LN + 1)) * 2 ^ (3 * LU + 9 * LN + 9)) := by
      have h2_pow : 2 ≤ 2 ^ 1 := le_rfl
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul hpow_N h2_pow)
          (Nat.mul_le_mul (Nat.mul_le_mul hU2 hB2) hUB))
        (Nat.mul_le_mul (Nat.mul_le_mul hUr hNr) hp3)
    refine hprod_le.trans ?_
    simp only [← Nat.pow_add]
    refine Nat.pow_le_pow_right (by decide) ?_
    have hc1 : (10 * S + 5) * LU ≤ 36 * S * LU := Nat.mul_le_mul_right LU (by omega)
    have hc2 : (16 * S + 12) * LN ≤ 36 * S * LN := Nat.mul_le_mul_right LN (by omega)
    have hc3 : 16 * S + 10 ≤ 36 * S := by omega
    have hlhs : LN + 1 + (2 * LU + 2 * LN + 2 * S * LU) +
        (8 * S * LU + 16 * S * (LN + 1) + (3 * LU + 9 * LN + 9)) =
        (10 * S + 5) * LU + (16 * S + 12) * LN + (16 * S + 10) := by ring
    have hrhs : 36 * S * (LU + LN + 1) = 36 * S * LU + 36 * S * LN + 36 * S := by ring
    rw [hlhs, hrhs]
    omega
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr hcard_le

private theorem validPQ_blockSlice_subCheck_some {w : List PQOp} (hpos : ∀ op ∈ w, 1 ≤ op.val)
    (hvalid : ValidPQ w) (B b : Nat) :
    ∃ sc, subCheckRun (some subCheckInit) (blockSlice w B b) = some sc := by
  let p1 := w.take (b * B)
  let p2 := blockSlice w B b
  let p3 := (w.drop (b * B)).drop B
  have hsplit : w = p1 ++ p2 ++ p3 := by
    dsimp only [p1, p2, p3, blockSlice]
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hp1_pos : ∀ op ∈ p1, 1 ≤ op.val := fun op hop => hpos op (List.mem_of_mem_take hop)
  have hp2_pos : ∀ op ∈ p2, 1 ≤ op.val := fun op hop => hpos op (blockSlice_mem hop)
  cases h : subCheckRun (some subCheckInit) p2 with
  | some _ => exact ⟨_, rfl⟩
  | none =>
    exfalso
    exact (lem_4_10_sub_check_exact p2 hp2_pos).2.1 h p1 p3 hp1_pos (hsplit ▸ hvalid)

private theorem taggedOps_prefixEpochs_full_len_le {U N : Nat} {w : List PQOp}
    (hw : w.length = N)
    (hblks : ∀ b : Fin (pqNumBlocks N),
      ∃ sc, subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b.1) = some sc) :
    (taggedOps (prefixEpochs U N w (pqNumBlocks N))).length ≤ N := by
  have hk_sum : ∀ k, k ≤ pqNumBlocks N →
      (taggedOps (prefixEpochs U N w k)).length ≤
        ((List.finRange k).map fun b : Fin k => (blockSlice w (pqBlockLen N) b.1).length).sum := by
    intro k
    induction k with
    | zero => intro _; simp [taggedOps_prefixEpochs_zero]
    | succ k ih =>
      intro hk
      obtain ⟨sc, hsc⟩ := hblks ⟨k, hk⟩
      rw [taggedOps_prefixEpochs_succ hk hsc, List.length_append, List.finRange_succ_last,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, List.map_map]
      have hsub : (List.map ((fun b : Fin (k + 1) =>
          (blockSlice w (pqBlockLen N) b.1).length) ∘ Fin.castSucc) (List.finRange k)).sum =
          ((List.finRange k).map fun b : Fin k => (blockSlice w (pqBlockLen N) b.1).length).sum := rfl
      rw [hsub]
      have hlen_flush : (blockFlushOps U N k sc).length ≤ (blockSlice w (pqBlockLen N) k).length := by
        unfold blockFlushOps
        have hb2 : 2 * k + 2 < pqNumEpochs N := by unfold pqNumEpochs; omega
        simp only [hb2, ↓reduceDIte, List.length_append, List.length_map, sortNatList_length]
        have hinv := (subCheckRun_invs (blockSlice w (pqBlockLen N) k) subCheckInit sc hsc
          (by simp [subCheckInit]) (fun _ he => by simp [subCheckInit] at he)).2.2.2
        simp only [subCheckInit, List.length_nil] at hinv
        by_cases hwp : 0 < sc.w <;> simp [hwp] at hinv ⊢ <;> omega
      exact Nat.add_le_add (ih (Nat.le_of_succ_le hk)) hlen_flush
  have hflat : ((List.finRange (pqNumBlocks N)).map fun b : Fin (pqNumBlocks N) =>
      (blockSlice w (pqBlockLen N) b.1).length).sum = w.length := by
    calc ((List.finRange (pqNumBlocks N)).map fun b : Fin (pqNumBlocks N) =>
          (blockSlice w (pqBlockLen N) b.1).length).sum
        = (((List.finRange (pqNumBlocks N)).map fun b : Fin (pqNumBlocks N) =>
            blockSlice w (pqBlockLen N) b.1).map List.length).sum := by
          rw [List.map_map]; rfl
      _ = ((List.finRange (pqNumBlocks N)).map fun b : Fin (pqNumBlocks N) =>
            blockSlice w (pqBlockLen N) b.1).flatten.length := List.length_flatten.symm
      _ = w.length := by rw [blockSlice_flatten_eq hw]
  calc (taggedOps (prefixEpochs U N w (pqNumBlocks N))).length
      ≤ _ := hk_sum (pqNumBlocks N) le_rfl
    _ = w.length := hflat
    _ = N := hw

private theorem zmod_isDomain (p : Nat) (hp : Nat.Prime p) : IsDomain (ZMod p) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Nontrivial (ZMod p) := by
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one] at hv
    exact Nat.zero_ne_one hv
  have : NoZeroDivisors (ZMod p) := ⟨fun {a b} hab => by
    have hv : (a * b).val = 0 := by rw [hab, ZMod.val_zero]
    rw [ZMod.val_mul] at hv
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hv) with ha | hb
    · exact Or.inl ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt ha (ZMod.val_lt a)))
    · exact Or.inr ((ZMod.val_eq_zero b).mp (Nat.eq_zero_of_dvd_of_lt hb (ZMod.val_lt b)))⟩
  exact NoZeroDivisors.to_isDomain (ZMod p)

private noncomputable def pqDiffPoly {r U : Nat} (p : Nat)
    (A B : Fin r → Fin (U + 1) → Int) : MvPolynomial (Fin 1) (ZMod p) :=
  ∑ k : Fin r, ∑ u : Fin (U + 1),
    MvPolynomial.monomial (Finsupp.single 0 (k.1 * (U + 1) + u.1)) ((A k u - B k u : Int) : ZMod p)

private theorem pqDiffPoly_eval {r U p : Nat} (A B : Fin r → Fin (U + 1) → Int) (α : ZMod p) :
    MvPolynomial.eval (fun _ => α) (pqDiffPoly p A B) = pqPolyEval p A α - pqPolyEval p B α := by
  unfold pqDiffPoly pqPolyEval
  simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod_single_index, pow_zero]
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private theorem pqDiffPoly_totalDegree_le {r U p : Nat} (A B : Fin r → Fin (U + 1) → Int) :
    (pqDiffPoly p A B).totalDegree ≤ r * (U + 1) := by
  unfold pqDiffPoly
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  by_contra hgt
  push Not at hgt
  have hzero : ∀ k : Fin r, (∑ u : Fin (U + 1),
      (MvPolynomial.monomial (Finsupp.single 0 (k.1 * (U + 1) + u.1))
        ((A k u - B k u : Int) : ZMod p))).coeff m = 0 := fun k => by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso
      have hsum : m.sum (fun _ e => e) = k.1 * (U + 1) + u.1 := by
        rw [← heq, Finsupp.sum_single_index rfl]
      have hk_lt : k.1 < r := k.isLt
      have hu_lt : u.1 < U + 1 := u.isLt
      have hle : k.1 * (U + 1) + u.1 ≤ (r - 1) * (U + 1) + U := by
        have hk1 : k.1 ≤ r - 1 := Nat.le_pred_of_lt hk_lt
        have hu1 : u.1 ≤ U := Nat.lt_succ_iff.mp hu_lt
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hk1) hu1
      have hle2 : (r - 1) * (U + 1) + U ≤ r * (U + 1) := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exact absurd hk_lt (Nat.not_lt_zero _)
        · have : r = (r - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.succ_mul]
          omega
      omega
    · rfl
  simp only [hzero, Finset.sum_const_zero, ne_eq, not_true_eq_false] at hm

private theorem pqDiffPoly_ne_zero {r U p : Nat} (_hp : 0 < p)
    (A B : Fin r → Fin (U + 1) → Int)
    (k₀ : Fin r) (u₀ : Fin (U + 1)) (hne : A k₀ u₀ ≠ B k₀ u₀)
    (habs : (A k₀ u₀ - B k₀ u₀).natAbs < p) :
    pqDiffPoly p A B ≠ 0 := by
  intro h0
  let target : Fin 1 →₀ Nat := Finsupp.single 0 (k₀.1 * (U + 1) + u₀.1)
  have hcoeff := congrArg (fun Q : MvPolynomial (Fin 1) (ZMod p) => Q.coeff target) h0
  change (pqDiffPoly p A B).coeff target = (0 : ZMod p) at hcoeff
  unfold pqDiffPoly at hcoeff
  rw [MvPolynomial.coeff_sum] at hcoeff
  have hinner : ∀ k : Fin r, (∑ u : Fin (U + 1),
      (MvPolynomial.monomial (Finsupp.single 0 (k.1 * (U + 1) + u.1))
        ((A k u - B k u : Int) : ZMod p))).coeff target =
      if k = k₀ then ((A k₀ u₀ - B k₀ u₀ : Int) : ZMod p) else 0 := fun k => by
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ u : Fin (U + 1),
        (MvPolynomial.monomial (Finsupp.single 0 (k.1 * (U + 1) + u.1))
          ((A k u - B k u : Int) : ZMod p)).coeff target =
        if k = k₀ ∧ u = u₀ then ((A k₀ u₀ - B k₀ u₀ : Int) : ZMod p) else 0 := fun u => by
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq hku hku
      · rcases hku with ⟨rfl, rfl⟩; rfl
      · exfalso
        have hval := congrArg (fun f : Fin 1 →₀ Nat => f 0) heq
        simp only [target, Finsupp.single_eq_same] at hval
        have hdiv1 : (k.1 * (U + 1) + u.1) / (U + 1) = k.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos U),
            Nat.div_eq_of_lt u.isLt, Nat.zero_add]
        have hdiv0 : (k₀.1 * (U + 1) + u₀.1) / (U + 1) = k₀.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos U),
            Nat.div_eq_of_lt u₀.isLt, Nat.zero_add]
        have hmod1 : (k.1 * (U + 1) + u.1) % (U + 1) = u.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        have hmod0 : (k₀.1 * (U + 1) + u₀.1) % (U + 1) = u₀.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u₀.isLt]
        have hk_eq : k = k₀ := Fin.ext (by rw [← hdiv1, ← hdiv0, hval])
        have hu_eq : u = u₀ := Fin.ext (by rw [← hmod1, ← hmod0, hval])
        exact hku ⟨hk_eq, hu_eq⟩
      · exfalso
        rcases hku with ⟨rfl, rfl⟩
        exact heq rfl
      · rfl
    rw [Finset.sum_congr rfl fun u _ => hterm u]
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [hk]
  have hsum_k : (∑ k : Fin r, if k = k₀ then ((A k₀ u₀ - B k₀ u₀ : Int) : ZMod p) else 0) =
      ((A k₀ u₀ - B k₀ u₀ : Int) : ZMod p) := by
    rw [Finset.sum_eq_single k₀ (fun k _ hk => ite_ff hk) (fun h => absurd (Finset.mem_univ k₀) h)]
    exact ite_tt rfl
  rw [Finset.sum_congr rfl fun k _ => hinner k, hsum_k] at hcoeff
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcoeff
  have hdvd : p ∣ (A k₀ u₀ - B k₀ u₀).natAbs := Int.ofNat_dvd_left.mp hcoeff
  have hpos_abs : 0 < (A k₀ u₀ - B k₀ u₀).natAbs :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hle_abs : p ≤ (A k₀ u₀ - B k₀ u₀).natAbs := Nat.le_of_dvd hpos_abs hdvd
  omega

private theorem pqStreamAlg_complete {U N : Nat} (hN : 1 ≤ N)
    (w : List PQOp) (hw : w.length = N) (hvalid : ValidPQBounded U w)
    (α : ZMod (pqHashPrime U N)) : (pqStreamAlg U N).evalOut w α = true := by
  have hinv := pqStreamRun_inv hN w hw α N le_rfl
  rw [List.take_of_length_le hw.le, flushedCount_full N, curPrefixSlice_full w N] at hinv
  let st := w.foldl (fun acc op => pqStreamStep α op acc) (pqStreamInit U N)
  dsimp only at hinv
  change (if st.bad = true then _ else _) at hinv
  have hnot_bad : st.bad = false := by
    cases hb : st.bad
    · rfl
    · exfalso
      rw [hb] at hinv
      simp only [↓reduceIte] at hinv
      rcases hinv with hbad_keys | ⟨b, _, hnone⟩ | hcur_none
      · exact hbad_keys hvalid.1
      · obtain ⟨sc, hsc⟩ :=
          validPQ_blockSlice_subCheck_some (fun op hop => (hvalid.1 op hop).1) hvalid.2
            (pqBlockLen N) b
        rw [hsc] at hnone; cases hnone
      · simp [subCheckRun] at hcur_none
  rw [hnot_bad] at hinv
  simp only [Bool.false_eq_true, ↓reduceIte] at hinv
  rcases hinv with ⟨hst_pos, _, hblks, _, hhash⟩
  have hform := prefixEpochs_valid w (pqNumBlocks N) le_rfl hvalid.1
  have hblks_fin : ∀ b : Fin (pqNumBlocks N),
      ∃ sc, subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b.1) = some sc :=
    fun b => hblks b.1 b.isLt
  have hvalid_epochs : ValidPQ (epochsToList (prefixEpochs U N w (pqNumBlocks N))) := by
    rw [epochsToList_prefixEpochs_full w hblks_fin]
    let blocks := (List.finRange (pqNumBlocks N)).map fun b : Fin (pqNumBlocks N) =>
      blockSlice w (pqBlockLen N) b.1
    have hblks_pos : ∀ blk ∈ blocks, ∀ op ∈ blk, 1 ≤ op.val := by
      intro blk hblk op hop
      rw [List.mem_map] at hblk
      rcases hblk with ⟨b, _, rfl⟩
      exact (hvalid.1 op (blockSlice_mem hop)).1
    have hblks_scs : ∀ blk ∈ blocks,
        ∃ sc, subCheckRun (some subCheckInit) blk = some sc := by
      intro blk hblk
      rw [List.mem_map] at hblk
      rcases hblk with ⟨b, _, rfl⟩
      exact hblks_fin b
    have heqv := validPQ_blocks_flatten_iff blocks [] (fun _ h => by simp at h)
      hblks_pos hblks_scs
    simp only [List.nil_append] at heqv
    have hmap_eq : (blocks.map fun blk =>
        match subCheckRun (some subCheckInit) blk with
        | some sc => subCheckOut sc | none => []).flatten =
        ((List.finRange (pqNumBlocks N)).map fun b : Fin (pqNumBlocks N) =>
          match subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b.1) with
          | some sc => subCheckOut sc | none => []).flatten := by
      dsimp only [blocks]; simp [List.map_map, Function.comp_def]
    rw [← hmap_eq, ← heqv, blockSlice_flatten_eq hw]
    exact hvalid.2
  have hacc := (thm_4_8_pq_check_exact (prefixEpochs U N w (pqNumBlocks N)) hform).mpr
    hvalid_epochs
  rw [pqCheckAccepts_iff] at hacc
  have hex := pqHashRun_exact (prefixEpochs U N w (pqNumBlocks N)) hform α
    (taggedOps (prefixEpochs U N w (pqNumBlocks N))) [] (by simp)
  rw [pqStreamAlg_evalOut_eq]
  change ((!st.bad) && (st.pos.1 == N) && (st.hx == st.hz) && (st.hx == st.hy)) = true
  have heq_xz : st.hx = st.hz := by
    change (pqStreamUnpackHash st).hx = (pqStreamUnpackHash st).hz
    rw [hhash, hex.2.2.2.1, hex.2.2.2.2.2]
    congr 1; funext k u; exact (hacc k u).1
  have heq_xy : st.hx = st.hy := by
    change (pqStreamUnpackHash st).hx = (pqStreamUnpackHash st).hy
    rw [hhash, hex.2.2.2.1, hex.2.2.2.2.1]
    congr 1; funext k u; exact (hacc k u).2
  have hst_pos' : st.pos.1 = N := hst_pos
  simp [hnot_bad, hst_pos', heq_xz.symm, heq_xy.symm]

/-- **`CCK10 Theorem 4.5` (`thm_4_5_pq_streaming_ub`):**
For any universe bound `U ≥ 1` and stream length `N ≥ 1`, the `1`-pass randomized streaming
algorithm `pqStreamAlg U N` uses `pqStreamBits U N ≤ 36 * √N * (⌈log₂(U + 2)⌉ + ⌈log₂(N + 2)⌉ + 1)`
bits, has zero completeness error on `ValidPQBounded U w` (`evalOut w α = true` for every coin `α`),
and recognizes `ValidPQBounded U` on length-`N` streams with worst-case error at most `1 / N^2`. -/
theorem thm_4_5_pq_streaming_ub {U N : Nat} (hU : 1 ≤ U) (hN : 1 ≤ N) :
    pqStreamBits U N ≤ 36 * Nat.sqrt N * (Nat.clog 2 (U + 2) + Nat.clog 2 (N + 2) + 1) ∧
      (∀ w : List PQOp, w.length = N → ValidPQBounded U w →
        ∀ α : (pqStreamAlg U N).Coin, (pqStreamAlg U N).evalOut w α = true) ∧
      (pqStreamAlg U N).SolvesLangWithErr (ValidPQBounded U) N (1 / (N : ℝ) ^ 2) := by
  refine ⟨pqStreamBits_le hU hN, fun w hw hvalid α => pqStreamAlg_complete hN w hw hvalid α, ?_⟩
  intro w hw
  open Classical in
  by_cases hvalid : ValidPQBounded U w
  · have hzero : ∀ α : ZMod (pqHashPrime U N),
        ((pqStreamAlg U N).evalOut w α ≠ decide (ValidPQBounded U w)) ↔ False := fun α => by
      have hall := pqStreamAlg_complete hN w hw hvalid α
      simp [hvalid, hall]
    have hpe : probEvent (pqStreamAlg U N).coinDist
        (fun α => (pqStreamAlg U N).evalOut w α ≠ decide (ValidPQBounded U w)) = 0 := by
      unfold probEvent
      refine Finset.sum_eq_zero fun α _ => ?_
      simp [hzero α]
    rw [hpe]; positivity
  · by_cases hpre : (∀ op ∈ w, 1 ≤ op.val ∧ op.val ≤ U) ∧
        (∀ b : Fin (pqNumBlocks N),
          ∃ sc, subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b.1) = some sc)
    · obtain ⟨hkeys_w, hblks_fin⟩ := hpre
      have hform := prefixEpochs_valid w (pqNumBlocks N) le_rfl hkeys_w
      have hnot_vpq_epochs : ¬ ValidPQ (epochsToList (prefixEpochs U N w (pqNumBlocks N))) := by
        intro hvpq
        apply hvalid
        refine ⟨hkeys_w, ?_⟩
        rw [← blockSlice_flatten_eq hw]
        let blocks := (List.finRange (pqNumBlocks N)).map fun b : Fin (pqNumBlocks N) =>
          blockSlice w (pqBlockLen N) b.1
        have hblks_pos : ∀ blk ∈ blocks, ∀ op ∈ blk, 1 ≤ op.val := by
          intro blk hblk op hop; rw [List.mem_map] at hblk
          rcases hblk with ⟨b, _, rfl⟩; exact (hkeys_w op (blockSlice_mem hop)).1
        have hblks_scs : ∀ blk ∈ blocks,
            ∃ sc, subCheckRun (some subCheckInit) blk = some sc := by
          intro blk hblk; rw [List.mem_map] at hblk
          rcases hblk with ⟨b, _, rfl⟩; exact hblks_fin b
        have heqv := validPQ_blocks_flatten_iff blocks [] (fun _ h => by simp at h)
          hblks_pos hblks_scs
        simp only [List.nil_append] at heqv
        have hmap_eq : (blocks.map fun blk =>
            match subCheckRun (some subCheckInit) blk with
            | some sc => subCheckOut sc | none => []).flatten =
            ((List.finRange (pqNumBlocks N)).map fun b : Fin (pqNumBlocks N) =>
              match subCheckRun (some subCheckInit) (blockSlice w (pqBlockLen N) b.1) with
              | some sc => subCheckOut sc | none => []).flatten := by
          dsimp only [blocks]; simp [List.map_map, Function.comp_def]
        change ValidPQ blocks.flatten
        rw [heqv, hmap_eq, ← epochsToList_prefixEpochs_full w hblks_fin]
        exact hvpq
      let epochs := prefixEpochs U N w (pqNumBlocks N)
      let pqst := pqCheckRun (pqCheckInit (pqNumEpochs N) U) (taggedOps epochs)
      have hnot_acc : ¬ (pqCheckAccepts pqst = true) := by
        intro hacc
        exact hnot_vpq_epochs ((thm_4_8_pq_check_exact epochs hform).mp hacc)
      rw [pqCheckAccepts_iff] at hnot_acc
      push Not at hnot_acc
      have hdiff_ex : ∃ k₀ : Fin (pqNumEpochs N), ∃ u₀ : Fin (U + 1),
          pqst.X k₀ u₀ ≠ pqst.Z k₀ u₀ ∨ pqst.X k₀ u₀ ≠ pqst.Y k₀ u₀ := by
        obtain ⟨k₀, u₀, hk⟩ := hnot_acc
        by_cases hxz : pqst.X k₀ u₀ = pqst.Z k₀ u₀
        · exact ⟨k₀, u₀, Or.inr (hk hxz)⟩
        · exact ⟨k₀, u₀, Or.inl hxz⟩
      obtain ⟨k₀, u₀, hdiff⟩ := hdiff_ex
      have hlen_t : (taggedOps epochs).length ≤ N :=
        taggedOps_prefixEpochs_full_len_le hw hblks_fin
      have hbd := pqCheckRun_entry_bounds (taggedOps epochs)
        (pqCheckInit (pqNumEpochs N) U) 0 (fun _ _ => by simp [pqCheckInit])
      have hp_gt := pqHashPrime_gt U N
      have hp_prime := pqHashPrime_prime U N
      have hp_pos : 0 < pqHashPrime U N := hp_prime.pos
      have : IsDomain (ZMod (pqHashPrime U N)) := zmod_isDomain (pqHashPrime U N) hp_prime
      have hbound_entries :
          (pqst.X k₀ u₀ - pqst.Z k₀ u₀).natAbs < pqHashPrime U N ∧
          (pqst.X k₀ u₀ - pqst.Y k₀ u₀).natAbs < pqHashPrime U N := by
        have hk₀ := hbd k₀ u₀
        change -(0 + ((taggedOps epochs).length : Int)) ≤ pqst.X k₀ u₀ ∧
          pqst.X k₀ u₀ ≤ 0 + ((taggedOps epochs).length : Int) ∧
          -(0 + ((taggedOps epochs).length : Int)) ≤ pqst.Y k₀ u₀ ∧
          pqst.Y k₀ u₀ ≤ 0 + ((taggedOps epochs).length : Int) ∧
          0 ≤ pqst.Z k₀ u₀ ∧ pqst.Z k₀ u₀ ≤ 0 + ((taggedOps epochs).length : Int) at hk₀
        have h2N : 2 * N + 1 ≤ pqHashPrimeBound U N := le_max_left _ _
        omega
      let P : MvPolynomial (Fin 1) (ZMod (pqHashPrime U N)) :=
        if pqst.X k₀ u₀ ≠ pqst.Z k₀ u₀ then pqDiffPoly (pqHashPrime U N) pqst.X pqst.Z
        else pqDiffPoly (pqHashPrime U N) pqst.X pqst.Y
      have hP_ne : P ≠ 0 := by
        dsimp only [P]
        split_ifs with hxz
        · exact pqDiffPoly_ne_zero hp_pos pqst.X pqst.Z k₀ u₀ hxz hbound_entries.1
        · exact pqDiffPoly_ne_zero hp_pos pqst.X pqst.Y k₀ u₀
            (Or.resolve_left hdiff hxz) hbound_entries.2
      have hP_deg : P.totalDegree ≤ pqNumEpochs N * (U + 1) := by
        dsimp only [P]
        split_ifs
        · exact pqDiffPoly_totalDegree_le pqst.X pqst.Z
        · exact pqDiffPoly_totalDegree_le pqst.X pqst.Y
      have hbad_root : ∀ α : ZMod (pqHashPrime U N),
          (pqStreamAlg U N).evalOut w α ≠ decide (ValidPQBounded U w) →
          (fun _ : Fin 1 => α) ∈ gridZeros P Finset.univ := by
        intro α herr
        have hev_true : (pqStreamAlg U N).evalOut w α = true := by
          cases hco : (pqStreamAlg U N).evalOut w α
          · exfalso; apply herr; simp [hvalid, hco]
          · rfl
        rw [pqStreamAlg_evalOut_eq] at hev_true
        let st := w.foldl (fun acc op => pqStreamStep α op acc) (pqStreamInit U N)
        change ((!st.bad) && (st.pos.1 == N) && (st.hx == st.hz) && (st.hx == st.hy)) = true
          at hev_true
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hev_true
        have hnbad : st.bad = false := hev_true.1.1.1
        have heq_xz : st.hx = st.hz := by simpa using hev_true.1.2
        have heq_xy : st.hx = st.hy := by simpa using hev_true.2
        have hinv := pqStreamRun_inv hN w hw α N le_rfl
        rw [List.take_of_length_le hw.le, flushedCount_full N] at hinv
        dsimp only at hinv
        change (if st.bad = true then _ else _) at hinv
        rw [hnbad] at hinv
        simp only [Bool.false_eq_true, ↓reduceIte] at hinv
        rcases hinv with ⟨_, _, _, _, hhash⟩
        have hex := pqHashRun_exact epochs hform α (taggedOps epochs) [] (by simp)
        have hpx : st.hx = pqPolyEval (pqHashPrime U N) pqst.X α := by
          change (pqStreamUnpackHash st).hx = _
          rw [hhash, hex.2.2.2.1]
        have hpy : st.hy = pqPolyEval (pqHashPrime U N) pqst.Y α := by
          change (pqStreamUnpackHash st).hy = _
          rw [hhash, hex.2.2.2.2.1]
        have hpz : st.hz = pqPolyEval (pqHashPrime U N) pqst.Z α := by
          change (pqStreamUnpackHash st).hz = _
          rw [hhash, hex.2.2.2.2.2]
        rw [mem_gridZeros]
        refine ⟨fun _ => Finset.mem_univ α, ?_⟩
        dsimp only [P]
        split_ifs
        · rw [pqDiffPoly_eval, ← hpx, ← hpz, heq_xz, sub_self]
        · rw [pqDiffPoly_eval, ← hpx, ← hpy, heq_xy, sub_self]
      let badCoins := Finset.univ.filter fun α : ZMod (pqHashPrime U N) =>
        (pqStreamAlg U N).evalOut w α ≠ decide (ValidPQBounded U w)
      have hinj : Function.Injective (fun α : ZMod (pqHashPrime U N) => (fun _ : Fin 1 => α)) :=
        fun a b h => congrFun h 0
      have hbad_card : badCoins.card ≤ pqNumEpochs N * (U + 1) := by
        calc badCoins.card
            = (badCoins.image fun α => (fun _ : Fin 1 => α)).card :=
              (Finset.card_image_of_injective badCoins hinj).symm
          _ ≤ (gridZeros P Finset.univ).card := Finset.card_le_card fun f hf => by
              rw [Finset.mem_image] at hf
              rcases hf with ⟨α, hα, rfl⟩
              exact hbad_root α (Finset.mem_filter.mp hα).2
          _ ≤ P.totalDegree * (Finset.univ : Finset (ZMod (pqHashPrime U N))).card ^ (1 - 1) :=
              schwartz_zippel_zero_count_le P hP_ne Finset.univ
          _ = P.totalDegree := by simp
          _ ≤ pqNumEpochs N * (U + 1) := hP_deg
      have hpe_eq : probEvent (pqStreamAlg U N).coinDist
          (fun α => (pqStreamAlg U N).evalOut w α ≠ decide (ValidPQBounded U w)) =
          (badCoins.card : ℝ) / (pqHashPrime U N : ℝ) := by
        unfold probEvent
        change ∑ α : ZMod (pqHashPrime U N),
          (if (pqStreamAlg U N).evalOut w α ≠ decide (ValidPQBounded U w) then
            (unifProbDist (ZMod (pqHashPrime U N))).p α else 0) = _
        have hsum_eq : ∑ α : ZMod (pqHashPrime U N),
            (if (pqStreamAlg U N).evalOut w α ≠ decide (ValidPQBounded U w) then
              (unifProbDist (ZMod (pqHashPrime U N))).p α else 0) =
            ∑ α : ZMod (pqHashPrime U N),
              (if α ∈ badCoins then ((pqHashPrime U N : ℝ)⁻¹) else 0) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          simp [badCoins, unifProbDist, ZMod.card]
        rw [hsum_eq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          div_eq_mul_inv]
      have hbd_nat : pqNumEpochs N * (U + 1) * N ^ 2 ≤ pqHashPrime U N := by
        have h1 : pqNumEpochs N * (U + 1) * N ^ 2 ≤
            (pqNumEpochs N + 1) * (U + 1) * max 1 (N ^ 2) := by
          rw [max_eq_right (by nlinarith)]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
        exact le_trans h1 (le_trans (le_max_right _ _) hp_gt.le)
      have hN_posR : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      have hp_posR : (0 : ℝ) < (pqHashPrime U N : ℝ) := by exact_mod_cast hp_pos
      rw [hpe_eq]
      calc (badCoins.card : ℝ) / (pqHashPrime U N : ℝ)
          ≤ ((pqNumEpochs N * (U + 1) : Nat) : ℝ) / (pqHashPrime U N : ℝ) := by
            gcongr
        _ ≤ 1 / (N : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ hp_posR hN_posR, one_mul]
            exact_mod_cast hbd_nat
    · have hnone_all : ∀ α : ZMod (pqHashPrime U N),
          ((pqStreamAlg U N).evalOut w α ≠ decide (ValidPQBounded U w)) ↔ False := fun α => by
        have hinv := pqStreamRun_inv hN w hw α N le_rfl
        rw [List.take_of_length_le hw.le, flushedCount_full N] at hinv
        dsimp only at hinv
        let st := w.foldl (fun acc op => pqStreamStep α op acc) (pqStreamInit U N)
        change (if st.bad = true then _ else _) at hinv
        have hbad : st.bad = true := by
          cases hb : st.bad
          · exfalso; rw [hb] at hinv; simp only [Bool.false_eq_true, ↓reduceIte] at hinv
            apply hpre
            exact ⟨hinv.2.1, fun b => hinv.2.2.1 b.1 b.isLt⟩
          · rfl
        rw [pqStreamAlg_evalOut_eq]
        change ((!st.bad) && (st.pos.1 == N) && (st.hx == st.hz) && (st.hx == st.hy)) ≠
          decide (ValidPQBounded U w) ↔ False
        simp [hbad, hvalid]
      have hpe : probEvent (pqStreamAlg U N).coinDist
          (fun α => (pqStreamAlg U N).evalOut w α ≠ decide (ValidPQBounded U w)) = 0 := by
        unfold probEvent
        refine Finset.sum_eq_zero fun α _ => ?_
        simp [hnone_all α]
      rw [hpe]; positivity

end PQStreamingUpperBound

end PNP.CCK10PQStreamingUpperBoundTheorem
