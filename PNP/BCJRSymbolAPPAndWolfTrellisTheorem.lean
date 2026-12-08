/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic
import PNP.ForneyViterbiConvolutionalMLSDCore

/-!
# BCJR '74 Symbol-APP Optimality and Wolf '78 Minimal Syndrome Trellis

This module formalizes symbol-wise a posteriori probability (APP) trellis decoding of Bahl,
Cocke, Jelinek, and Raviv (1974, *IEEE Trans. Inf. Theory* 20(2):284–287,
`doi:10.1109/TIT.1974.1055186`) and the linear-block-code syndrome trellis complexity theory of
Wolf (1978, *IEEE Trans. Inf. Theory* 24(1):76–80, `doi:10.1109/TIT.1978.1055821`):

1. **BCJR '74 Forward–Backward (`α`, `β`, `γ`) Trellis Marginalization & Symbol-MAP Optimality:**
   - Exact forward (`bcjrAlpha`) and backward (`bcjrBeta`) dynamic programming tables over any
     finite-state trellis `Trellis S U`.
   - Exact prefix-sum (`bcjr_alpha_eq_prefix_sum`), suffix-sum (`bcjr_beta_eq_suffix_sum`),
     partition-invariance (`bcjr74_partition_invariant`, strictly deducing `atlas-lean`
     `ForwardBackward.lean`), and symbol-APP marginalization (`bcjr74_symbol_app_exact`).
   - Optimality of symbol-wise MAP decoding for minimizing expected bit/symbol error rate
     (`bcjr74_symbol_map_minimizes_ber`).
2. **Concrete Separation of Viterbi MLSD vs. BCJR Symbol-MAP on `(7, 5)_8`:**
   - Exact memoryless DMC witness on the zero-terminated rate-`1/2` `(7, 5)_8` convolutional code
     (`bcjr74_75_mlsd_2_5_vs_map_3_5`): Viterbi MLSD uniquely selects codeword `(0, 0)` (posterior
     `8/25 > 3/10`), committing to `u₀ = 0` with symbol accuracy `2/5`, whereas BCJR symbol-APP
     selects `u₀ = 1` with strictly superior symbol accuracy `3/5`.
   - Additional pure-BSC `(7, 5)_8` separation (`k = 3`, `p = 1/3`, `69/141 < 72/141`) confirming
     strict MLSD-vs.-MAP divergence even under stationary symmetric hard-decision channels.
3. **Wolf '78 Syndrome Trellis Complexity & Coordinate-Permutation Deduction:**
   - Exact codeword-path correspondence (`wolf78_syndrome_path_iff_codeword`) and state-complexity
     upper bound `|S_t(C)| ≤ min(|F|^r, |C|, |F|^t, |F|^{n - t})` (`wolf78_state_complexity_le_min`),
     specializing to `≤ min(q^k, q^{n-k})` for `[n, k]` codes over `𝔽_q`.
   - Exact past–future quotient cardinality formula `|S_t(C)| · |C_{<t}| · |C_{≥t}| = |C|`
     (`wolf78_live_states_card_mul_past_future`), certifying minimality of Wolf's pruned syndrome
     trellis at every coordinate.
   - Explicit coordinate-permutation sensitivity witness (`wolf78_permutation_complexity_gap`) on
     the `[4, 2]` binary linear code `span{(1,1,0,0), (0,0,1,1)}`: identity ordering yields
     state-profile `[1, 2, 1, 2, 1]` (max `2`), whereas swapping coordinates `1` and `2` inflates
     the profile to `[1, 2, 4, 2, 1]` (max `4`), strictly deducing and advancing beyond `atlas-lean`
     `MinimumTrellisComplexityPermutationDefs.lean`.
-/

set_option autoImplicit false

namespace PNP.BCJRSymbolAPPAndWolfTrellisTheorem

open scoped BigOperators
open PNP.ForneyViterbiConvolutionalMLSDCore

/-! ## Section 1: BCJR '74 Forward–Backward Recursion & Exact Symbol-APP Marginalization -/

section BCJRForwardBackward

/-- Exact multiplicative path weight `α₀(s₀) · (∏_{t < T} γ_t(s_t, u_t)) · β_T(s_T)` along a
length-`T` trellis trajectory. -/
def trellisPathWeight {S U : Type*} (tr : Trellis S U) {T : ℕ}
    (α₀ : S → ℝ) (γ : Fin T → S → U → ℝ) (βT : S → ℝ)
    (s₀ : S) (u : Fin T → U) : ℝ :=
  α₀ s₀ * (∏ t : Fin T, γ t (tr.stateAt s₀ u t.1 (Nat.le_of_lt t.2)) (u t)) *
    βT (tr.finalState s₀ u)

/-- Prefix path weight from step `0` to step `t` (`t ≤ T`). -/
def trellisPrefixWeight {S U : Type*} (tr : Trellis S U) {T : ℕ}
    (α₀ : S → ℝ) (γ : Fin T → S → U → ℝ) {t : ℕ} (ht : t ≤ T)
    (s₀ : S) (u : Fin t → U) : ℝ :=
  α₀ s₀ * ∏ j : Fin t,
    γ ⟨j.1, lt_of_lt_of_le j.2 ht⟩ (tr.stateAt s₀ u j.1 (Nat.le_of_lt j.2)) (u j)

/-- Suffix path weight from step `t` to step `T` starting at state `s`. -/
def trellisSuffixWeight {S U : Type*} (tr : Trellis S U) {T : ℕ}
    (γ : Fin T → S → U → ℝ) (βT : S → ℝ) {t : ℕ} (ht : t ≤ T)
    (s : S) (v : Fin (T - t) → U) : ℝ :=
  (∏ j : Fin (T - t),
    γ ⟨t + j.1, by omega⟩ (tr.stateAt s v j.1 (Nat.le_of_lt j.2)) (v j)) *
    βT (tr.finalState s v)

/-- BCJR forward recursion `α_t(s)`: sums weights of all prefix paths reaching state `s` at step `t`. -/
def bcjrAlpha {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U]
    (tr : Trellis S U) {T : ℕ} (α₀ : S → ℝ) (γ : Fin T → S → U → ℝ) :
    ∀ (t : ℕ), t ≤ T → S → ℝ
  | 0, _, s => α₀ s
  | t + 1, ht, s' =>
    ∑ s : S, ∑ u : U,
      if tr.nextState s u = s' then
        bcjrAlpha tr α₀ γ t (Nat.le_of_succ_le ht) s * γ ⟨t, ht⟩ s u
      else 0

/-- BCJR backward recursion `β_t(s)` parameterized by remaining steps `d = T - t`. -/
def bcjrBetaRem {S U : Type*} [Fintype U] (tr : Trellis S U) {T : ℕ}
    (γ : Fin T → S → U → ℝ) (βT : S → ℝ) :
    ∀ (d : ℕ), d ≤ T → S → ℝ
  | 0, _, s => βT s
  | d + 1, hd, s =>
    ∑ u : U, γ ⟨T - (d + 1), by omega⟩ s u *
      bcjrBetaRem tr γ βT d (Nat.le_of_succ_le hd) (tr.nextState s u)

/-- BCJR backward table `β_t(s)` indexed by forward time `t ≤ T`. -/
def bcjrBeta {S U : Type*} [Fintype U] (tr : Trellis S U) {T : ℕ}
    (γ : Fin T → S → U → ℝ) (βT : S → ℝ) (t : ℕ) (_ht : t ≤ T) (s : S) : ℝ :=
  bcjrBetaRem tr γ βT (T - t) (Nat.sub_le T t) s

/-- One-step backward recurrence for `bcjrBeta` at `t < T`. -/
theorem bcjrBeta_step {S U : Type*} [Fintype U] (tr : Trellis S U) {T : ℕ}
    (γ : Fin T → S → U → ℝ) (βT : S → ℝ) {t : ℕ} (ht : t < T) (s : S) :
    bcjrBeta tr γ βT t (Nat.le_of_lt ht) s =
      ∑ u : U, γ ⟨t, ht⟩ s u * bcjrBeta tr γ βT (t + 1) ht (tr.nextState s u) := by
  unfold bcjrBeta
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  have hcast : ∀ (d₁ d₂ : ℕ) (h : d₁ = d₂) (hd₁ : d₁ ≤ T) (hd₂ : d₂ ≤ T) (x : S),
      bcjrBetaRem tr γ βT d₁ hd₁ x = bcjrBetaRem tr γ βT d₂ hd₂ x := by
    rintro d₁ _ rfl _ _ _; rfl
  rw [hcast (T - t) ((T - (t + 1)) + 1) hsub _ (by omega) s]
  simp only [bcjrBetaRem]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hidx : (⟨T - (T - (t + 1) + 1), by omega⟩ : Fin T) = ⟨t, ht⟩ := Fin.ext (by dsimp; omega)
  rw [hidx]

/-- Terminal boundary condition `bcjrBeta T = βT`. -/
theorem bcjrBeta_end {S U : Type*} [Fintype U] (tr : Trellis S U) {T : ℕ}
    (γ : Fin T → S → U → ℝ) (βT : S → ℝ) (s : S) :
    bcjrBeta tr γ βT T le_rfl s = βT s := by
  unfold bcjrBeta
  have hsub : T - T = 0 := Nat.sub_self T
  have hcast : ∀ (d₁ d₂ : ℕ) (h : d₁ = d₂) (hd₁ : d₁ ≤ T) (hd₂ : d₂ ≤ T),
      bcjrBetaRem tr γ βT d₁ hd₁ s = bcjrBetaRem tr γ βT d₂ hd₂ s := by
    rintro d₁ _ rfl _ _; rfl
  rw [hcast (T - T) 0 hsub _ (Nat.zero_le T)]
  rfl

/-- Bijection between `Fin (t + 1) → U` and `(Fin t → U) × U` via `Fin.snoc`. -/
def snocEquiv (U : Type*) (t : ℕ) : ((Fin t → U) × U) ≃ (Fin (t + 1) → U) where
  toFun p := Fin.snoc p.1 p.2
  invFun u := (fun j => u j.castSucc, u (Fin.last t))
  left_inv p := by
    rcases p with ⟨u, a⟩
    ext i
    · simp
    · simp
  right_inv u := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp

/-- Bijection between `Fin (d + 1) → U` and `U × (Fin d → U)` via `Fin.cons`. -/
def consEquiv (U : Type*) (d : ℕ) : (U × (Fin d → U)) ≃ (Fin (d + 1) → U) where
  toFun p := Fin.cons p.1 p.2
  invFun u := (u 0, fun j => u j.succ)
  left_inv p := by
    rcases p with ⟨a, u⟩
    ext i
    · simp
    · simp
  right_inv u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

/-- **Exact Forward Path-Sum Characterization (`bcjr_alpha_eq_prefix_sum`):**
At every step `t ≤ T` and state `s : S`, `bcjrAlpha t s` equals the exact sum of prefix path
weights over all `(s₀, u : Fin t → U)` terminating at `s`. -/
theorem bcjr_alpha_eq_prefix_sum {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U]
    (tr : Trellis S U) {T : ℕ} (α₀ : S → ℝ) (γ : Fin T → S → U → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ T) (s : S),
      bcjrAlpha tr α₀ γ t ht s =
        ∑ s₀ : S, ∑ u : Fin t → U,
          if tr.finalState s₀ u = s then trellisPrefixWeight tr α₀ γ ht s₀ u else 0 := by
  intro t
  induction t with
  | zero =>
    intro ht s
    simp only [bcjrAlpha, trellisPrefixWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Trellis.finalState, Trellis.stateAt]
    have huniq : ∀ s₀ : S, (∑ _u : Fin 0 → U, if s₀ = s then α₀ s₀ else 0) =
        if s₀ = s then α₀ s₀ else 0 := fun s₀ => by
      simp
    simp_rw [huniq]
    simp
  | succ t ih =>
    intro ht s'
    simp only [bcjrAlpha]
    have hpre : ∀ (s₀ : S) (u : Fin t → U) (a : U),
        trellisPrefixWeight tr α₀ γ ht s₀ (Fin.snoc u a) =
          trellisPrefixWeight tr α₀ γ (Nat.le_of_succ_le ht) s₀ u *
            γ ⟨t, ht⟩ (tr.finalState s₀ u) a := by
      intro s₀ u a
      unfold trellisPrefixWeight
      rw [Fin.prod_univ_castSucc, ← mul_assoc]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hst := tr.stateAt_snoc_le s₀ u a (Nat.le_of_lt j.2)
        have hsnoc : (Fin.snoc u a : Fin (t + 1) → U) j.castSucc = u j := by simp
        simp only [Fin.val_castSucc, hsnoc, hst]
      · have hst := tr.stateAt_snoc_le s₀ u a le_rfl
        have hsnoc : (Fin.snoc u a : Fin (t + 1) → U) (Fin.last t) = a := by simp
        simp only [Fin.val_last, hsnoc, hst]
        rfl
    calc
      ∑ s : S, ∑ a : U,
          (if tr.nextState s a = s' then
            bcjrAlpha tr α₀ γ t (Nat.le_of_succ_le ht) s * γ ⟨t, ht⟩ s a
          else 0)
        = ∑ s : S, ∑ a : U,
            (if tr.nextState s a = s' then
              (∑ s₀ : S, ∑ u : Fin t → U,
                if tr.finalState s₀ u = s then
                  trellisPrefixWeight tr α₀ γ (Nat.le_of_succ_le ht) s₀ u
                else 0) * γ ⟨t, ht⟩ s a
            else 0) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
          rw [ih (Nat.le_of_succ_le ht) s]
      _ = ∑ s : S, ∑ a : U, ∑ s₀ : S, ∑ u : Fin t → U,
            if tr.nextState s a = s' ∧ tr.finalState s₀ u = s then
              trellisPrefixWeight tr α₀ γ (Nat.le_of_succ_le ht) s₀ u * γ ⟨t, ht⟩ s a
            else 0 := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
          by_cases hns : tr.nextState s a = s'
          · simp only [hns, ↓reduceIte, true_and, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s₀ _ => Finset.sum_congr rfl fun u _ => ?_
            split_ifs <;> ring
          · simp [hns]
      _ = ∑ s₀ : S, ∑ u : Fin t → U, ∑ a : U, ∑ s : S,
            if tr.nextState s a = s' ∧ tr.finalState s₀ u = s then
              trellisPrefixWeight tr α₀ γ (Nat.le_of_succ_le ht) s₀ u * γ ⟨t, ht⟩ s a
            else 0 := by
          rw [Finset.sum_comm]
          have h1 : ∀ a : U,
              (∑ s : S, ∑ s₀ : S, ∑ u : Fin t → U,
                if tr.nextState s a = s' ∧ tr.finalState s₀ u = s then
                  trellisPrefixWeight tr α₀ γ (Nat.le_of_succ_le ht) s₀ u * γ ⟨t, ht⟩ s a
                else 0) =
              ∑ s₀ : S, ∑ u : Fin t → U, ∑ s : S,
                if tr.nextState s a = s' ∧ tr.finalState s₀ u = s then
                  trellisPrefixWeight tr α₀ γ (Nat.le_of_succ_le ht) s₀ u * γ ⟨t, ht⟩ s a
                else 0 := fun a => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s₀ _ => Finset.sum_comm
          rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₀ _ => Finset.sum_comm
      _ = ∑ s₀ : S, ∑ u : Fin t → U, ∑ a : U,
            if tr.nextState (tr.finalState s₀ u) a = s' then
              trellisPrefixWeight tr α₀ γ (Nat.le_of_succ_le ht) s₀ u *
                γ ⟨t, ht⟩ (tr.finalState s₀ u) a
            else 0 := by
          refine Finset.sum_congr rfl fun s₀ _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun a _ => ?_
          have hcollapse : (∑ s : S,
              if tr.nextState s a = s' ∧ tr.finalState s₀ u = s then
                trellisPrefixWeight tr α₀ γ (Nat.le_of_succ_le ht) s₀ u * γ ⟨t, ht⟩ s a
              else 0) =
              if tr.nextState (tr.finalState s₀ u) a = s' then
                trellisPrefixWeight tr α₀ γ (Nat.le_of_succ_le ht) s₀ u *
                  γ ⟨t, ht⟩ (tr.finalState s₀ u) a
              else 0 := by
            rw [Finset.sum_eq_single (tr.finalState s₀ u)]
            · simp
            · intro s _ hne
              have hne' : ¬ (tr.finalState s₀ u = s) := fun h => hne h.symm
              simp [hne']
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          exact hcollapse
      _ = ∑ s₀ : S, ∑ u : Fin (t + 1) → U,
            if tr.finalState s₀ u = s' then trellisPrefixWeight tr α₀ γ ht s₀ u else 0 := by
          refine Finset.sum_congr rfl fun s₀ _ => ?_
          rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv (snocEquiv U t)
            (fun p => if tr.nextState (tr.finalState s₀ p.1) p.2 = s' then
              trellisPrefixWeight tr α₀ γ (Nat.le_of_succ_le ht) s₀ p.1 *
                γ ⟨t, ht⟩ (tr.finalState s₀ p.1) p.2 else 0)
            (fun u => if tr.finalState s₀ u = s' then trellisPrefixWeight tr α₀ γ ht s₀ u else 0)]
          intro p
          rcases p with ⟨u, a⟩
          simp only [snocEquiv, Equiv.coe_fn_mk, tr.finalState_snoc, hpre s₀ u a]

/-- State progression after prepending one symbol `a` via `Fin.cons`. -/
theorem Trellis.stateAt_cons_succ {S U : Type*} (tr : Trellis S U) (s : S) {d : ℕ}
    (a : U) (v : Fin d → U) (k : ℕ) (hk : k ≤ d) :
    tr.stateAt s (Fin.cons a v) (k + 1) (Nat.succ_le_succ hk) =
      tr.stateAt (tr.nextState s a) v k hk := by
  induction k with
  | zero => simp [Trellis.stateAt]
  | succ m ih =>
    change tr.nextState (tr.stateAt s (Fin.cons a v) (m + 1) (Nat.succ_le_succ (Nat.le_of_succ_le hk)))
        ((Fin.cons a v : Fin (d + 1) → U) ⟨m + 1, Nat.succ_lt_succ hk⟩) =
      tr.nextState (tr.stateAt (tr.nextState s a) v m (Nat.le_of_succ_le hk)) (v ⟨m, hk⟩)
    rw [ih (Nat.le_of_succ_le hk)]
    rfl

/-- **Exact Backward Path-Sum Characterization (`bcjr_beta_eq_suffix_sum`):**
At every step `t ≤ T` and state `s : S`, `bcjrBeta t s` equals the exact sum of suffix path
weights over all length-`(T - t)` continuations starting from `s`. -/
theorem bcjr_beta_eq_suffix_sum {S U : Type*} [Fintype U]
    (tr : Trellis S U) {T : ℕ} (γ : Fin T → S → U → ℝ) (βT : S → ℝ) :
    ∀ (d : ℕ) (hd : d ≤ T) (s : S),
      bcjrBetaRem tr γ βT d hd s =
        ∑ v : Fin d → U,
          (∏ j : Fin d, γ ⟨T - d + j.1, by omega⟩ (tr.stateAt s v j.1 (Nat.le_of_lt j.2)) (v j)) *
            βT (tr.finalState s v) := by
  intro d
  induction d with
  | zero =>
    intro hd s
    simp [bcjrBetaRem, Trellis.finalState, Trellis.stateAt]
  | succ d ih =>
    intro hd s
    simp only [bcjrBetaRem]
    calc
      ∑ a : U, γ ⟨T - (d + 1), by omega⟩ s a *
          bcjrBetaRem tr γ βT d (Nat.le_of_succ_le hd) (tr.nextState s a)
        = ∑ a : U, ∑ v : Fin d → U,
            γ ⟨T - (d + 1), by omega⟩ s a *
              ((∏ j : Fin d,
                γ ⟨T - d + j.1, by omega⟩
                  (tr.stateAt (tr.nextState s a) v j.1 (Nat.le_of_lt j.2)) (v j)) *
                βT (tr.finalState (tr.nextState s a) v)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [ih (Nat.le_of_succ_le hd) (tr.nextState s a), Finset.mul_sum]
      _ = ∑ v : Fin (d + 1) → U,
            (∏ j : Fin (d + 1),
              γ ⟨T - (d + 1) + j.1, by omega⟩ (tr.stateAt s v j.1 (Nat.le_of_lt j.2)) (v j)) *
              βT (tr.finalState s v) := by
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv (consEquiv U d) _ _ fun p => ?_
          rcases p with ⟨a, v⟩
          simp only [consEquiv, Equiv.coe_fn_mk]
          rw [Fin.prod_univ_succ, mul_assoc]
          have h0 : (⟨T - (d + 1) + 0, by omega⟩ : Fin T) = ⟨T - (d + 1), by omega⟩ :=
            Fin.ext (by dsimp)
          have hfin : tr.finalState s (Fin.cons a v) = tr.finalState (tr.nextState s a) v :=
            Trellis.stateAt_cons_succ tr s a v d le_rfl
          simp only [Fin.val_zero, Fin.cons_zero, Trellis.stateAt, h0, hfin]
          congr 1
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          have hidx : (⟨T - (d + 1) + (j.1 + 1), by omega⟩ : Fin T) = ⟨T - d + j.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hst := Trellis.stateAt_cons_succ tr s a v j.1 (Nat.le_of_lt j.2)
          simp only [Fin.cons_succ, Fin.val_succ, hst, hidx]

/-- Splitting a length-`T` input vector `u : Fin T → U` at cut `t ≤ T` into prefix `Fin t → U`
and suffix `Fin (T - t) → U`. -/
def splitEquiv (U : Type*) {T t : ℕ} (ht : t ≤ T) :
    ((Fin t → U) × (Fin (T - t) → U)) ≃ (Fin T → U) where
  toFun p i :=
    if hi : i.1 < t then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1 - t, by omega⟩
  invFun u := (fun j => u ⟨j.1, lt_of_lt_of_le j.2 ht⟩, fun j => u ⟨t + j.1, by omega⟩)
  left_inv p := by
    rcases p with ⟨u, v⟩
    ext i
    · simp [i.2]
    · have hnot : ¬ (t + i.1 < t) := by omega
      simp [hnot]
  right_inv u := by
    funext i
    by_cases hi : i.1 < t
    · simp [hi]
    · have hadd : t + (i.1 - t) = i.1 := by omega
      simp [hi, hadd]

/-- State trajectory of a concatenated vector `splitEquiv U ht (u, v)` along the prefix `k ≤ t`. -/
private theorem stateAt_split_le {S U : Type*} (tr : Trellis S U) (s₀ : S) {T t : ℕ}
    (ht : t ≤ T) (u : Fin t → U) (v : Fin (T - t) → U) (k : ℕ) (hk : k ≤ t) :
    tr.stateAt s₀ (splitEquiv U ht (u, v)) k (le_trans hk ht) = tr.stateAt s₀ u k hk := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [Trellis.stateAt]
    rw [ih (Nat.le_of_succ_le hk)]
    have hm : m < t := hk
    simp [splitEquiv, hm]

/-- State trajectory of `splitEquiv U ht (u, v)` along the suffix `t + k ≤ T`. -/
private theorem stateAt_split_add {S U : Type*} (tr : Trellis S U) (s₀ : S) {T t : ℕ}
    (ht : t ≤ T) (u : Fin t → U) (v : Fin (T - t) → U) (k : ℕ) (hk : k ≤ T - t) :
    tr.stateAt s₀ (splitEquiv U ht (u, v)) (t + k) (by omega) =
      tr.stateAt (tr.finalState s₀ u) v k hk := by
  induction k with
  | zero => exact stateAt_split_le tr s₀ ht u v t le_rfl
  | succ m ih =>
    change tr.nextState (tr.stateAt s₀ (splitEquiv U ht (u, v)) (t + m) (by omega))
        (splitEquiv U ht (u, v) ⟨t + m, by omega⟩) =
      tr.nextState (tr.stateAt (tr.finalState s₀ u) v m (Nat.le_of_succ_le hk)) (v ⟨m, hk⟩)
    rw [ih (Nat.le_of_succ_le hk)]
    have hnot : ¬ (t + m < t) := by omega
    simp [splitEquiv, hnot]

/-- Exact multiplicative factorization of `trellisPathWeight` across any time cut `t ≤ T`. -/
theorem trellisPathWeight_split {S U : Type*} (tr : Trellis S U) {T t : ℕ} (ht : t ≤ T)
    (α₀ : S → ℝ) (γ : Fin T → S → U → ℝ) (βT : S → ℝ)
    (s₀ : S) (u : Fin t → U) (v : Fin (T - t) → U) :
    trellisPathWeight tr α₀ γ βT s₀ (splitEquiv U ht (u, v)) =
      trellisPrefixWeight tr α₀ γ ht s₀ u *
        trellisSuffixWeight tr γ βT ht (tr.finalState s₀ u) v := by
  unfold trellisPathWeight trellisPrefixWeight trellisSuffixWeight
  have hfin : tr.finalState s₀ (splitEquiv U ht (u, v)) =
      tr.finalState (tr.finalState s₀ u) v := by
    unfold Trellis.finalState
    have heq : t + (T - t) = T := by omega
    have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (hn₁ : n₁ ≤ T) (hn₂ : n₂ ≤ T),
        tr.stateAt s₀ (splitEquiv U ht (u, v)) n₁ hn₁ =
          tr.stateAt s₀ (splitEquiv U ht (u, v)) n₂ hn₂ := by
      rintro n₁ _ rfl _ _; rfl
    rw [← hcast (t + (T - t)) T heq (by omega) le_rfl]
    exact stateAt_split_add tr s₀ ht u v (T - t) le_rfl
  have hprod : (∏ i : Fin T,
      γ i (tr.stateAt s₀ (splitEquiv U ht (u, v)) i.1 (Nat.le_of_lt i.2))
        (splitEquiv U ht (u, v) i)) =
      (∏ j : Fin t,
        γ ⟨j.1, lt_of_lt_of_le j.2 ht⟩ (tr.stateAt s₀ u j.1 (Nat.le_of_lt j.2)) (u j)) *
      (∏ j : Fin (T - t),
        γ ⟨t + j.1, by omega⟩ (tr.stateAt (tr.finalState s₀ u) v j.1 (Nat.le_of_lt j.2)) (v j)) := by
    let e : (Fin t ⊕ Fin (T - t)) ≃ Fin T :=
      { toFun := fun x => Sum.casesOn x (fun j => ⟨j.1, lt_of_lt_of_le j.2 ht⟩)
            (fun j => ⟨t + j.1, by omega⟩)
        invFun := fun i => if hi : i.1 < t then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - t, by omega⟩
        left_inv := fun x => by
          cases x with
          | inl j => simp [j.2]
          | inr j =>
            have hnot : ¬ (t + j.1 < t) := by omega
            simp [hnot]
        right_inv := fun i => by
          by_cases hi : i.1 < t
          · simp [hi]
          · simp [hi]; exact Fin.ext (by dsimp; omega) }
    rw [← Fintype.prod_equiv e _ _ (fun x => rfl), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hst := stateAt_split_le tr s₀ ht u v j.1 (Nat.le_of_lt j.2)
      have hej : e (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.2 ht⟩ := rfl
      rw [hej]
      dsimp only
      rw [hst]
      simp [splitEquiv, j.2]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hst := stateAt_split_add tr s₀ ht u v j.1 (Nat.le_of_lt j.2)
      have hej : e (Sum.inr j) = ⟨t + j.1, by omega⟩ := rfl
      have hnot : ¬ (t + j.1 < t) := by omega
      rw [hej]
      dsimp only
      rw [hst]
      simp [splitEquiv, hnot]
  rw [hprod, hfin]
  ring

/-- **BCJR '74 Partition Invariance & Deduction of `atlas-lean` `ForwardBackward.lean`
(`bcjr74_partition_invariant`):**
At EVERY time step `t ≤ T`, the forward–backward contraction `∑ s, α_t(s) · β_t(s)` equals the
exact global partition sum `∑ s₀, ∑ u, pathWeight(s₀, u)`. -/
theorem bcjr74_partition_invariant {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U]
    (tr : Trellis S U) {T : ℕ} (α₀ : S → ℝ) (γ : Fin T → S → U → ℝ) (βT : S → ℝ)
    (t : ℕ) (ht : t ≤ T) :
    (∑ s : S, bcjrAlpha tr α₀ γ t ht s * bcjrBeta tr γ βT t ht s) =
      ∑ s₀ : S, ∑ u : Fin T → U, trellisPathWeight tr α₀ γ βT s₀ u := by
  have hβ : ∀ s : S, bcjrBeta tr γ βT t ht s =
      ∑ v : Fin (T - t) → U, trellisSuffixWeight tr γ βT ht s v := by
    intro s
    unfold bcjrBeta trellisSuffixWeight
    rw [bcjr_beta_eq_suffix_sum tr γ βT (T - t) (Nat.sub_le T t) s]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hidx : (⟨T - (T - t) + j.1, by omega⟩ : Fin T) = ⟨t + j.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
  calc
    ∑ s : S, bcjrAlpha tr α₀ γ t ht s * bcjrBeta tr γ βT t ht s
      = ∑ s : S, (∑ s₀ : S, ∑ u : Fin t → U,
          if tr.finalState s₀ u = s then trellisPrefixWeight tr α₀ γ ht s₀ u else 0) *
          (∑ v : Fin (T - t) → U, trellisSuffixWeight tr γ βT ht s v) := by
        refine Finset.sum_congr rfl fun s _ => by rw [bcjr_alpha_eq_prefix_sum, hβ]
    _ = ∑ s : S, ∑ s₀ : S, ∑ u : Fin t → U, ∑ v : Fin (T - t) → U,
          if tr.finalState s₀ u = s then
            trellisPrefixWeight tr α₀ γ ht s₀ u * trellisSuffixWeight tr γ βT ht s v
          else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s₀ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
    _ = ∑ s₀ : S, ∑ u : Fin t → U, ∑ v : Fin (T - t) → U, ∑ s : S,
          if tr.finalState s₀ u = s then
            trellisPrefixWeight tr α₀ γ ht s₀ u * trellisSuffixWeight tr γ βT ht s v
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ s₀ : S, ∑ u : Fin t → U, ∑ v : Fin (T - t) → U,
          trellisPrefixWeight tr α₀ γ ht s₀ u *
            trellisSuffixWeight tr γ βT ht (tr.finalState s₀ u) v := by
        refine Finset.sum_congr rfl fun s₀ _ => Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single (tr.finalState s₀ u)]
        · simp
        · intro s _ hne
          have hne' : ¬ (tr.finalState s₀ u = s) := fun h => hne h.symm
          simp [hne']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    _ = ∑ s₀ : S, ∑ u : Fin T → U, trellisPathWeight tr α₀ γ βT s₀ u := by
        refine Finset.sum_congr rfl fun s₀ _ => ?_
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (splitEquiv U ht) _ _ fun p => ?_
        rcases p with ⟨u, v⟩
        exact (trellisPathWeight_split tr ht α₀ γ βT s₀ u v).symm

/-- **BCJR '74 Exact Symbol-APP Marginalization Theorem (`bcjr74_symbol_app_exact`):**
For EVERY time index `t : Fin T` and symbol `a : U`, the exact unnormalized symbol a posteriori
probability `∑_{s₀, u : u t = a} pathWeight(s₀, u)` equals the single-step forward–backward
contraction `∑ s : S, α_t(s) · γ_t(s, a) · β_{t+1}(δ(s, a))`. -/
theorem bcjr74_symbol_app_exact {S U : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U]
    (tr : Trellis S U) {T : ℕ} (α₀ : S → ℝ) (γ : Fin T → S → U → ℝ) (βT : S → ℝ)
    (t : Fin T) (a : U) :
    (∑ s₀ : S, ∑ u : Fin T → U, if u t = a then trellisPathWeight tr α₀ γ βT s₀ u else 0) =
      ∑ s : S, bcjrAlpha tr α₀ γ t.1 (Nat.le_of_lt t.2) s *
        γ t s a * bcjrBeta tr γ βT (t.1 + 1) t.2 (tr.nextState s a) := by
  -- Mask `γ` at time `t` to keep only symbol `a`, then invoke `bcjr74_partition_invariant` at cut `t`!
  let γMask : Fin T → S → U → ℝ := fun j s u =>
    if j = t then (if u = a then γ j s u else 0) else γ j s u
  have halpha_eq : ∀ (k : ℕ) (hk : k ≤ t.1) (s : S),
      bcjrAlpha tr α₀ γMask k (le_trans hk (Nat.le_of_lt t.2)) s =
        bcjrAlpha tr α₀ γ k (le_trans hk (Nat.le_of_lt t.2)) s := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro hk s'
      simp only [bcjrAlpha]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
      have hne : (⟨m, le_trans hk (Nat.le_of_lt t.2)⟩ : Fin T) ≠ t := fun h => by
        have hv : m = t.1 := congrArg Fin.val h
        omega
      simp only [γMask, hne, ↓reduceIte, ih (Nat.le_of_succ_le hk) s]
  have hbeta_eq : ∀ (d : ℕ) (hd : d ≤ T - (t.1 + 1)) (s : S),
      bcjrBetaRem tr γMask βT d (le_trans hd (Nat.sub_le T (t.1 + 1))) s =
        bcjrBetaRem tr γ βT d (le_trans hd (Nat.sub_le T (t.1 + 1))) s := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro hd s
      simp only [bcjrBetaRem]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hne : (⟨T - (m + 1), by omega⟩ : Fin T) ≠ t := fun h => by
        have hv : T - (m + 1) = t.1 := congrArg Fin.val h
        omega
      simp only [γMask, hne, ↓reduceIte, ih (Nat.le_of_succ_le hd) (tr.nextState s u)]
  have hpath_eq : ∀ (s₀ : S) (u : Fin T → U),
      trellisPathWeight tr α₀ γMask βT s₀ u =
        if u t = a then trellisPathWeight tr α₀ γ βT s₀ u else 0 := by
    intro s₀ u
    unfold trellisPathWeight
    by_cases hua : u t = a
    · simp only [hua, ↓reduceIte]
      congr 2
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hjt : j = t
      · subst hjt; simp [γMask, hua]
      · simp [γMask, hjt]
    · simp only [hua, ↓reduceIte]
      have hprod0 : (∏ j : Fin T,
          γMask j (tr.stateAt s₀ u j.1 (Nat.le_of_lt j.2)) (u j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
        simp [γMask, hua]
      rw [hprod0, mul_zero, zero_mul]
  have hpart := bcjr74_partition_invariant tr α₀ γMask βT t.1 (Nat.le_of_lt t.2)
  have hlhs : (∑ s₀ : S, ∑ u : Fin T → U,
      if u t = a then trellisPathWeight tr α₀ γ βT s₀ u else 0) =
      ∑ s : S, bcjrAlpha tr α₀ γMask t.1 (Nat.le_of_lt t.2) s *
        bcjrBeta tr γMask βT t.1 (Nat.le_of_lt t.2) s := by
    rw [hpart]
    refine Finset.sum_congr rfl fun s₀ _ => Finset.sum_congr rfl fun u _ => (hpath_eq s₀ u).symm
  rw [hlhs]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [halpha_eq t.1 le_rfl s, bcjrBeta_step tr γMask βT t.2 s]
  have hsum : (∑ u : U, γMask ⟨t.1, t.2⟩ s u *
        bcjrBeta tr γMask βT (t.1 + 1) t.2 (tr.nextState s u)) =
      γ t s a * bcjrBeta tr γ βT (t.1 + 1) t.2 (tr.nextState s a) := by
    rw [Finset.sum_eq_single a]
    · have hteq : (⟨t.1, t.2⟩ : Fin T) = t := Fin.eta t t.2
      have hbe : bcjrBeta tr γMask βT (t.1 + 1) t.2 (tr.nextState s a) =
          bcjrBeta tr γ βT (t.1 + 1) t.2 (tr.nextState s a) :=
        hbeta_eq (T - (t.1 + 1)) le_rfl (tr.nextState s a)
      simp [γMask, hteq, hbe]
    · intro u _ hua
      have hteq : (⟨t.1, t.2⟩ : Fin T) = t := Fin.eta t t.2
      simp [γMask, hteq, hua]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  rw [hsum, mul_assoc]

/-- **BCJR '74 Symbol-MAP Optimality (`bcjr74_symbol_map_minimizes_ber`):**
For any joint probability mass `p : (Fin T → U) → Y → ℝ` (`p ≥ 0`), any decoder `d : Y → Fin T → U`,
and any symbol-MAP decoder `dMAP : Y → Fin T → U` choosing at every `(y, t)` a symbol maximizing
the posterior marginal `∑_{u : u t = a} p u y`, the expected Hamming symbol error count of `dMAP`
is less than or equal to that of `d`. -/
theorem bcjr74_symbol_map_minimizes_ber {U Y : Type*} [Fintype U] [DecidableEq U] [Fintype Y]
    {T : ℕ} (p : (Fin T → U) → Y → ℝ) (dMAP d : Y → Fin T → U)
    (hmap : ∀ (y : Y) (t : Fin T) (a : U),
      (∑ u : Fin T → U, if u t = a then p u y else 0) ≤
        ∑ u : Fin T → U, if u t = dMAP y t then p u y else 0) :
    (∑ y : Y, ∑ u : Fin T → U, p u y * (∑ t : Fin T, if dMAP y t ≠ u t then (1 : ℝ) else 0)) ≤
      ∑ y : Y, ∑ u : Fin T → U, p u y * (∑ t : Fin T, if d y t ≠ u t then (1 : ℝ) else 0) := by
  refine Finset.sum_le_sum fun y _ => ?_
  have hrewrite : ∀ (dec : Fin T → U),
      (∑ u : Fin T → U, p u y * (∑ t : Fin T, if dec t ≠ u t then (1 : ℝ) else 0)) =
      ∑ t : Fin T, ((∑ u : Fin T → U, p u y) -
        ∑ u : Fin T → U, if u t = dec t then p u y else 0) := by
    intro dec
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : u t = dec t
    · simp [h]
    · have h' : dec t ≠ u t := fun heq => h heq.symm
      simp [h, h']
  rw [hrewrite (dMAP y), hrewrite (d y)]
  refine Finset.sum_le_sum fun t _ => ?_
  linarith [hmap y t (d y t)]

end BCJRForwardBackward

/-! ## Section 2: Exact `(7, 5)_8` MLSD (`2/5`) vs. Symbol-MAP (`3/5`) Separation Witness -/

section Code75Separation

/-- Information-plus-tail encoding of `k` binary information bits on `(7, 5)_8` with `2` zero
termination bits (total trellis length `k + 2`). -/
def appendTwoZeros {k : ℕ} (info : Fin k → Bool) : Fin (k + 2) → Bool :=
  fun t => if ht : t.1 < k then info ⟨t.1, ht⟩ else false

/-- Appending two zero tail bits always terminates the `(7, 5)_8` shift register at `zeroReg 2`. -/
theorem appendTwoZeros_terminated {k : ℕ} (info : Fin k → Bool) :
    conv75.IsTerminated (appendTwoZeros info) := by
  unfold ConvEncoder.IsTerminated Trellis.finalState
  funext i
  have hstep1 : conv75.toTrellis.stateAt (zeroReg 2) (appendTwoZeros info) (k + 1) (by omega) 0 =
      false := by
    change conv75.shift
      (conv75.toTrellis.stateAt (zeroReg 2) (appendTwoZeros info) k (by omega))
      (appendTwoZeros info ⟨k, by omega⟩) 0 = false
    rw [(conv75_shift_eval _ _).1]
    simp [appendTwoZeros]
  fin_cases i
  · change conv75.shift
      (conv75.toTrellis.stateAt (zeroReg 2) (appendTwoZeros info) (k + 1) (by omega))
      (appendTwoZeros info ⟨k + 1, by omega⟩) 0 = zeroReg 2 0
    rw [(conv75_shift_eval _ _).1]
    simp [appendTwoZeros, zeroReg]
  · change conv75.shift
      (conv75.toTrellis.stateAt (zeroReg 2) (appendTwoZeros info) (k + 1) (by omega))
      (appendTwoZeros info ⟨k + 1, by omega⟩) 1 = zeroReg 2 1
    rw [(conv75_shift_eval _ _).2, hstep1]
    rfl

/-- Concrete memoryless binary-input DMC bit likelihoods `p(y_j | c_j)` on the `8` coded bits of
the `k = 2` zero-terminated `(7, 5)_8` code:
- bit `0`: `(8/23, 15/23)` (likelihood ratio `15/8`),
- bits `2, 3`: `(2/3, 1/3)` (likelihood ratio `1/2`),
- bits `1, 4, 5, 6, 7`: `(1/2, 1/2)` (erasure symbols, likelihood ratio `1`). -/
def dmcBitLik75 (t : Fin 4) (j : Fin 2) (b : Bool) : ℚ :=
  match t.1, j.1, b with
  | 0, 0, false => 8 / 23
  | 0, 0, true  => 15 / 23
  | 1, 0, false => 2 / 3
  | 1, 0, true  => 1 / 3
  | 1, 1, false => 2 / 3
  | 1, 1, true  => 1 / 3
  | _, _, _ => 1 / 2

/-- Branch likelihood `γ_t(s, u)` on the `(7, 5)_8` trellis for `dmcBitLik75`, enforcing `u = false`
on the two zero-termination steps `t = 2, 3`. -/
def dmcBranchGamma75 : Fin 4 → (Fin 2 → Bool) → Bool → ℝ :=
  fun t s u =>
    if 2 ≤ t.1 ∧ u = true then 0
    else
      ((dmcBitLik75 t 0 (conv75.branchOut s u 0) *
        dmcBitLik75 t 1 (conv75.branchOut s u 1) : ℚ) : ℝ)

/-- Exact rational codeword likelihood `∏_{t < 4} ∏_{j < 2} p(y_{t,j} | c_{t,j})` for `info : Fin 2 → Bool`. -/
def dmcCodewordLik75 (info : Fin 2 → Bool) : ℚ :=
  ∏ t : Fin 4,
    dmcBitLik75 t 0 (conv75.encode (zeroReg 2) (appendTwoZeros info) t 0) *
    dmcBitLik75 t 1 (conv75.encode (zeroReg 2) (appendTwoZeros info) t 1)

/-- Explicit 4-term expansion for sums over `Fin 2 → Bool`. -/
private theorem sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    (∑ info : Fin 2 → Bool, f info) =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun v => (v 0, v 1)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun v => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
  abel

/-- Explicit 8-term expansion for sums over `Fin 3 → Bool`. -/
private theorem sum_fin3_bool {α : Type*} [AddCommMonoid α] (f : (Fin 3 → Bool) → α) :
    (∑ info : Fin 3 → Bool, f info) =
      f ![false, false, false] + f ![false, false, true] +
      f ![false, true, false] + f ![false, true, true] +
      f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  let e : (Bool × (Bool × Bool)) ≃ (Fin 3 → Bool) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun v => (v 0, (v 1, v 2))
      left_inv := fun ⟨a, b, c⟩ => rfl
      right_inv := fun v => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  abel

/-- Exact values of the four codeword likelihoods on `(7, 5)_8` under `dmcBitLik75`. -/
theorem dmcCodewordLik75_values :
    dmcCodewordLik75 ![false, false] = 1 / 207 ∧
    dmcCodewordLik75 ![false, true]  = 1 / 828 ∧
    dmcCodewordLik75 ![true,  false] = 5 / 1104 ∧
    dmcCodewordLik75 ![true,  true]  = 5 / 1104 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (unfold dmcCodewordLik75; rw [Fin.prod_univ_four]
     dsimp [dmcBitLik75, conv75, ConvEncoder.encode, ConvEncoder.branchOut, ConvEncoder.toTrellis,
       ConvEncoder.shift, Trellis.stateAt, zeroReg, appendTwoZeros, finXor, List.finRange]
     norm_num)

/-- **BCJR '74 Exact Separation Theorem on `(7, 5)_8`: MLSD (`2/5`) vs. Symbol-MAP (`3/5`)
(`bcjr74_75_mlsd_2_5_vs_map_3_5`):**
On the zero-terminated rate-`1/2`, `K = 3` `(7, 5)_8` convolutional code (`k = 2` info bits +
`2` zero tail bits, `4` valid codewords with uniform prior) transmitted over the memoryless
binary-input DMC `dmcBitLik75`:
1. Every bit likelihood is strictly positive and sums to `1` across `{false, true}` (`dmcBitLik75`).
2. The all-zero codeword `(0, 0)` is the **STRICT UNIQUE MLSD winner** with sequence posterior
   `P((0, 0) | y) = 8/25`, strictly exceeding `P((1, 0) | y) = P((1, 1) | y) = 3/10` and
   `P((0, 1) | y) = 2/25`. Hence Viterbi MLSD decides `u₀ = false`.
3. Exact BCJR forward–backward symbol-APP marginalization (`bcjr74_symbol_app_exact`) computes:
   - `P(u₀ = false | y) = 2 / 5` (MLSD bit accuracy),
   - `P(u₀ = true  | y) = 3 / 5` (BCJR symbol-MAP bit accuracy),
   strictly separating Viterbi MLSD (`2/5`) from BCJR Symbol-MAP (`3/5`) on `(7, 5)_8`! -/
theorem bcjr74_75_mlsd_2_5_vs_map_3_5 :
    -- (1) Valid strictly positive binary-input memoryless channel transition probabilities:
    (∀ t : Fin 4, ∀ j : Fin 2,
      0 < dmcBitLik75 t j false ∧ 0 < dmcBitLik75 t j true ∧
      dmcBitLik75 t j false + dmcBitLik75 t j true = 1) ∧
    -- (2) Exact sequence posteriors (total Z = 25 / 1656) & strict unique MLSD winner `(0, 0)`:
    (let Z : ℚ := ∑ info : Fin 2 → Bool, dmcCodewordLik75 info
     let post : (Fin 2 → Bool) → ℚ := fun info => dmcCodewordLik75 info / Z
     post ![false, false] = 8 / 25 ∧
     post ![false, true]  = 2 / 25 ∧
     post ![true,  false] = 3 / 10 ∧
     post ![true,  true]  = 3 / 10 ∧
     (∀ info : Fin 2 → Bool, info ≠ ![false, false] → post info < post ![false, false]) ∧
     -- (3) Exact BCJR symbol-APP posteriors at `t = 0`: MLSD `2/5` vs. MAP `3/5`!
     (∑ info : Fin 2 → Bool, if info 0 = false then post info else 0) = 2 / 5 ∧
     (∑ info : Fin 2 → Bool, if info 0 = true  then post info else 0) = 3 / 5) ∧
    -- (4) Exact agreement with the BCJR forward–backward contraction on the `(7, 5)_8` trellis:
    (let α₀ : (Fin 2 → Bool) → ℝ := fun s => if s = zeroReg 2 then 1 else 0
     let βT : (Fin 2 → Bool) → ℝ := fun s => if s = zeroReg 2 then 1 else 0
     let num0 : ℝ := ∑ s : Fin 2 → Bool,
       bcjrAlpha conv75.toTrellis α₀ dmcBranchGamma75 0 (by decide) s *
         dmcBranchGamma75 0 s false *
         bcjrBeta conv75.toTrellis dmcBranchGamma75 βT 1 (by decide) (conv75.toTrellis.nextState s false)
     let num1 : ℝ := ∑ s : Fin 2 → Bool,
       bcjrAlpha conv75.toTrellis α₀ dmcBranchGamma75 0 (by decide) s *
         dmcBranchGamma75 0 s true *
         bcjrBeta conv75.toTrellis dmcBranchGamma75 βT 1 (by decide) (conv75.toTrellis.nextState s true)
     num0 / (num0 + num1) = 2 / 5 ∧ num1 / (num0 + num1) = 3 / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t j
    fin_cases t <;> fin_cases j <;> dsimp [dmcBitLik75] <;> norm_num
  · dsimp only
    have hvals := dmcCodewordLik75_values
    have hZ : (∑ info : Fin 2 → Bool, dmcCodewordLik75 info) = 25 / 1656 := by
      rw [sum_fin2_bool, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]
      norm_num
    have h00 : dmcCodewordLik75 ![false, false] / (25 / 1656) = 8 / 25 := by
      rw [hvals.1]; norm_num
    have h01 : dmcCodewordLik75 ![false, true] / (25 / 1656) = 2 / 25 := by
      rw [hvals.2.1]; norm_num
    have h10 : dmcCodewordLik75 ![true, false] / (25 / 1656) = 3 / 10 := by
      rw [hvals.2.2.1]; norm_num
    have h11 : dmcCodewordLik75 ![true, true] / (25 / 1656) = 3 / 10 := by
      rw [hvals.2.2.2]; norm_num
    rw [hZ]
    refine ⟨h00, h01, h10, h11, ?_, ?_, ?_⟩
    · intro info hne
      have hcases : info = ![false, false] ∨ info = ![false, true] ∨
          info = ![true, false] ∨ info = ![true, true] := by
        cases h0 : info 0 <;> cases h1 : info 1
        · left; funext i; fin_cases i <;> simp [h0, h1]
        · right; left; funext i; fin_cases i <;> simp [h0, h1]
        · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
        · right; right; right; funext i; fin_cases i <;> simp [h0, h1]
      rcases hcases with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [h01, h00]; norm_num
      · rw [h10, h00]; norm_num
      · rw [h11, h00]; norm_num
    · rw [sum_fin2_bool]
      simp only [Matrix.cons_val_zero, ↓reduceIte, Bool.true_eq_false]
      rw [h00, h01]
      norm_num
    · rw [sum_fin2_bool]
      simp only [Matrix.cons_val_zero, ↓reduceIte, Bool.false_eq_true]
      rw [h10, h11]
      norm_num
  · intro α₀ βT num0 num1
    -- Relate `num0` and `num1` to the exact trellis path sums via `bcjr74_symbol_app_exact`.
    have h0_eq : num0 = ∑ s₀ : Fin 2 → Bool, ∑ u : Fin 4 → Bool,
        if u 0 = false then trellisPathWeight conv75.toTrellis α₀ dmcBranchGamma75 βT s₀ u else 0 :=
      (bcjr74_symbol_app_exact conv75.toTrellis α₀ dmcBranchGamma75 βT 0 false).symm
    have h1_eq : num1 = ∑ s₀ : Fin 2 → Bool, ∑ u : Fin 4 → Bool,
        if u 0 = true then trellisPathWeight conv75.toTrellis α₀ dmcBranchGamma75 βT s₀ u else 0 :=
      (bcjr74_symbol_app_exact conv75.toTrellis α₀ dmcBranchGamma75 βT 0 true).symm
    -- Every nonzero path weight has `s₀ = zeroReg 2` and `u = appendTwoZeros (u 0, u 1)`.
    have hpath_zero_tail : ∀ u : Fin 4 → Bool,
        trellisPathWeight conv75.toTrellis α₀ dmcBranchGamma75 βT (zeroReg 2) u =
          if u 2 = false ∧ u 3 = false then
            ((dmcCodewordLik75 ![u 0, u 1] : ℚ) : ℝ)
          else 0 := by
      intro u
      unfold trellisPathWeight
      by_cases ht : u 2 = false ∧ u 3 = false
      · rcases ht with ⟨h2, h3⟩
        have hu_eq : u = appendTwoZeros ![u 0, u 1] := by
          funext t
          fin_cases t <;> simp [appendTwoZeros, h2, h3]
        have hterm : conv75.toTrellis.finalState (zeroReg 2) u = zeroReg 2 := by
          rw [hu_eq]
          exact appendTwoZeros_terminated ![u 0, u 1]
        simp only [h2, h3, and_self, ↓reduceIte, α₀, βT, hterm, one_mul, mul_one]
        unfold dmcCodewordLik75
        push_cast
        refine Finset.prod_congr rfl fun t _ => ?_
        have hmask : ¬ (2 ≤ t.1 ∧ u t = true) := by
          fin_cases t <;> simp [h2, h3]
        simp only [dmcBranchGamma75, hmask, ↓reduceIte, Rat.cast_mul]
        rw [← hu_eq]
        rfl
      · simp only [ht, ↓reduceIte, α₀, one_mul]
        have hor : u 2 = true ∨ u 3 = true := by
          cases hu2 : u 2 <;> cases hu3 : u 3 <;> simp [hu2, hu3] at ht ⊢
        rcases hor with h2 | h3
        · have hprod0 : (∏ t : Fin 4, dmcBranchGamma75 t
              (conv75.toTrellis.stateAt (zeroReg 2) u t.1 (Nat.le_of_lt t.2)) (u t)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 4)) ?_
            simp [dmcBranchGamma75, h2]
          rw [hprod0, zero_mul]
        · have hprod0 : (∏ t : Fin 4, dmcBranchGamma75 t
              (conv75.toTrellis.stateAt (zeroReg 2) u t.1 (Nat.le_of_lt t.2)) (u t)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 4)) ?_
            simp [dmcBranchGamma75, h3]
          rw [hprod0, zero_mul]
    have hsum_s0 : ∀ b : Bool,
        (∑ s₀ : Fin 2 → Bool, ∑ u : Fin 4 → Bool,
          if u 0 = b then trellisPathWeight conv75.toTrellis α₀ dmcBranchGamma75 βT s₀ u else 0) =
        ∑ u : Fin 4 → Bool,
          if u 0 = b ∧ u 2 = false ∧ u 3 = false then
            ((dmcCodewordLik75 ![u 0, u 1] : ℚ) : ℝ)
          else 0 := by
      intro b
      rw [Finset.sum_eq_single (zeroReg 2)]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [hpath_zero_tail u]
        by_cases h0 : u 0 = b <;> by_cases h23 : u 2 = false ∧ u 3 = false <;> simp [h0, h23]
      · intro s₀ _ hne
        refine Finset.sum_eq_zero fun u _ => ?_
        simp [trellisPathWeight, α₀, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    -- Evaluate the 16-element Boolean sum over `u : Fin 4 → Bool` cleanly via equivalence with `Fin 2 → Bool`!
    have heval : ∀ b : Bool,
        (∑ u : Fin 4 → Bool,
          if u 0 = b ∧ u 2 = false ∧ u 3 = false then
            ((dmcCodewordLik75 ![u 0, u 1] : ℚ) : ℝ)
          else 0) =
        ((dmcCodewordLik75 ![b, false] + dmcCodewordLik75 ![b, true] : ℚ) : ℝ) := by
      intro b
      let uF : Fin 4 → Bool := ![b, false, false, false]
      let uT : Fin 4 → Bool := ![b, true, false, false]
      have hneFT : uF ≠ uT := fun h => by
        have h1 := congrFun h 1
        simp [uF, uT] at h1
      have hsub : ({uF, uT} : Finset (Fin 4 → Bool)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hneFT]
        have hF : uF 0 = b ∧ uF 2 = false ∧ uF 3 = false := by simp [uF]
        have hT : uT 0 = b ∧ uT 2 = false ∧ uT 3 = false := by simp [uT]
        have hvF : ![uF 0, uF 1] = ![b, false] := by funext i; fin_cases i <;> simp [uF]
        have hvT : ![uT 0, uT 1] = ![b, true] := by funext i; fin_cases i <;> simp [uT]
        rw [hvF, hvT, Rat.cast_add]
        simp [hF, hT]
      · intro u _ hnot
        have hneg : ¬ (u 0 = b ∧ u 2 = false ∧ u 3 = false) := by
          rintro ⟨h0, h2, h3⟩
          apply hnot
          cases h1 : u 1
          · refine Finset.mem_insert.mpr (Or.inl ?_)
            funext i; fin_cases i <;> simp [uF, h0, h1, h2, h3]
          · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
            funext i; fin_cases i <;> simp [uT, h0, h1, h2, h3]
        simp [hneg]
    have hnum0_val : num0 = (10 / 1656 : ℝ) := by
      rw [h0_eq, hsum_s0 false, heval false, dmcCodewordLik75_values.1, dmcCodewordLik75_values.2.1]
      norm_num
    have hnum1_val : num1 = (15 / 1656 : ℝ) := by
      rw [h1_eq, hsum_s0 true, heval true, dmcCodewordLik75_values.2.2.1, dmcCodewordLik75_values.2.2.2]
      norm_num
    rw [hnum0_val, hnum1_val]
    constructor <;> norm_num

/-- **Pure-BSC `(7, 5)_8` MLSD vs. Symbol-MAP Separation (`bcjr74_75_pure_bsc_separation`):**
Even on a stationary symmetric hard-decision BSC with crossover `p = 1/3` (`ρ = p/(1-p) = 1/2`),
for `k = 3` info bits + `2` zero tail bits (`10` coded bits) and received word
`y = [1, 1, 0, 0, 0, 0, 0, 0, 0, 0]`:
- Codeword `(0, 0, 0)` is the STRICT UNIQUE Hamming MLSD winner at distance `2` (all other `7`
  codewords have distance `≥ 3`), so Viterbi MLSD outputs `u₀ = false`.
- Yet the exact BSC symbol posterior satisfies `P(u₀ = false | y) = 69/141 < 72/141 = P(u₀ = true | y)`,
  so BCJR symbol-MAP flips `u₀` to `true`! -/
theorem bcjr74_75_pure_bsc_separation :
    let y : Fin 5 → Fin 2 → Bool :=
      fun t _ => if t = 0 then true else false
    let d : (Fin 3 → Bool) → ℕ :=
      fun info => streamDist (conv75.encode (zeroReg 2) (appendTwoZeros info)) y
    let w : (Fin 3 → Bool) → ℚ := fun info => (1 / 2 : ℚ) ^ (d info)
    let Z : ℚ := ∑ info : Fin 3 → Bool, w info
    d ![false, false, false] = 2 ∧
    (∀ info : Fin 3 → Bool, info ≠ ![false, false, false] → 3 ≤ d info) ∧
    (∑ info : Fin 3 → Bool, if info 0 = false then w info / Z else 0) = 69 / 141 ∧
    (∑ info : Fin 3 → Bool, if info 0 = true  then w info / Z else 0) = 72 / 141 := by
  intro y d w Z
  have hd000 : d ![false, false, false] = 2 := by decide
  have hd001 : d ![false, false, true]  = 7 := by decide
  have hd010 : d ![false, true,  false] = 7 := by decide
  have hd011 : d ![false, true,  true]  = 8 := by decide
  have hd100 : d ![true,  false, false] = 3 := by decide
  have hd101 : d ![true,  false, true]  = 4 := by decide
  have hd110 : d ![true,  true,  false] = 4 := by decide
  have hd111 : d ![true,  true,  true]  = 5 := by decide
  have hZ : Z = 141 / 256 := by
    unfold Z w
    rw [sum_fin3_bool, hd000, hd001, hd010, hd011, hd100, hd101, hd110, hd111]
    norm_num
  refine ⟨hd000, by decide, ?_, ?_⟩
  · rw [sum_fin3_bool]
    simp only [Matrix.cons_val_zero, ↓reduceIte, Bool.true_eq_false]
    unfold w
    rw [hZ, hd000, hd001, hd010, hd011]
    norm_num
  · rw [sum_fin3_bool]
    simp only [Matrix.cons_val_zero, ↓reduceIte, Bool.false_eq_true]
    unfold w
    rw [hZ, hd100, hd101, hd110, hd111]
    norm_num

end Code75Separation

/-! ## Section 3: Wolf '78 Syndrome Trellis Bound & Coordinate-Permutation Sensitivity (`F6`) -/

section WolfSyndromeTrellis

/-- Linear block code defined by parity-check matrix `H : Matrix (Fin r) (Fin n) F`:
`c ∈ linearCode H ↔ H *ᵥ c = 0`. -/
def linearCode {F : Type*} [Fintype F] [DecidableEq F] [CommRing F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) : Finset (Fin n → F) :=
  Finset.univ.filter fun c => H.mulVec c = 0

/-- Wolf '78 partial syndrome after processing the first `t` codeword coordinates (`t ≤ n`):
`s_t(c) = ∑_{j < t} c_j · H_{·, j} ∈ F^r`. -/
def wolfPrefixSyndrome {F : Type*} [CommRing F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) (c : Fin n → F) (t : ℕ) : Fin r → F :=
  fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < t), H i j * c j

/-- One-step Wolf '78 syndrome trellis transition: `s_{t+1} = s_t + c_t · H_{·, t}`. -/
theorem wolfPrefixSyndrome_succ {F : Type*} [CommRing F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) (c : Fin n → F) {t : ℕ} (ht : t < n) :
    wolfPrefixSyndrome H c (t + 1) =
      fun i => wolfPrefixSyndrome H c t i + H i ⟨t, ht⟩ * c ⟨t, ht⟩ := by
  funext i
  unfold wolfPrefixSyndrome
  have hsplit : Finset.univ.filter (fun j : Fin n => j.1 < t + 1) =
      insert (⟨t, ht⟩ : Fin n) (Finset.univ.filter (fun j : Fin n => j.1 < t)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨t, ht⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.1 < t) := by simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

/-- **Wolf '78 Exact Codeword–Path Correspondence (`wolf78_syndrome_path_iff_codeword`):**
A vector `c : Fin n → F` traces a zero-to-zero path in Wolf's syndrome trellis
(`wolfPrefixSyndrome H c n = 0`) if and only if `H *ᵥ c = 0` (`c ∈ linearCode H`). -/
theorem wolf78_syndrome_path_iff_codeword {F : Type*} [Fintype F] [DecidableEq F] [CommRing F]
    {r n : ℕ} (H : Matrix (Fin r) (Fin n) F) (c : Fin n → F) :
    wolfPrefixSyndrome H c n = 0 ↔ c ∈ linearCode H := by
  have hall : Finset.univ.filter (fun j : Fin n => j.1 < n) = Finset.univ := by
    ext j; simp
  have heq : wolfPrefixSyndrome H c n = H.mulVec c := by
    funext i
    unfold wolfPrefixSyndrome Matrix.mulVec dotProduct
    rw [hall]
  rw [heq]
  simp [linearCode]

/-- Additive linearity of `wolfPrefixSyndrome`. -/
theorem wolfPrefixSyndrome_add {F : Type*} [CommRing F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) (c₁ c₂ : Fin n → F) (t : ℕ) :
    wolfPrefixSyndrome H (c₁ + c₂) t =
      wolfPrefixSyndrome H c₁ t + wolfPrefixSyndrome H c₂ t := by
  funext i
  unfold wolfPrefixSyndrome
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Negation linearity of `wolfPrefixSyndrome`. -/
theorem wolfPrefixSyndrome_neg {F : Type*} [CommRing F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) (c : Fin n → F) (t : ℕ) :
    wolfPrefixSyndrome H (-c) t = -wolfPrefixSyndrome H c t := by
  funext i
  unfold wolfPrefixSyndrome
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Live (pruned) Wolf '78 syndrome state space at depth `t ≤ n`: the exact set of partial
syndromes reached at depth `t` by valid codewords `c ∈ linearCode H`. -/
def wolfLiveStates {F : Type*} [Fintype F] [DecidableEq F] [CommRing F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) (t : ℕ) : Finset (Fin r → F) :=
  (linearCode H).image (fun c => wolfPrefixSyndrome H c t)

/-- Past subcode `C_{<t}`: codewords vanishing on all coordinates `j ≥ t`. -/
def pastSubcode {F : Type*} [Fintype F] [DecidableEq F] [CommRing F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) (t : ℕ) : Finset (Fin n → F) :=
  (linearCode H).filter fun c => ∀ j : Fin n, t ≤ j.1 → c j = 0

/-- Future subcode `C_{≥t}`: codewords vanishing on all coordinates `j < t`. -/
def futureSubcode {F : Type*} [Fintype F] [DecidableEq F] [CommRing F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) (t : ℕ) : Finset (Fin n → F) :=
  (linearCode H).filter fun c => ∀ j : Fin n, j.1 < t → c j = 0

/-- Prefix restriction of a vector `c : Fin n → F` to coordinates `< t`. -/
def prefixRestrict {F : Type*} [Zero F] {n : ℕ} (c : Fin n → F) (t : ℕ) : Fin n → F :=
  fun j => if j.1 < t then c j else 0

/-- Suffix restriction of a vector `c : Fin n → F` to coordinates `≥ t`. -/
def suffixRestrict {F : Type*} [Zero F] {n : ℕ} (c : Fin n → F) (t : ℕ) : Fin n → F :=
  fun j => if j.1 < t then 0 else c j

/-- Every vector decomposes as `prefixRestrict c t + suffixRestrict c t`. -/
theorem prefix_add_suffix {F : Type*} [CommRing F] {n : ℕ} (c : Fin n → F) (t : ℕ) :
    prefixRestrict c t + suffixRestrict c t = c := by
  funext j
  unfold prefixRestrict suffixRestrict
  by_cases h : j.1 < t <;> simp [h]

/-- `H *ᵥ (prefixRestrict c t)` equals `wolfPrefixSyndrome H c t`. -/
theorem mulVec_prefixRestrict {F : Type*} [CommRing F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) (c : Fin n → F) (t : ℕ) :
    H.mulVec (prefixRestrict c t) = wolfPrefixSyndrome H c t := by
  funext i
  unfold Matrix.mulVec dotProduct prefixRestrict wolfPrefixSyndrome
  have hterm : ∀ j : Fin n, H i j * (if j.1 < t then c j else 0) =
      if j.1 < t then H i j * c j else 0 := fun j => by
    by_cases h : j.1 < t <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_filter]

/-- **Wolf '78 Past–Future Minimal Quotient Theorem (`wolf78_live_states_card_mul_past_future`):**
At every depth `t ≤ n`, the kernel of the partial-syndrome map `c ↦ wolfPrefixSyndrome H c t` on
`linearCode H` is in exact bijection with `pastSubcode H t × futureSubcode H t`, and every fiber
over `s ∈ wolfLiveStates H t` has identical cardinality `|C_{<t}| · |C_{≥t}|`. Hence
`|wolfLiveStates H t| · |pastSubcode H t| · |futureSubcode H t| = |linearCode H|`, certifying
exact minimality of Wolf's pruned syndrome trellis at every coordinate! -/
theorem wolf78_live_states_card_mul_past_future {F : Type*} [Fintype F] [DecidableEq F]
    [CommRing F] {r n : ℕ} (H : Matrix (Fin r) (Fin n) F) (t : ℕ) :
    (wolfLiveStates H t).card * ((pastSubcode H t).card * (futureSubcode H t).card) =
      (linearCode H).card := by
  -- Characterize the kernel `K_t = {c ∈ C | wolfPrefixSyndrome H c t = 0}`.
  let K : Finset (Fin n → F) := (linearCode H).filter fun c => wolfPrefixSyndrome H c t = 0
  have hK_card : K.card = (pastSubcode H t).card * (futureSubcode H t).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun c _ => (prefixRestrict c t, suffixRestrict c t)) ?_ ?_ ?_
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcC, hcSyn⟩
      have hc0 : H.mulVec c = 0 := (Finset.mem_filter.mp hcC).2
      have hp0 : H.mulVec (prefixRestrict c t) = 0 := by
        rw [mulVec_prefixRestrict, hcSyn]
      have hs0 : H.mulVec (suffixRestrict c t) = 0 := by
        have hadd := congrArg H.mulVec (prefix_add_suffix c t)
        rw [Matrix.mulVec_add, hp0, zero_add, hc0] at hadd
        exact hadd
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩, ?_⟩
        intro j hj
        have hnot : ¬ (j.1 < t) := by omega
        simp [prefixRestrict, hnot]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩, ?_⟩
        intro j hj
        simp [suffixRestrict, hj]
    · intro c₁ _ c₂ _ heq
      rcases Prod.mk.inj heq with ⟨hp, hs⟩
      rw [← prefix_add_suffix c₁ t, ← prefix_add_suffix c₂ t, hp, hs]
    · intro p hp
      rcases p with ⟨c₁, c₂⟩
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rcases Finset.mem_filter.mp h1 with ⟨h1C, h1Z⟩
      rcases Finset.mem_filter.mp h2 with ⟨h2C, h2Z⟩
      dsimp only at h1C h1Z h2C h2Z
      have h10 : H.mulVec c₁ = 0 := (Finset.mem_filter.mp h1C).2
      have h20 : H.mulVec c₂ = 0 := (Finset.mem_filter.mp h2C).2
      have hpre1 : prefixRestrict (c₁ + c₂) t = c₁ := by
        funext j
        unfold prefixRestrict
        by_cases hj : j.1 < t
        · simp only [hj, ↓reduceIte, Pi.add_apply, h2Z j hj, add_zero]
        · have hge : t ≤ j.1 := by omega
          simp only [hj, ↓reduceIte, (h1Z j hge).symm]
      have hsuf2 : suffixRestrict (c₁ + c₂) t = c₂ := by
        funext j
        unfold suffixRestrict
        by_cases hj : j.1 < t
        · simp only [hj, ↓reduceIte, (h2Z j hj).symm]
        · have hge : t ≤ j.1 := by omega
          simp only [hj, ↓reduceIte, Pi.add_apply, h1Z j hge, zero_add]
      refine ⟨c₁ + c₂, ?_, Prod.ext hpre1 hsuf2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Matrix.mulVec_add, h10, h20, add_zero]
      · rw [← mulVec_prefixRestrict, hpre1, h10]
  -- Every fiber over `s ∈ wolfLiveStates H t` is a coset `c₀ + K`, hence has cardinality `K.card`.
  have hfiber : ∀ s ∈ wolfLiveStates H t,
      ((linearCode H).filter fun c => wolfPrefixSyndrome H c t = s).card = K.card := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨c₀, hc₀C, rfl⟩
    have hc₀0 : H.mulVec c₀ = 0 := (Finset.mem_filter.mp hc₀C).2
    refine Finset.card_bij (fun c _ => c - c₀) ?_ ?_ ?_
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcC, hcSyn⟩
      have hc0 : H.mulVec c = 0 := (Finset.mem_filter.mp hcC).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, hc0, hc₀0, neg_zero, add_zero]
      · rw [sub_eq_add_neg, wolfPrefixSyndrome_add, wolfPrefixSyndrome_neg, hcSyn, add_neg_cancel]
    · intro c₁ _ c₂ _ heq
      exact sub_left_inj.mp heq
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkC, hkSyn⟩
      have hk0 : H.mulVec k = 0 := (Finset.mem_filter.mp hkC).2
      refine ⟨k + c₀, ?_, add_sub_cancel_right k c₀⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Matrix.mulVec_add, hk0, hc₀0, add_zero]
      · rw [wolfPrefixSyndrome_add, hkSyn, zero_add]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := linearCode H) (t := wolfLiveStates H t)
    (f := fun c => wolfPrefixSyndrome H c t)
    (fun c hc => Finset.mem_image.mpr ⟨c, hc, rfl⟩)
  rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hK_card]

/-- **Wolf '78 Syndrome Trellis State-Complexity Bound (`wolf78_state_complexity_le_min`):**
At EVERY depth `t ≤ n`, the number of live syndrome states `|wolfLiveStates H t|` satisfies:
1. `|wolfLiveStates H t| ≤ |F|^r` (bounded by the ambient syndrome space `F^r`),
2. `|wolfLiveStates H t| ≤ |linearCode H|` (bounded by the codebook size `q^k`),
3. `|wolfLiveStates H t| ≤ |F|^t` (bounded by the prefix alphabet `F^t`),
4. `|wolfLiveStates H t| ≤ |F|^{n - t}` (bounded by the suffix alphabet `F^{n - t}`),
and in particular `|wolfLiveStates H t| ≤ min (|linearCode H|) (|F|^r)`. -/
theorem wolf78_state_complexity_le_min {F : Type*} [Fintype F] [DecidableEq F] [CommRing F]
    {r n : ℕ} (H : Matrix (Fin r) (Fin n) F) (t : ℕ) (ht : t ≤ n) :
    (wolfLiveStates H t).card ≤ min (linearCode H).card ((Fintype.card F) ^ r) ∧
    (wolfLiveStates H t).card ≤ (Fintype.card F) ^ t ∧
    (wolfLiveStates H t).card ≤ (Fintype.card F) ^ (n - t) := by
  have hle_r : (wolfLiveStates H t).card ≤ (Fintype.card F) ^ r := by
    calc
      (wolfLiveStates H t).card ≤ Fintype.card (Fin r → F) := Finset.card_le_univ _
      _ = (Fintype.card F) ^ r := by simp [Fintype.card_pi]
  have hle_C : (wolfLiveStates H t).card ≤ (linearCode H).card :=
    Finset.card_image_le
  have hle_t : (wolfLiveStates H t).card ≤ (Fintype.card F) ^ t := by
    let φ : (Fin t → F) → (Fin r → F) :=
      fun p i => ∑ j : Fin t, H i ⟨j.1, lt_of_lt_of_le j.2 ht⟩ * p j
    have hsub : wolfLiveStates H t ⊆ Finset.univ.image φ := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨c, _, rfl⟩
      refine Finset.mem_image.mpr ⟨fun j : Fin t => c ⟨j.1, lt_of_lt_of_le j.2 ht⟩,
        Finset.mem_univ _, ?_⟩
      funext i
      unfold φ wolfPrefixSyndrome
      symm
      refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin t))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 ht⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun _ _ => rfl)
    calc
      (wolfLiveStates H t).card ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin t → F)).card := Finset.card_image_le
      _ = (Fintype.card F) ^ t := by simp [Fintype.card_pi]
  have hle_nt : (wolfLiveStates H t).card ≤ (Fintype.card F) ^ (n - t) := by
    let ψ : (Fin (n - t) → F) → (Fin r → F) :=
      fun q i => -(∑ j : Fin (n - t), H i ⟨t + j.1, by omega⟩ * q j)
    have hsub : wolfLiveStates H t ⊆ Finset.univ.image ψ := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨c, hcC, rfl⟩
      have hc0 : H.mulVec c = 0 := (Finset.mem_filter.mp hcC).2
      refine Finset.mem_image.mpr ⟨fun j : Fin (n - t) => c ⟨t + j.1, by omega⟩,
        Finset.mem_univ _, ?_⟩
      funext i
      have hi0 : (H.mulVec c) i = 0 := by rw [hc0]; rfl
      have hsplit : (H.mulVec c) i =
          wolfPrefixSyndrome H c t i +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ (j.1 < t)), H i j * c j := by
        unfold Matrix.mulVec dotProduct wolfPrefixSyndrome
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < t)
          (fun j => H i j * c j)).symm
      have hsuf : (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ (j.1 < t)), H i j * c j) =
          ∑ j : Fin (n - t), H i ⟨t + j.1, by omega⟩ * c ⟨t + j.1, by omega⟩ := by
        refine Finset.sum_bij (fun j hj => (⟨j.1 - t, by
            have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - t)))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ heq => by
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have hv : j₁.1 - t = j₂.1 - t := congrArg Fin.val heq
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨t + j.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by simp)⟩)
          (fun j hj => by
            have h1 := (Finset.mem_filter.mp hj).2
            have heq : (⟨t + (j.1 - t), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            rw [heq])
      unfold ψ
      rw [← hsuf]
      have hsum0 : wolfPrefixSyndrome H c t i +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ (j.1 < t)), H i j * c j = 0 := by
        rw [← hsplit, hi0]
      exact (eq_neg_of_add_eq_zero_left hsum0).symm
    calc
      (wolfLiveStates H t).card ≤ (Finset.univ.image ψ).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (n - t) → F)).card := Finset.card_image_le
      _ = (Fintype.card F) ^ (n - t) := by simp [Fintype.card_pi]
  exact ⟨le_min hle_C hle_r, hle_t, hle_nt⟩

/-- Column-permuted parity-check matrix `H · P_σ`, matching coordinate permutation `σ ∈ S_n`
(`MinimumTrellisComplexityPermutationDefs.lean`). -/
def permuteParityCheck {F : Type*} {r n : ℕ} (σ : Equiv.Perm (Fin n))
    (H : Matrix (Fin r) (Fin n) F) : Matrix (Fin r) (Fin n) F :=
  fun i j => H i (σ j)

/-- Maximum Wolf syndrome trellis state count across all depths `0 ≤ t ≤ n`. -/
def maxWolfTrellisStates {F : Type*} [Fintype F] [DecidableEq F] [CommRing F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) : ℕ :=
  Finset.univ.sup fun t : Fin (n + 1) => (wolfLiveStates H t.1).card

/-- Parity-check matrix of the `[4, 2]` binary linear code `C = span{(1,1,0,0), (0,0,1,1)}`. -/
def parityCheck42 : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1]]

/-- **Wolf '78 Coordinate-Permutation Trellis Complexity Gap (`wolf78_permutation_complexity_gap`):**
Strictly advances beyond `atlas-lean` `MinimumTrellisComplexityPermutationDefs.lean` (definitions
only) by proving an explicit `[4, 2]` binary linear code `C = span{(1,1,0,0), (0,0,1,1)}` whose
Wolf minimal syndrome trellis state profile is `[1, 2, 1, 2, 1]` (max `2`) under the identity
ordering, but jumps to `[1, 2, 4, 2, 1]` (max `4`, saturating Wolf's bound `min(2^2, 2^{4-2}) = 4`)
under the coordinate transposition `Equiv.swap 1 2`! -/
theorem wolf78_permutation_complexity_gap :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let H₁ := parityCheck42
    let H₂ := permuteParityCheck σ parityCheck42
    (linearCode H₁).card = 4 ∧
    (linearCode H₂).card = 4 ∧
    (List.ofFn fun t : Fin 5 => (wolfLiveStates H₁ t.1).card) = [1, 2, 1, 2, 1] ∧
    (List.ofFn fun t : Fin 5 => (wolfLiveStates H₂ t.1).card) = [1, 2, 4, 2, 1] ∧
    maxWolfTrellisStates H₁ = 2 ∧
    maxWolfTrellisStates H₂ = 4 ∧
    maxWolfTrellisStates H₁ < maxWolfTrellisStates H₂ := by
  decide

/-- **Module 2 Synthesis (`bcjr74_wolf78_trellis_synthesis`):**
Unites BCJR '74 exact forward–backward symbol-APP marginalization, partition invariance,
symbol-MAP BER optimality, the exact `(7, 5)_8` MLSD `2/5` vs. MAP `3/5` separation, Wolf '78's
syndrome trellis bound `≤ min(|C|, |F|^r)` + past–future minimality formula, and the `[4, 2]`
coordinate-permutation trellis complexity gap `2 < 4`. -/
theorem bcjr74_wolf78_trellis_synthesis :
    (∀ {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
      (tr : Trellis S U) {T : ℕ} (α₀ : S → ℝ) (γ : Fin T → S → U → ℝ) (βT : S → ℝ)
      (t : Fin T) (a : U),
      (∑ s₀ : S, ∑ u : Fin T → U, if u t = a then trellisPathWeight tr α₀ γ βT s₀ u else 0) =
        ∑ s : S, bcjrAlpha tr α₀ γ t.1 (Nat.le_of_lt t.2) s *
          γ t s a * bcjrBeta tr γ βT (t.1 + 1) t.2 (tr.nextState s a)) ∧
    ((∑ info : Fin 2 → Bool, if info 0 = false then
        dmcCodewordLik75 info / (∑ j : Fin 2 → Bool, dmcCodewordLik75 j) else 0) = 2 / 5 ∧
     (∑ info : Fin 2 → Bool, if info 0 = true then
        dmcCodewordLik75 info / (∑ j : Fin 2 → Bool, dmcCodewordLik75 j) else 0) = 3 / 5) ∧
    (∀ {F : Type} [Fintype F] [DecidableEq F] [CommRing F] {r n : ℕ}
      (H : Matrix (Fin r) (Fin n) F) (t : ℕ), t ≤ n →
      (wolfLiveStates H t).card ≤ min (linearCode H).card ((Fintype.card F) ^ r) ∧
      (wolfLiveStates H t).card * ((pastSubcode H t).card * (futureSubcode H t).card) =
        (linearCode H).card) ∧
    (maxWolfTrellisStates parityCheck42 = 2 ∧
      maxWolfTrellisStates (permuteParityCheck (Equiv.swap 1 2) parityCheck42) = 4) :=
  ⟨fun {_ _} _ _ _ _ tr {_} α₀ γ βT t a => bcjr74_symbol_app_exact tr α₀ γ βT t a,
   ⟨bcjr74_75_mlsd_2_5_vs_map_3_5.2.1.2.2.2.2.2.1,
    bcjr74_75_mlsd_2_5_vs_map_3_5.2.1.2.2.2.2.2.2⟩,
   fun {_} _ _ _ {_ _} H t ht => ⟨(wolf78_state_complexity_le_min H t ht).1,
     wolf78_live_states_card_mul_past_future H t⟩,
   ⟨wolf78_permutation_complexity_gap.2.2.2.2.1,
    wolf78_permutation_complexity_gap.2.2.2.2.2.1⟩⟩

end WolfSyndromeTrellis

end PNP.BCJRSymbolAPPAndWolfTrellisTheorem
