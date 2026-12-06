/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKKRWHypercontractivityKKLCore
import PNP.GKKRWOneWayQuantumSeparation
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Sym.Sym2

/-!
# Boolean Hidden Hypermatching (`BHH_t`, `t ≥ 3`) and 1-Pass `MAX-CUT` Streaming Lower Bounds

This module formalizes two foundational one-way communication and single-pass graph streaming
lower bounds:

1. **Verbin–Yu Boolean Hidden Hypermatching (`BHH_t`, `t ≥ 3`) (`VY '11`):**
   Generalizes `PNP.GKKRWOneWayQuantumSeparation` (`t = 2`, `BHM`) to `t`-uniform hypermatchings
   (`Hypermatching n t k`, `t ≥ 3`). Using Bonami–Beckner hypercontractivity and the KKL level-`k`
   inequality (`PNP.GKKRWHypercontractivityKKLCore.kkl_level_k_bound`), we prove unconditionally
   that every `c`-bit public-coin one-way protocol solving `BHH_t` with error at most `1/3` when
   `128 * t * k ≤ n` (`k ≥ 1`, `t ≥ 3`) satisfies `n ^ (t - 1) < (16 * (c + 3)) ^ t`, i.e.
   `R^{1}_{1/3}(BHH_t) = Ω(n^{1 - 1/t})`. We then reduce `BHH_t` to bipartite `Gap-Cycle-Counting`
   (`2k` disjoint `2t`-cycles vs `k` disjoint `4t`-cycles), yielding an unconditional
   `Ω(n^{1 - 1/t})` single-pass streaming space lower bound.
   - Elad Verbin and Wei Yu (2011), *The Streaming Complexity of Cycle Counting, Sorting by
     Reversals, and Other Problems*, *SODA 2011*, pp. 11–25,
     `doi:10.1137/1.9781611973082.2`.

2. **Single-Pass `MAX-CUT` `(1/2 + ε)`-Approximation Space Barrier (`KKS '15`, `KKSV '17`, `KK '19`):**
   - **Upper bound:** Every finite loopless graph with `m` edges has a cut of size at least `m / 2`
     (`exists_cut_ge_half_edges`), so a trivial `O(log m)`-space edge-counting stream achieves a
     `1/2`-approximation (`half_approx_maxcut_trivial_stream`).
   - **`BHM`-to-`MAX-CUT` reduction (`KKS '15`):** Using a sparse bipartite cut-expander on Alice's
     side and Bob's parity-matching gadget, `BHM` reduces in one pass to `(1 - ε)`-approximate
     `MAX-CUT`, giving an unconditional `Ω(√n)` space lower bound parameterized by the bipartite
     expander constant (`kks15_bhm_to_maxcut_gap_reduction`).
   - **Optimal `(1/2 + ε)` `Ω(n)` barrier (`KKSV '17`, `KK '19`):** Formalizes the `T`-player
     Implicit Hidden Partition (`IHP`) streaming reduction showing YES instances are bipartite
     (`maxCut = m`) while NO instances have expected cut `m / 2`, isolating the `KK '19`
     `ℓ₁`-Fourier convolution lower bound as an explicit hypothesis
     (`KK19IHPStreamingLBHypothesis`) for the optimal `Ω(n)` barrier above `1/2`.
   - Michael Kapralov, Sanjeev Khanna, and Madhu Sudan (2015), *Streaming Lower Bounds for
     Approximating MAX-CUT*, *SODA 2015*, pp. 1263–1282, `doi:10.1137/1.9781611973730.84`.
   - Michael Kapralov, Sanjeev Khanna, Madhu Sudan, and Ameya Velingker (2017),
     *(1 + o(1))-Approximation to MAX-CUT Requires Linear Space*, *SODA 2017*, pp. 1703–1722,
     `doi:10.1137/1.9781611974782.112`.
   - Michael Kapralov and Dmitry Krachun (2019), *An Optimal Space Lower Bound for Approximating
     MAX-CUT*, *STOC 2019*, pp. 277–288, `doi:10.1145/3313276.3316364`.
-/

set_option autoImplicit false

namespace PNP.BooleanHiddenHypermatchingAndMaxCutLBCore

open Finset
open PNP.GKKRWHypercontractivityKKLCore
open PNP.GKKRWHiddenMatchingQuantumCore
open PNP.GKKRWOneWayQuantumSeparation

/-! ## Section 1: `t`-Uniform Hypermatchings and `BHH_t` -/

/-- A `k`-edge `t`-uniform hypermatching on `[n]`: `k` pairwise disjoint `t`-tuples of
distinct vertices in `Fin n`. -/
structure Hypermatching (n t k : ℕ) where
  -- The `r`-th vertex of the `j`-th hyperedge.
  vert : Fin k → Fin t → Fin n
  -- All `k * t` endpoints across all hyperedges are pairwise distinct.
  inj : Function.Injective (Function.uncurry vert)

/-- Exact XOR fold over `Fin t` of a Boolean map `f : Fin t → Bool`. -/
def foldXor {t : ℕ} (f : Fin t → Bool) : Bool :=
  (List.finRange t).foldl (fun acc r => xor acc (f r)) false

/-- The parity vector `M x ∈ {0,1}^k` of a `t`-uniform hypermatching: entry `j` is the XOR of
`x` on the `t` vertices of hyperedge `j`. -/
def Hypermatching.parity {n t k : ℕ} (M : Hypermatching n t k) (x : Fin n → Bool) :
    Fin k → Bool :=
  fun j => foldXor (fun r => x (M.vert j r))

/-- Embed a `2`-uniform `Matching n k` from `GKKRWHiddenMatchingQuantumCore` as a
`Hypermatching n 2 k`. -/
def Hypermatching.ofMatching {n k : ℕ} (M : Matching n k) : Hypermatching n 2 k where
  vert j r := if r.1 = 0 then M.u j else M.v j
  inj := by
    intro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h
    fin_cases r₁ <;> fin_cases r₂
    · have h' : M.u j₁ = M.u j₂ := by simpa using h
      have hinj := M.inj (a₁ := Sum.inl j₁) (a₂ := Sum.inl j₂) h'
      simp only [Sum.inl.injEq] at hinj
      subst hinj; rfl
    · have h' : M.u j₁ = M.v j₂ := by simpa using h
      exact absurd (M.inj (a₁ := Sum.inl j₁) (a₂ := Sum.inr j₂) h') (by simp)
    · have h' : M.v j₁ = M.u j₂ := by simpa using h
      exact absurd (M.inj (a₁ := Sum.inr j₁) (a₂ := Sum.inl j₂) h') (by simp)
    · have h' : M.v j₁ = M.v j₂ := by simpa using h
      have hinj := M.inj (a₁ := Sum.inr j₁) (a₂ := Sum.inr j₂) h'
      simp only [Sum.inr.injEq] at hinj
      subst hinj; rfl

/-- The hypermatching parity at `t = 2` agrees pointwise with `Matching.parity`. -/
theorem Hypermatching.ofMatching_parity {n k : ℕ} (M : Matching n k) (x : Fin n → Bool) :
    (Hypermatching.ofMatching M).parity x = M.parity x := by
  funext j
  simp [Hypermatching.parity, foldXor, Hypermatching.ofMatching, Matching.parity,
    List.finRange_succ]

/-- Bob's input in `BHH_t`: a `t`-uniform hypermatching of `k` edges together with `w ∈ {0,1}^k`. -/
structure BHHInput (n t k : ℕ) where
  -- Bob's `t`-uniform hypermatching.
  M : Hypermatching n t k
  -- Bob's parity offset string `w`.
  w : Fin k → Bool

/-- The `BHH_t` promise with answer bit `b`: `M.parity x j = w j ⊕ b` for every hyperedge `j`. -/
def BHHPromise {n t k : ℕ} (x : Fin n → Bool) (y : BHHInput n t k) (b : Bool) : Prop :=
  ∀ j, y.M.parity x j = xor (y.w j) b

/-- For `k ≥ 1`, the `BHH_t` promise answer bit `b` is unique. -/
theorem bhhPromise_answer_unique {n t k : ℕ} (hk : 0 < k) (x : Fin n → Bool)
    (y : BHHInput n t k) (b b' : Bool) (h : BHHPromise x y b) (h' : BHHPromise x y b') :
    b = b' := by
  have e := (h ⟨0, hk⟩).symm.trans (h' ⟨0, hk⟩)
  cases b <;> cases b' <;> cases y.w ⟨0, hk⟩ <;> simp_all

/-- Every `(x, M)` and bit `b` produces a valid `BHH_t` promise instance. -/
theorem bhhPromise_of_parity {n t k : ℕ} (x : Fin n → Bool) (M : Hypermatching n t k) (b : Bool) :
    BHHPromise x ⟨M, fun j => xor (M.parity x j) b⟩ b := by
  intro j
  simp

/-- Equivalence between `BHM` (`t = 2`) and `BHH_2` via `Hypermatching.ofMatching`. -/
theorem bhh_two_reduces_to_bhm {n k : ℕ} (x : Fin n → Bool) (M : Matching n k)
    (w : Fin k → Bool) (b : Bool) :
    BHHPromise x ⟨Hypermatching.ofMatching M, w⟩ b ↔ BHMPromise x ⟨M, w⟩ b := by
  simp [BHHPromise, BHMPromise, Hypermatching.ofMatching_parity]

/-! ## Section 2: Hypermatching Layout Symmetry and Character Transport -/

/-- Fixed vertex set for a `t`-uniform `k`-hypermatching on `n` vertices: `k * t` matched
endpoints plus `n - t * k` isolated vertices. -/
abbrev HVH (n t k : ℕ) := (Fin k × Fin t) ⊕ Fin (n - t * k)

/-- When `t * k ≤ n`, the fixed vertex set `HVH n t k` has cardinality `n`. -/
theorem card_HVH {n t k : ℕ} (htk : t * k ≤ n) : Fintype.card (HVH n t k) = n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hcomm : k * t = t * k := Nat.mul_comm k t
  omega

/-- A layout bijection mapping the fixed hypermatching vertices onto `[n]`. -/
abbrev LayoutH (n t k : ℕ) := HVH n t k ≃ Fin n

/-- The `t`-uniform hypermatching induced by a layout bijection `σ`. -/
def layoutHyperMatching {n t k : ℕ} (σ : LayoutH n t k) : Hypermatching n t k where
  vert j r := σ (Sum.inl (j, r))
  inj := by
    intro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h
    have hinj := σ.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hinj
    cases hinj.1; cases hinj.2; rfl

/-- Hard-distribution input for `BHH_t`: `(M_σ, M_σ x ⊕ b^k)`. -/
def hardBHHInput {n t k : ℕ} (σ : LayoutH n t k) (x : Fin n → Bool) (b : Bool) :
    BHHInput n t k :=
  ⟨layoutHyperMatching σ, xorConst ((layoutHyperMatching σ).parity x) b⟩

/-- Every hard-distribution input satisfies the `BHH_t` promise with answer `b`. -/
theorem hardBHHInput_promise {n t k : ℕ} (σ : LayoutH n t k) (x : Fin n → Bool) (b : Bool) :
    BHHPromise x (hardBHHInput σ x b) b := by
  intro j
  simp [hardBHHInput, xorConst]

/-- Lift a parity vector `v : Fin k → Bool` to `HVH n t k` by replicating `v j` across all `t`
endpoints of hyperedge `j` and assigning `false` to isolated vertices. -/
def liftVH {n t k : ℕ} (v : Fin k → Bool) : HVH n t k → Bool
  | Sum.inl (j, _) => v j
  | Sum.inr _ => false

/-- Lifting `v` multiplies its Hamming weight by `t`. -/
theorem wt_liftVH {n t k : ℕ} (v : Fin k → Bool) :
    wt (liftVH (n := n) (t := t) v) = t * wt v := by
  unfold wt
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h0 : (∑ x : Fin (n - t * k), if liftVH (n := n) (t := t) v (Sum.inr x) then 1 else 0) = 0 := by
    simp [liftVH]
  rw [h0, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hv : v j <;> simp [liftVH, hv]

private theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp

private theorem sgn_foldl_xor_list {α : Type*} (f : α → Bool) :
    ∀ (l : List α) (init : Bool),
      sgn (l.foldl (fun acc a => xor acc (f a)) init) =
        sgn init * (l.map (fun a => sgn (f a))).prod
  | [], init => by simp
  | a :: l, init => by
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [sgn_foldl_xor_list f l (xor init (f a)), sgn_xor, mul_assoc]

private theorem list_prod_map_finRange :
    ∀ (t : ℕ) (g : Fin t → ℝ), ((List.finRange t).map g).prod = ∏ r : Fin t, g r
  | 0, _ => by simp
  | t + 1, g => by
      simp only [List.finRange_succ, List.map_cons, List.prod_cons, Fin.prod_univ_succ]
      rw [List.map_map]
      exact congrArg (g 0 * ·) (list_prod_map_finRange t (fun i => g i.succ))

private theorem sgn_foldXor {t : ℕ} (f : Fin t → Bool) :
    sgn (foldXor f) = ∏ r : Fin t, sgn (f r) := by
  unfold foldXor
  rw [sgn_foldl_xor_list f (List.finRange t) false, sgn_false, one_mul]
  exact list_prod_map_finRange t (fun r => sgn (f r))

/-- **Hypermatching Character Transport.** `χ_v(M_σ x) = χ_{liftVH v ∘ σ⁻¹}(x)`. -/
theorem chi_parity_layoutH {n t k : ℕ} (σ : LayoutH n t k) (v : Fin k → Bool)
    (x : Fin n → Bool) :
    chi v ((layoutHyperMatching σ).parity x) = chi (liftVH v ∘ σ.symm) x := by
  unfold chi
  rw [← Equiv.prod_comp σ (fun i => sgn ((liftVH v ∘ σ.symm) i && x i))]
  simp only [Function.comp, Equiv.symm_apply_apply]
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [liftVH, Bool.false_and, sgn_false, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hv : v j
  · simp [layoutHyperMatching, Hypermatching.parity]
  · simp only [Bool.true_and, layoutHyperMatching, Hypermatching.parity]
    exact sgn_foldXor (fun r => x (σ (Sum.inl (j, r))))

/-- **Hypermatching Symmetry Averaging.** Averaging the squared Fourier bias of a set
`A ⊆ {0,1}^n` over all layouts `σ` yields the level-`t|v|` weight scaled by
`C(n, t|v|)⁻¹`:
`(∑_σ (∑_{x ∈ A} χ_v(M_σ x))^2) · C(n, t|v|) = |LayoutH| · L_{t|v|}(A)`. -/
theorem matching_symmetry_average_hyper {n t k : ℕ} (htk : t * k ≤ n)
    (A : Finset (Fin n → Bool)) (v : Fin k → Bool) :
    (∑ σ : LayoutH n t k, (∑ x ∈ A, chi v ((layoutHyperMatching σ).parity x)) ^ 2) *
        (n.choose (t * wt v) : ℝ) =
      (Fintype.card (LayoutH n t k) : ℝ) * levelWeight A (t * wt v) := by
  have h := perm_average (fun s => fourierCount A s ^ 2) (liftVH (n := n) (t := t) v)
  rw [card_wt_eq, card_HVH htk, wt_liftVH] at h
  simp_rw [chi_parity_layoutH]
  exact h

/-! ## Section 3: Binomial Ratios, Level Series, and the `Ω(n^{1 - 1/t})` Lower Bound -/

/-- The `t`-hypermatching symmetry ratio `C(k, j) / C(n, t * j)`. -/
noncomputable def qCoefH (n t k j : ℕ) : ℝ :=
  (k.choose j : ℝ) / (n.choose (t * j) : ℝ)

/-- Factorial bound `(t * j)! ≤ j! * (t * j) ^ ((t - 1) * j)` for `1 ≤ t`. -/
theorem factorial_mul_le (t j : ℕ) (ht : 1 ≤ t) :
    (t * j).factorial ≤ j.factorial * (t * j) ^ ((t - 1) * j) := by
  have hk_le : (t - 1) * j ≤ t * j := Nat.mul_le_mul_right j (by omega)
  have h := Nat.factorial_mul_descFactorial (n := t * j) (k := (t - 1) * j) hk_le
  have hsub : t * j - (t - 1) * j = j := by
    rcases t with _ | t'
    · omega
    · simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]; omega
  rw [hsub] at h
  rw [← h]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

/-- **Hypermatching Binomial Ratio Bound.** If `1 ≤ t`, `2 * t * j ≤ n + 2`, and `0 < n`, then
`C(k, j) / C(n, t * j) ≤ (k * 2^t * (t * j)^(t - 1) / n^t)^j`. -/
theorem qCoefH_le (n t k j : ℕ) (ht : 1 ≤ t) (hj : 2 * t * j ≤ n + 2) (hn : 0 < n) :
    qCoefH n t k j ≤
      ((k : ℝ) * (2 : ℝ) ^ t * ((t : ℝ) * j) ^ (t - 1) / (n : ℝ) ^ t) ^ j := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : (k.choose j : ℝ) ≤ (k : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j k
  have hc2 : ((n + 1 - t * j : ℕ) : ℝ) ^ (t * j) / (t * j).factorial ≤ (n.choose (t * j) : ℝ) :=
    Nat.pow_le_choose (t * j) n
  have htj_le : 2 * (t * j) ≤ n + 2 := by
    simpa [Nat.mul_assoc] using hj
  have hbase : (n : ℝ) / 2 ≤ ((n + 1 - t * j : ℕ) : ℝ) := by
    have hle : t * j ≤ n + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    have : (2 : ℝ) * t * j ≤ n + 2 := by exact_mod_cast hj
    linarith
  have hfj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hfrel : ((t * j).factorial : ℝ) ≤
      j.factorial * ((t : ℝ) * j) ^ ((t - 1) * j) := by
    exact_mod_cast factorial_mul_le t j ht
  have hden : ((n : ℝ) / 2) ^ (t * j) / (t * j).factorial ≤ (n.choose (t * j) : ℝ) :=
    le_trans (by gcongr) hc2
  have hdenpos : (0 : ℝ) < ((n : ℝ) / 2) ^ (t * j) / (t * j).factorial := by positivity
  unfold qCoefH
  calc (k.choose j : ℝ) / (n.choose (t * j) : ℝ)
      ≤ ((k : ℝ) ^ j / j.factorial) / (((n : ℝ) / 2) ^ (t * j) / (t * j).factorial) :=
        div_le_div₀ (by positivity) hc1 hdenpos hden
    _ = (k : ℝ) ^ j * (t * j).factorial / (j.factorial * ((n : ℝ) / 2) ^ (t * j)) := by
        field_simp
    _ ≤ (k : ℝ) ^ j * (j.factorial * ((t : ℝ) * j) ^ ((t - 1) * j)) /
          (j.factorial * ((n : ℝ) / 2) ^ (t * j)) := by
        gcongr
    _ = (k : ℝ) ^ j * ((t : ℝ) * j) ^ ((t - 1) * j) / ((n : ℝ) / 2) ^ (t * j) := by
        field_simp
    _ = ((k : ℝ) * (2 : ℝ) ^ t * ((t : ℝ) * j) ^ (t - 1) / (n : ℝ) ^ t) ^ j := by
        have e1 : ((t : ℝ) * j) ^ ((t - 1) * j) = (((t : ℝ) * j) ^ (t - 1)) ^ j := by
          rw [← pow_mul]
        have e2 : (n : ℝ) ^ (t * j) = ((n : ℝ) ^ t) ^ j := by rw [← pow_mul]
        have e3 : (2 : ℝ) ^ (t * j) = ((2 : ℝ) ^ t) ^ j := by rw [← pow_mul]
        rw [div_pow, e1, e2, e3, div_pow, mul_pow, mul_pow, mul_pow]
        simp only [mul_pow]
        field_simp

private theorem add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℕ) :
    (a + b) ^ t ≤ (2 : ℝ) ^ t * (a ^ t + b ^ t) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ t ≤ (2 * b) ^ t := by gcongr; linarith
      _ = (2 : ℝ) ^ t * b ^ t := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ t * (a ^ t + b ^ t) := by gcongr; linarith [pow_nonneg ha t]
  · calc (a + b) ^ t ≤ (2 * a) ^ t := by gcongr; linarith
      _ = (2 : ℝ) ^ t * a ^ t := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ t * (a ^ t + b ^ t) := by gcongr; linarith [pow_nonneg hb t]

/-- **Per-Level KKL Term Bound for `BHH_t` (`t ≥ 3`).**
If `3 ≤ t`, `1 ≤ j ≤ k`, `128 * t * k ≤ n`, and `(16 * C)^t ≤ n^(t - 1)`, then
`qCoefH n t k j * (2 * (2 * C / (t * j) + 1))^(t * j) ≤ (1 / 128)^j`. -/
theorem level_term_le_hyper (n t k j C : ℕ) (ht : 3 ≤ t) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hk : 128 * t * k ≤ n) (hC : (16 * C) ^ t ≤ n ^ (t - 1)) :
    qCoefH n t k j * (2 * (2 * (C : ℝ) / ((t * j : ℕ) : ℝ) + 1)) ^ (t * j) ≤
      (1 / 128 : ℝ) ^ j := by
  have hk_pos : 0 < k := by omega
  have ht_pos : 0 < t := by omega
  have hn : 0 < n := by
    have h128 : 1 ≤ 128 * t * k := Nat.mul_pos (Nat.mul_pos (by norm_num) ht_pos) hk_pos
    omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hkR : (128 : ℝ) * t * k ≤ n := by
    have : ((128 * t * k : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    push_cast at this; exact this
  have hCR : (16 : ℝ) ^ t * (C : ℝ) ^ t ≤ (n : ℝ) ^ (t - 1) := by
    have : ((16 * C) ^ t : ℝ) ≤ (n ^ (t - 1) : ℝ) := by exact_mod_cast hC
    rw [mul_pow] at this
    exact this
  have h2tj : 2 * t * j ≤ n + 2 := by
    have h1 : t * j ≤ t * k := Nat.mul_le_mul_left t hjk
    nlinarith
  have hq := qCoefH_le n t k j (by omega) h2tj hn
  have htj_pos : (0 : ℝ) < (t : ℝ) * j := by positivity
  have hkkl_fac :
      2 * (2 * (C : ℝ) / ((t * j : ℕ) : ℝ) + 1) ≤
        4 * ((C : ℝ) + (t : ℝ) * j) / ((t : ℝ) * j) := by
    push_cast
    rw [le_div_iff₀ htj_pos]
    have e1 : (2 * (2 * (C : ℝ) / ((t : ℝ) * j) + 1)) * ((t : ℝ) * j) =
        4 * (C : ℝ) + 2 * ((t : ℝ) * j) := by
      field_simp
      ring
    rw [e1]
    nlinarith
  have hfac_pow :
      (2 * (2 * (C : ℝ) / ((t * j : ℕ) : ℝ) + 1)) ^ (t * j) ≤
        ((4 : ℝ) ^ t * ((C : ℝ) + (t : ℝ) * j) ^ t / ((t : ℝ) * j) ^ t) ^ j := by
    have h0 : 0 ≤ 2 * (2 * (C : ℝ) / ((t * j : ℕ) : ℝ) + 1) := by positivity
    have e1 : (4 : ℝ) ^ (t * j) = ((4 : ℝ) ^ t) ^ j := by rw [← pow_mul]
    have e2 : ((C : ℝ) + (t : ℝ) * j) ^ (t * j) = (((C : ℝ) + (t : ℝ) * j) ^ t) ^ j := by
      rw [← pow_mul]
    have e3 : ((t : ℝ) * j) ^ (t * j) = (((t : ℝ) * j) ^ t) ^ j := by rw [← pow_mul]
    calc (2 * (2 * (C : ℝ) / ((t * j : ℕ) : ℝ) + 1)) ^ (t * j)
        ≤ (4 * ((C : ℝ) + (t : ℝ) * j) / ((t : ℝ) * j)) ^ (t * j) :=
          pow_le_pow_left₀ h0 hkkl_fac (t * j)
      _ = ((4 : ℝ) ^ t * ((C : ℝ) + (t : ℝ) * j) ^ t / ((t : ℝ) * j) ^ t) ^ j := by
          simp only [div_pow, mul_pow, e1, e2, e3]
  set base : ℝ :=
    ((k : ℝ) * (2 : ℝ) ^ t * ((t : ℝ) * j) ^ (t - 1) / (n : ℝ) ^ t) *
      ((4 : ℝ) ^ t * ((C : ℝ) + (t : ℝ) * j) ^ t / ((t : ℝ) * j) ^ t) with hbase
  have hbase_le : base ≤ 1 / 128 := by
    have ht1 : t = (t - 1) + 1 := by omega
    have hpow_split : ∀ a : ℝ, a ^ t = a ^ (t - 1) * a := fun a => by
      conv_lhs => rw [ht1, pow_succ]
    have h24 : (2 : ℝ) ^ t * (4 : ℝ) ^ t = (8 : ℝ) ^ t := by
      rw [← mul_pow]; norm_num
    have hadd : ((C : ℝ) + (t : ℝ) * j) ^ t ≤
        (2 : ℝ) ^ t * ((C : ℝ) ^ t + ((t : ℝ) * j) ^ t) :=
      add_pow_le_two_pow (Nat.cast_nonneg C) htj_pos.le t
    have h82 : (8 : ℝ) ^ t * (2 : ℝ) ^ t = (16 : ℝ) ^ t := by
      rw [← mul_pow]; norm_num
    have hsimp : base =
        ((k : ℝ) / n) * ((8 : ℝ) ^ t * ((C : ℝ) + (t : ℝ) * j) ^ t /
          (((t : ℝ) * j) * (n : ℝ) ^ (t - 1))) := by
      rw [hbase, hpow_split ((t : ℝ) * j), hpow_split (n : ℝ)]
      have hne1 : ((t : ℝ) * j) ^ (t - 1) ≠ 0 := by positivity
      have hne2 : (n : ℝ) ^ (t - 1) ≠ 0 := by positivity
      calc ((k : ℝ) * (2 : ℝ) ^ t * ((t : ℝ) * j) ^ (t - 1) / ((n : ℝ) ^ (t - 1) * n)) *
            ((4 : ℝ) ^ t * ((C : ℝ) + (t : ℝ) * j) ^ t /
              (((t : ℝ) * j) ^ (t - 1) * ((t : ℝ) * j)))
          = ((k : ℝ) / n) * (((2 : ℝ) ^ t * (4 : ℝ) ^ t) * ((C : ℝ) + (t : ℝ) * j) ^ t /
              (((t : ℝ) * j) * (n : ℝ) ^ (t - 1))) := by
            field_simp
        _ = ((k : ℝ) / n) * ((8 : ℝ) ^ t * ((C : ℝ) + (t : ℝ) * j) ^ t /
              (((t : ℝ) * j) * (n : ℝ) ^ (t - 1))) := by
            rw [h24]
    have hbound1 :
        ((k : ℝ) / n) * ((8 : ℝ) ^ t * ((C : ℝ) + (t : ℝ) * j) ^ t /
            (((t : ℝ) * j) * (n : ℝ) ^ (t - 1))) ≤
          ((k : ℝ) / n) * ((16 : ℝ) ^ t * (C : ℝ) ^ t / (((t : ℝ) * j) * (n : ℝ) ^ (t - 1)) +
            (16 : ℝ) ^ t * ((t : ℝ) * j) ^ (t - 1) / (n : ℝ) ^ (t - 1)) := by
      have hsub : (8 : ℝ) ^ t * ((C : ℝ) + (t : ℝ) * j) ^ t /
            (((t : ℝ) * j) * (n : ℝ) ^ (t - 1)) ≤
          (16 : ℝ) ^ t * (C : ℝ) ^ t / (((t : ℝ) * j) * (n : ℝ) ^ (t - 1)) +
            (16 : ℝ) ^ t * ((t : ℝ) * j) ^ (t - 1) / (n : ℝ) ^ (t - 1) := by
        calc (8 : ℝ) ^ t * ((C : ℝ) + (t : ℝ) * j) ^ t / (((t : ℝ) * j) * (n : ℝ) ^ (t - 1))
            ≤ (8 : ℝ) ^ t * ((2 : ℝ) ^ t * ((C : ℝ) ^ t + ((t : ℝ) * j) ^ t)) /
                (((t : ℝ) * j) * (n : ℝ) ^ (t - 1)) := by gcongr
          _ = (16 : ℝ) ^ t * (C : ℝ) ^ t / (((t : ℝ) * j) * (n : ℝ) ^ (t - 1)) +
                (16 : ℝ) ^ t * ((t : ℝ) * j) ^ t / (((t : ℝ) * j) * (n : ℝ) ^ (t - 1)) := by
              rw [← mul_assoc, h82, mul_add, add_div]
          _ = (16 : ℝ) ^ t * (C : ℝ) ^ t / (((t : ℝ) * j) * (n : ℝ) ^ (t - 1)) +
                (16 : ℝ) ^ t * ((t : ℝ) * j) ^ (t - 1) / (n : ℝ) ^ (t - 1) := by
              congr 1
              rw [hpow_split ((t : ℝ) * j)]
              field_simp
      exact mul_le_mul_of_nonneg_left hsub (by positivity)
    have ht1_term :
        ((k : ℝ) / n) * ((16 : ℝ) ^ t * (C : ℝ) ^ t / (((t : ℝ) * j) * (n : ℝ) ^ (t - 1))) ≤
          1 / 256 := by
      have hkn_le : (k : ℝ) / n ≤ 1 / (128 * t) := by
        rw [div_le_div_iff₀ hnR (by positivity)]
        nlinarith
      have hct_le : (16 : ℝ) ^ t * (C : ℝ) ^ t / (((t : ℝ) * j) * (n : ℝ) ^ (t - 1)) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3tj : (3 : ℝ) ≤ (t : ℝ) * j := by nlinarith
        have hposn : (0 : ℝ) ≤ (n : ℝ) ^ (t - 1) := by positivity
        have hmul3 : (16 : ℝ) ^ t * (C : ℝ) ^ t * 3 ≤ ((t : ℝ) * j) * (n : ℝ) ^ (t - 1) := by
          calc (16 : ℝ) ^ t * (C : ℝ) ^ t * 3 ≤ (n : ℝ) ^ (t - 1) * 3 := by nlinarith
            _ = 3 * (n : ℝ) ^ (t - 1) := by ring
            _ ≤ ((t : ℝ) * j) * (n : ℝ) ^ (t - 1) := mul_le_mul_of_nonneg_right h3tj hposn
        linarith
      calc ((k : ℝ) / n) * ((16 : ℝ) ^ t * (C : ℝ) ^ t / (((t : ℝ) * j) * (n : ℝ) ^ (t - 1)))
          ≤ (1 / (128 * (t : ℝ))) * (1 / 3) := by gcongr
        _ ≤ (1 / (128 * 3)) * (1 / 3) := by gcongr
        _ ≤ 1 / 256 := by norm_num
    have hkn_t : (16 : ℝ) * t * k ≤ n / 8 := by linarith
    have ht2_term :
        ((k : ℝ) / n) * ((16 : ℝ) ^ t * ((t : ℝ) * j) ^ (t - 1) / (n : ℝ) ^ (t - 1)) ≤
          1 / 256 := by
      have htj_le : (t : ℝ) * j ≤ (t : ℝ) * k := by gcongr
      have hratio : (16 : ℝ) * ((t : ℝ) * k) / n ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hnR (by norm_num)]
        linarith
      have hpow_ratio : ((16 : ℝ) * ((t : ℝ) * k) / n) ^ t ≤ (1 / 8 : ℝ) ^ 3 := by
        calc ((16 : ℝ) * ((t : ℝ) * k) / n) ^ t
            ≤ (1 / 8 : ℝ) ^ t := pow_le_pow_left₀ (by positivity) hratio t
          _ ≤ (1 / 8 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) ht
      have hrew : ((k : ℝ) / n) * ((16 : ℝ) ^ t * ((t : ℝ) * k) ^ (t - 1) / (n : ℝ) ^ (t - 1)) =
          ((16 : ℝ) * ((t : ℝ) * k) / n) ^ t / t := by
        simp only [div_pow, mul_pow, hpow_split (n : ℝ), hpow_split (t : ℝ), hpow_split (k : ℝ)]
        field_simp
      calc ((k : ℝ) / n) * ((16 : ℝ) ^ t * ((t : ℝ) * j) ^ (t - 1) / (n : ℝ) ^ (t - 1))
          ≤ ((k : ℝ) / n) * ((16 : ℝ) ^ t * ((t : ℝ) * k) ^ (t - 1) / (n : ℝ) ^ (t - 1)) := by
            gcongr
        _ = ((16 : ℝ) * ((t : ℝ) * k) / n) ^ t / t := hrew
        _ ≤ (1 / 8 : ℝ) ^ 3 / 3 := by gcongr
        _ ≤ 1 / 256 := by norm_num
    rw [hsimp]
    refine hbound1.trans ?_
    rw [mul_add]
    linarith
  calc qCoefH n t k j * (2 * (2 * (C : ℝ) / ((t * j : ℕ) : ℝ) + 1)) ^ (t * j)
      ≤ ((k : ℝ) * (2 : ℝ) ^ t * ((t : ℝ) * j) ^ (t - 1) / (n : ℝ) ^ t) ^ j *
          ((4 : ℝ) ^ t * ((C : ℝ) + (t : ℝ) * j) ^ t / ((t : ℝ) * j) ^ t) ^ j := by gcongr
    _ = base ^ j := by rw [← mul_pow]
    _ ≤ (1 / 128 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hbase_le j

/-- Geometric sum bound `∑_{i < N} (1/128)^(i+1) ≤ 1/64`. -/
theorem sum_pow_one_div_128_le (N : ℕ) :
    ∑ i ∈ range N, (1 / 128 : ℝ) ^ (i + 1) ≤ 1 / 64 := by
  have hle : ∀ i, (1 / 128 : ℝ) ^ (i + 1) ≤ (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ i := by
    intro i
    rw [pow_succ']
    gcongr
    norm_num
  calc ∑ i ∈ range N, (1 / 128 : ℝ) ^ (i + 1)
      ≤ ∑ i ∈ range N, (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => hle i
    _ = (1 / 128 : ℝ) * ∑ i ∈ range N, (1 / 2 : ℝ) ^ i := by rw [← Finset.mul_sum]
    _ ≤ (1 / 128 : ℝ) * 2 := by gcongr; exact sum_geometric_two_le N
    _ = 1 / 64 := by norm_num

/-- **Hypermatching Level Series Bound.** For `3 ≤ t`, `128 * t * k ≤ n`, and
`(16 * C)^t ≤ n^(t - 1)`, the weighted KKL series sums to at most `1 / 64`. -/
theorem level_series_le_hyper (n t k C : ℕ) (ht : 3 ≤ t) (hk : 128 * t * k ≤ n)
    (hC : (16 * C) ^ t ≤ n ^ (t - 1)) :
    ∑ i ∈ range k,
        qCoefH n t k (i + 1) * (2 * (2 * (C : ℝ) / ((t * (i + 1) : ℕ) : ℝ) + 1)) ^ (t * (i + 1)) ≤
      1 / 64 := by
  calc ∑ i ∈ range k,
        qCoefH n t k (i + 1) * (2 * (2 * (C : ℝ) / ((t * (i + 1) : ℕ) : ℝ) + 1)) ^ (t * (i + 1))
      ≤ ∑ i ∈ range k, (1 / 128 : ℝ) ^ (i + 1) :=
        Finset.sum_le_sum fun i hi =>
          level_term_le_hyper n t k (i + 1) C ht (by omega)
            (by have := Finset.mem_range.mp hi; omega) hk hC
    _ ≤ 1 / 64 := sum_pow_one_div_128_le k

/-- **Big-Fiber Bound for `BHH_t` (`t ≥ 3`).** If `A ⊆ {0,1}^n` has density `≥ 2^{-C}`,
`3 ≤ t`, `128 * t * k ≤ n`, and `(16 * C)^t ≤ n^(t - 1)`, then
`∑_σ oddSum A (M_σ.parity) ≤ |LayoutH| * |A|^2 / 64`. -/
theorem big_fiber_oddSum_le_hyper {n t k C : ℕ} (ht : 3 ≤ t) (hk : 128 * t * k ≤ n)
    (hC : (16 * C) ^ t ≤ n ^ (t - 1)) (A : Finset (Fin n → Bool))
    (hdens : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * A.card) :
    ∑ σ : LayoutH n t k, oddSum A (layoutHyperMatching σ).parity ≤
      (Fintype.card (LayoutH n t k) : ℝ) * (A.card : ℝ) ^ 2 / 64 := by
  have htk : t * k ≤ n := by nlinarith
  set NL := (Fintype.card (LayoutH n t k) : ℝ) with hNL
  have hNL0 : 0 ≤ NL := Nat.cast_nonneg _
  set h : ℕ → ℝ := fun j =>
    if j % 2 = 1 then NL * levelWeight A (t * j) / (n.choose (t * j) : ℝ) else 0 with hh
  have hper : ∀ v : Fin k → Bool,
      ∑ σ : LayoutH n t k,
        (if wt v % 2 = 1 then (∑ x ∈ A, chi v ((layoutHyperMatching σ).parity x)) ^ 2 else 0) =
      h (wt v) := by
    intro v
    simp only [hh]
    split_ifs with hodd
    · have hsym := matching_symmetry_average_hyper htk A v
      have hpos : (0 : ℝ) < (n.choose (t * wt v) : ℝ) := by
        have := wt_le_card v
        rw [Fintype.card_fin] at this
        exact_mod_cast Nat.choose_pos (by nlinarith)
      rw [eq_div_iff hpos.ne']
      exact hsym
    · simp
  have hswap :
      ∑ σ : LayoutH n t k, oddSum A (layoutHyperMatching σ).parity =
        ∑ v : Fin k → Bool, h (wt v) := by
    unfold oddSum
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => hper v
  rw [hswap, sum_wt_fiber, Finset.sum_range_succ']
  have h0 : h 0 = 0 := by simp [hh]
  rw [h0, mul_zero, add_zero]
  have hlev : ∀ i ∈ range k,
      (k.choose (i + 1) : ℝ) * h (i + 1) ≤
        NL * (A.card : ℝ) ^ 2 *
          (qCoefH n t k (i + 1) *
            (2 * (2 * (C : ℝ) / ((t * (i + 1) : ℕ) : ℝ) + 1)) ^ (t * (i + 1))) := by
    intro i hi
    have hik : i + 1 ≤ k := by have := Finset.mem_range.mp hi; omega
    have hpos : (0 : ℝ) < (n.choose (t * (i + 1)) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by nlinarith)
    have hkkl := kkl_level_k_bound A (t * (i + 1)) C (by nlinarith) hdens
    simp only [hh]
    split_ifs
    · unfold qCoefH
      have hc : (0 : ℝ) ≤ NL * (k.choose (i + 1) : ℝ) := by positivity
      calc (k.choose (i + 1) : ℝ) * (NL * levelWeight A (t * (i + 1)) / (n.choose (t * (i + 1)) : ℝ))
          = (NL * (k.choose (i + 1) : ℝ)) * levelWeight A (t * (i + 1)) /
              (n.choose (t * (i + 1)) : ℝ) := by ring
        _ ≤ (NL * (k.choose (i + 1) : ℝ)) * ((A.card : ℝ) ^ 2 *
              (2 * (2 * (C : ℝ) / ((t * (i + 1) : ℕ) : ℝ) + 1)) ^ (t * (i + 1))) /
              (n.choose (t * (i + 1)) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkkl hc) hpos.le
        _ = NL * (A.card : ℝ) ^ 2 * ((k.choose (i + 1) : ℝ) / (n.choose (t * (i + 1)) : ℝ) *
              (2 * (2 * (C : ℝ) / ((t * (i + 1) : ℕ) : ℝ) + 1)) ^ (t * (i + 1))) := by ring
    · rw [mul_zero]
      unfold qCoefH
      positivity
  calc ∑ i ∈ range k, (k.choose (i + 1) : ℝ) * h (i + 1)
      ≤ ∑ i ∈ range k, NL * (A.card : ℝ) ^ 2 *
          (qCoefH n t k (i + 1) *
            (2 * (2 * (C : ℝ) / ((t * (i + 1) : ℕ) : ℝ) + 1)) ^ (t * (i + 1))) :=
        Finset.sum_le_sum hlev
    _ = NL * (A.card : ℝ) ^ 2 * ∑ i ∈ range k,
          qCoefH n t k (i + 1) *
            (2 * (2 * (C : ℝ) / ((t * (i + 1) : ℕ) : ℝ) + 1)) ^ (t * (i + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ NL * (A.card : ℝ) ^ 2 * (1 / 64) := by
        gcongr
        exact level_series_le_hyper n t k C ht hk hC
    _ = NL * (A.card : ℝ) ^ 2 / 64 := by ring

/-- Total correct answers of a deterministic one-way protocol `P` on the `BHH_t` hard distribution. -/
noncomputable def distSuccessH {n t k c : ℕ}
    (P : OneWayDetProtocol (Fin n → Bool) (BHHInput n t k) c) : ℝ :=
  ∑ σ : LayoutH n t k, ∑ x, ∑ b : Bool,
    if P.bob (P.alice x) (hardBHHInput σ x b) = b then (1 : ℝ) else 0

/-- Per-message bound for `BHH_t`: at most `(9/8) |Layouts| |A_ℓ| + (7/8) |Layouts| 2^n / 2^C`. -/
theorem msg_success_le_hyper {n t k c C : ℕ} (ht : 3 ≤ t) (hk : 128 * t * k ≤ n)
    (hC : (16 * C) ^ t ≤ n ^ (t - 1))
    (P : OneWayDetProtocol (Fin n → Bool) (BHHInput n t k) c) (ℓ : Fin (2 ^ c)) :
    ∑ σ : LayoutH n t k, ∑ x ∈ univ.filter (fun x => P.alice x = ℓ), ∑ b : Bool,
        (if P.bob ℓ (hardBHHInput σ x b) = b then (1 : ℝ) else 0) ≤
      (9 / 8) * (Fintype.card (LayoutH n t k) : ℝ) *
          ((univ.filter (fun x => P.alice x = ℓ)).card : ℝ) +
        (7 / 8) * (Fintype.card (LayoutH n t k) : ℝ) * ((2 : ℝ) ^ n / (2 : ℝ) ^ C) := by
  set A : Finset (Fin n → Bool) := univ.filter (fun x => P.alice x = ℓ)
  set NL := (Fintype.card (LayoutH n t k) : ℝ) with hNL
  have hNL0 : 0 ≤ NL := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hcount : ∀ σ : LayoutH n t k, ∑ x ∈ A, ∑ b : Bool,
      (if P.bob ℓ (hardBHHInput σ x b) = b then (1 : ℝ) else 0) =
      ∑ x ∈ A, ∑ b : Bool, (if (fun w => P.bob ℓ ⟨layoutHyperMatching σ, w⟩)
        (xorConst ((layoutHyperMatching σ).parity x) b) = b then (1 : ℝ) else 0) :=
    fun _ => rfl
  have h2C : (0 : ℝ) < (2 : ℝ) ^ C := by positivity
  by_cases hbig : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * A.card
  · have hodd := big_fiber_oddSum_le_hyper (k := k) ht hk hC A hbig
    calc ∑ σ : LayoutH n t k, ∑ x ∈ A, ∑ b : Bool,
          (if P.bob ℓ (hardBHHInput σ x b) = b then (1 : ℝ) else 0)
        ≤ ∑ σ : LayoutH n t k,
            ((A.card : ℝ) + Real.sqrt (oddSum A (layoutHyperMatching σ).parity)) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [hcount σ]
          exact fiber_success_le A (layoutHyperMatching σ).parity
            (fun w => P.bob ℓ ⟨layoutHyperMatching σ, w⟩)
      _ = NL * A.card + ∑ σ : LayoutH n t k, Real.sqrt (oddSum A (layoutHyperMatching σ).parity) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ NL * A.card + Real.sqrt (NL * ∑ σ : LayoutH n t k, oddSum A (layoutHyperMatching σ).parity) := by
          gcongr
          have := sum_sqrt_le (univ : Finset (LayoutH n t k))
            (fun σ => oddSum A (layoutHyperMatching σ).parity) (fun σ => oddSum_nonneg _ _)
          rw [Finset.card_univ] at this
          exact this
      _ ≤ NL * A.card + NL * A.card / 8 := by
          gcongr
          rw [Real.sqrt_le_left (by positivity)]
          calc NL * ∑ σ : LayoutH n t k, oddSum A (layoutHyperMatching σ).parity
              ≤ NL * (NL * (A.card : ℝ) ^ 2 / 64) := mul_le_mul_of_nonneg_left hodd hNL0
            _ = (NL * A.card / 8) ^ 2 := by ring
      _ ≤ (9 / 8) * NL * A.card + (7 / 8) * NL * ((2 : ℝ) ^ n / (2 : ℝ) ^ C) := by
          have : 0 ≤ (7 / 8) * NL * ((2 : ℝ) ^ n / (2 : ℝ) ^ C) := by positivity
          linarith
  · push Not at hbig
    have hsmall : (A.card : ℝ) ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ C := by
      rw [le_div_iff₀ h2C]
      linarith
    calc ∑ σ : LayoutH n t k, ∑ x ∈ A, ∑ b : Bool,
          (if P.bob ℓ (hardBHHInput σ x b) = b then (1 : ℝ) else 0)
        ≤ ∑ _σ : LayoutH n t k, 2 * (A.card : ℝ) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [hcount σ]
          exact fiber_success_le_two A (layoutHyperMatching σ).parity
            (fun w => P.bob ℓ ⟨layoutHyperMatching σ, w⟩)
      _ = NL * (2 * A.card) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ (9 / 8) * NL * A.card + (7 / 8) * NL * ((2 : ℝ) ^ n / (2 : ℝ) ^ C) := by
          nlinarith [mul_le_mul_of_nonneg_left hsmall hNL0]

/-- Distributional bound for deterministic `c`-bit protocols on `BHH_t`: at most a `79 / 128`
fraction of hard instances are answered correctly when `(16 * (c + 3))^t ≤ n^(t - 1)`. -/
theorem det_distributional_bound_hyper {n t k c : ℕ} (ht : 3 ≤ t) (hk : 128 * t * k ≤ n)
    (hC : (16 * (c + 3)) ^ t ≤ n ^ (t - 1))
    (P : OneWayDetProtocol (Fin n → Bool) (BHHInput n t k) c) :
    distSuccessH P ≤ (79 / 64) * (Fintype.card (LayoutH n t k) : ℝ) * (2 : ℝ) ^ n := by
  set NL := (Fintype.card (LayoutH n t k) : ℝ) with hNL
  have hNL0 : 0 ≤ NL := Nat.cast_nonneg _
  have hfib : distSuccessH P =
      ∑ ℓ : Fin (2 ^ c), ∑ σ : LayoutH n t k,
        ∑ x ∈ univ.filter (fun x => P.alice x = ℓ), ∑ b : Bool,
          (if P.bob ℓ (hardBHHInput σ x b) = b then (1 : ℝ) else 0) := by
    unfold distSuccessH
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_fiberwise univ P.alice (fun x => ∑ b : Bool,
      (if P.bob (P.alice x) (hardBHHInput σ x b) = b then (1 : ℝ) else 0))]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : P.alice x = ℓ := (Finset.mem_filter.mp hx).2
    rw [hx']
  have hcard :
      ∑ ℓ : Fin (2 ^ c), ((univ.filter (fun x : Fin n → Bool => P.alice x = ℓ)).card : ℝ) =
        (2 : ℝ) ^ n := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n → Bool)))
      (t := (univ : Finset (Fin (2 ^ c)))) (f := P.alice) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this.symm
  rw [hfib]
  calc ∑ ℓ : Fin (2 ^ c), ∑ σ : LayoutH n t k,
        ∑ x ∈ univ.filter (fun x => P.alice x = ℓ), ∑ b : Bool,
          (if P.bob ℓ (hardBHHInput σ x b) = b then (1 : ℝ) else 0)
      ≤ ∑ ℓ : Fin (2 ^ c),
          ((9 / 8) * NL * ((univ.filter (fun x => P.alice x = ℓ)).card : ℝ) +
            (7 / 8) * NL * ((2 : ℝ) ^ n / (2 : ℝ) ^ (c + 3))) :=
        Finset.sum_le_sum fun ℓ _ => msg_success_le_hyper ht hk hC P ℓ
    _ = (9 / 8) * NL * (2 : ℝ) ^ n +
          (2 : ℝ) ^ c * ((7 / 8) * NL * ((2 : ℝ) ^ n / (2 : ℝ) ^ (c + 3))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ = (79 / 64) * NL * (2 : ℝ) ^ n := by
        rw [pow_add]
        field_simp
        ring

/-- Yao's principle for `BHH_t`: any public-coin protocol with worst-case error `≤ 1/3`
achieves expected correctness at least `2/3` (`4/3` before dividing by `2`) on `hardBHHInput`. -/
theorem rand_distributional_ge_hyper {n t k c : ℕ}
    (P : OneWayRandProtocol (Fin n → Bool) (BHHInput n t k) c)
    (hP : P.SolvesWithError BHHPromise (1 / 3)) :
    (4 / 3) * (Fintype.card (LayoutH n t k) : ℝ) * (2 : ℝ) ^ n ≤
      ∑ r, P.μ r * distSuccessH
        (⟨P.alice r, P.bob r⟩ : OneWayDetProtocol (Fin n → Bool) (BHHInput n t k) c) := by
  have hsum : ∑ r, P.μ r * distSuccessH
        (⟨P.alice r, P.bob r⟩ : OneWayDetProtocol (Fin n → Bool) (BHHInput n t k) c) =
      ∑ σ : LayoutH n t k, ∑ x, ∑ b : Bool, P.successProb x (hardBHHInput σ x b) b := by
    unfold distSuccessH OneWayRandProtocol.successProb
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [hsum]
  calc (4 / 3) * (Fintype.card (LayoutH n t k) : ℝ) * (2 : ℝ) ^ n
      = ∑ _σ : LayoutH n t k, ∑ _x : Fin n → Bool, ∑ _b : Bool, (1 - 1 / 3 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ σ : LayoutH n t k, ∑ x, ∑ b : Bool, P.successProb x (hardBHHInput σ x b) b := by
        refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum fun b _ => ?_
        exact hP x (hardBHHInput σ x b) b (hardBHHInput_promise σ x b)

/-- **Verbin–Yu (`VY '11`) `BHH_t` One-Way Lower Bound (`doi:10.1137/1.9781611973082.2`):**
If `t ≥ 3`, `128 * t * k ≤ n`, and a `c`-bit public-coin one-way protocol solves `BHH_t` with
worst-case error at most `1 / 3`, then `n ^ (t - 1) < (16 * (c + 3)) ^ t`, establishing
`R^{1}_{1/3}(BHH_t) = Ω(n^{1 - 1/t})`. -/
theorem vy11_bhh_classical_one_way_lb (n t k c : ℕ) (ht : 3 ≤ t) (hk : 128 * t * k ≤ n)
    (hcost : HasRandOneWayCost (BHHPromise (n := n) (t := t) (k := k)) c (1 / 3)) :
    n ^ (t - 1) < (16 * (c + 3)) ^ t := by
  obtain ⟨P, hP⟩ := hcost
  by_contra hcon
  push Not at hcon
  have htk : t * k ≤ n := by nlinarith
  have hNLpos : (0 : ℝ) < (Fintype.card (LayoutH n t k) : ℝ) := by
    have : Nonempty (LayoutH n t k) := ⟨Fintype.equivOfCardEq (by rw [card_HVH htk, Fintype.card_fin])⟩
    exact_mod_cast Fintype.card_pos
  have hlow := rand_distributional_ge_hyper P hP
  have hup : ∑ r, P.μ r * distSuccessH
        (⟨P.alice r, P.bob r⟩ : OneWayDetProtocol (Fin n → Bool) (BHHInput n t k) c) ≤
      (79 / 64) * (Fintype.card (LayoutH n t k) : ℝ) * (2 : ℝ) ^ n := by
    calc ∑ r, P.μ r * distSuccessH
          (⟨P.alice r, P.bob r⟩ : OneWayDetProtocol (Fin n → Bool) (BHHInput n t k) c)
        ≤ ∑ r, P.μ r * ((79 / 64) * (Fintype.card (LayoutH n t k) : ℝ) * (2 : ℝ) ^ n) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
            (det_distributional_bound_hyper ht hk hcon _) (P.μ_nonneg r)
      _ = (79 / 64) * (Fintype.card (LayoutH n t k) : ℝ) * (2 : ℝ) ^ n := by
          rw [← Finset.sum_mul, P.μ_sum, one_mul]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  nlinarith [mul_pos hNLpos h2n]

/-- Real-exponent form of `vy11_bhh_classical_one_way_lb`:
`((n : ℝ) ^ (t - 1)) / 16^t < ((c : ℝ) + 3)^t`, giving `c + 3 > (1 / 16) * n^{1 - 1/t}`. -/
theorem vy11_bhh_one_way_omega (n t k c : ℕ) (ht : 3 ≤ t) (hk : 128 * t * k ≤ n)
    (hcost : HasRandOneWayCost (BHHPromise (n := n) (t := t) (k := k)) c (1 / 3)) :
    (n : ℝ) ^ (t - 1) / (16 : ℝ) ^ t < ((c : ℝ) + 3) ^ t := by
  have h : (n : ℝ) ^ (t - 1) < ((16 : ℝ) * ((c : ℝ) + 3)) ^ t := by
    exact_mod_cast vy11_bhh_classical_one_way_lb n t k c ht hk hcost
  rw [mul_pow] at h
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-! ## Section 4: Single-Pass Streaming Simulation and `Gap-Cycle-Counting` (`VY '11`) -/

/-- A deterministic single-pass streaming algorithm over stream items `Item` using `S` bits of
internal memory (`Fin (2 ^ S)`). -/
structure OnePassStreamAlgo (Item Out : Type) (S : ℕ) where
  -- Initial `S`-bit state.
  init : Fin (2 ^ S)
  -- State update on one arriving item.
  step : Fin (2 ^ S) → Item → Fin (2 ^ S)
  -- Output computed from the final `S`-bit state.
  decode : Fin (2 ^ S) → Out

/-- Run a single-pass deterministic streaming algorithm from state `q` over item list `σ`. -/
def OnePassStreamAlgo.runFrom {Item Out : Type} {S : ℕ} (A : OnePassStreamAlgo Item Out S)
    (q : Fin (2 ^ S)) (σ : List Item) : Fin (2 ^ S) :=
  σ.foldl A.step q

/-- Output of a deterministic single-pass streaming algorithm on stream `σ`. -/
def OnePassStreamAlgo.eval {Item Out : Type} {S : ℕ} (A : OnePassStreamAlgo Item Out S)
    (σ : List Item) : Out :=
  A.decode (A.runFrom A.init σ)

/-- Running a single-pass streaming algorithm on a concatenated stream composes transitions. -/
theorem OnePassStreamAlgo.runFrom_append {Item Out : Type} {S : ℕ}
    (A : OnePassStreamAlgo Item Out S) (q : Fin (2 ^ S)) (σ₁ σ₂ : List Item) :
    A.runFrom q (σ₁ ++ σ₂) = A.runFrom (A.runFrom q σ₁) σ₂ := by
  simp [OnePassStreamAlgo.runFrom, List.foldl_append]

/-- Public-coin randomized single-pass `S`-bit streaming algorithm over a finite seed distribution. -/
structure RandOnePassStreamAlgo (Item Out : Type) (S : ℕ) where
  -- Number of public random seeds.
  seeds : ℕ
  -- Seed probability weights.
  μ : Fin seeds → ℝ
  -- Nonnegativity of seed weights.
  μ_nonneg : ∀ r, 0 ≤ μ r
  -- Total seed probability equals `1`.
  μ_sum : ∑ r, μ r = 1
  -- Deterministic `S`-bit streaming algorithm for each seed `r`.
  algo : Fin seeds → OnePassStreamAlgo Item Out S

/-- Success probability of `A` on stream `σ` with target output `ans`. -/
noncomputable def RandOnePassStreamAlgo.successProb {Item Out : Type} [DecidableEq Out]
    {S : ℕ} (A : RandOnePassStreamAlgo Item Out S) (σ : List Item) (ans : Out) : ℝ :=
  ∑ r, if (A.algo r).eval σ = ans then A.μ r else 0

/-- `A` solves a two-party concatenated stream promise `R : X → Y → Out → Prop` with error
at most `ε`. -/
def RandOnePassStreamAlgo.SolvesTwoParty {X Y Item Out : Type} [DecidableEq Out] {S : ℕ}
    (A : RandOnePassStreamAlgo Item Out S) (streamA : X → List Item)
    (streamB : Y → List Item) (R : X → Y → Out → Prop) (ε : ℝ) : Prop :=
  ∀ x y out, R x y out → 1 - ε ≤ A.successProb (streamA x ++ streamB y) out

/-- **Single-Pass Streaming to One-Way Communication Reduction.** Any `S`-bit public-coin
single-pass streaming algorithm solving a two-party concatenated stream `streamA x ++ streamB y`
for a Boolean promise `R` with error `≤ ε` yields an `S`-bit public-coin one-way protocol
solving `R` with the same error `ε`. -/
theorem onePassStream_to_oneWayRand {X Y Item : Type} {S : ℕ}
    (A : RandOnePassStreamAlgo Item Bool S) (streamA : X → List Item)
    (streamB : Y → List Item) (R : X → Y → Bool → Prop) {ε : ℝ}
    (hA : A.SolvesTwoParty streamA streamB R ε) :
    HasRandOneWayCost R S ε := by
  refine ⟨⟨A.seeds, A.μ, A.μ_nonneg, A.μ_sum,
    fun r x => (A.algo r).runFrom (A.algo r).init (streamA x),
    fun r msg y => (A.algo r).decode ((A.algo r).runFrom msg (streamB y))⟩, ?_⟩
  intro x y b hxy
  have hprob := hA x y b hxy
  refine le_trans hprob (le_of_eq ?_)
  unfold RandOnePassStreamAlgo.successProb OneWayRandProtocol.successProb
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only
  rw [OnePassStreamAlgo.eval, OnePassStreamAlgo.runFrom_append]
  split_ifs <;> ring

/-- Vertex set `Fin n × Bool × Bool` for the `VY '11` `Gap-Cycle-Counting` reduction:
`(i, side, track)` has bipartite side `side : Bool` (`false` = left, `true` = right) and two
parallel tracks `track : Bool`. -/
abbrev GCCVert (n : ℕ) := Fin n × Bool × Bool

/-- Directed edge-matching step induced by Alice's input `x : Fin n → Bool` on `GCCVert n`
(transition from `side = false` to `side = true` preserving `i` and flipping track iff `x i`). -/
def gccAliceStep {n : ℕ} (x : Fin n → Bool) (i : Fin n) (tr : Bool) : GCCVert n :=
  (i, true, xor tr (x i))

/-- Directed cycle-chaining step induced by Bob's `BHH_t` input `y : BHHInput n t k`:
inside hyperedge `j` at slot `r : Fin t`, moves from `(M.vert j r, true, tr)` to
`(M.vert j r', false, tr')`, flipping the track on the closing step `r = t - 1` iff `y.w j`. -/
def gccBobStep {n t k : ℕ} (ht : 0 < t) (y : BHHInput n t k) (j : Fin k) (r : Fin t)
    (tr : Bool) : GCCVert n :=
  let r' : Fin t := ⟨(r.1 + 1) % t, Nat.mod_lt _ ht⟩
  let flip : Bool := if r.1 + 1 = t then y.w j else false
  (y.M.vert j r', false, xor tr flip)

/-- One full two-edge round-trip inside hyperedge `j` starting at `(M.vert j r, false, tr)`:
first Alice's bipartite step (`false → true`), then Bob's hyperedge step (`true → false`). -/
def gccRoundStep {n t k : ℕ} (ht : 0 < t) (x : Fin n → Bool) (y : BHHInput n t k)
    (j : Fin k) (r : Fin t) (tr : Bool) : Fin t × Bool :=
  let r' : Fin t := ⟨(r.1 + 1) % t, Nat.mod_lt _ ht⟩
  let tr1 : Bool := xor tr (x (y.M.vert j r))
  let flip : Bool := if r.1 + 1 = t then y.w j else false
  (r', xor tr1 flip)

/-- Iterating `gccRoundStep` `m` times from `(r₀, tr₀)`. -/
def gccIter {n t k : ℕ} (ht : 0 < t) (x : Fin n → Bool) (y : BHHInput n t k)
    (j : Fin k) : ℕ → Fin t × Bool → Fin t × Bool
  | 0, st => st
  | m + 1, st => gccIter ht x y j m (gccRoundStep ht x y j st.1 st.2)

private theorem gccIter_succ_right {n t k : ℕ} (ht : 0 < t) (x : Fin n → Bool)
    (y : BHHInput n t k) (j : Fin k) (m : ℕ) (st : Fin t × Bool) :
    gccIter ht x y j (m + 1) st =
      gccRoundStep ht x y j (gccIter ht x y j m st).1 (gccIter ht x y j m st).2 := by
  induction m generalizing st with
  | zero => rfl
  | succ m ih => exact ih (gccRoundStep ht x y j st.1 st.2)

private theorem gccIter_add {n t k : ℕ} (ht : 0 < t) (x : Fin n → Bool)
    (y : BHHInput n t k) (j : Fin k) (a b : ℕ) (st : Fin t × Bool) :
    gccIter ht x y j (a + b) st = gccIter ht x y j b (gccIter ht x y j a st) := by
  induction a generalizing st with
  | zero => simp [gccIter]
  | succ a ih =>
      rw [Nat.succ_add]
      exact ih (gccRoundStep ht x y j st.1 st.2)

private theorem gccIter_coord {n t k : ℕ} (ht : 0 < t) (x : Fin n → Bool)
    (y : BHHInput n t k) (j : Fin k) :
    ∀ (m : ℕ) (r : Fin t) (tr : Bool),
      (gccIter ht x y j m (r, tr)).1 = ⟨(r.1 + m) % t, Nat.mod_lt _ ht⟩
  | 0, r, _ => by
      simp only [gccIter, Nat.add_zero]
      exact Fin.ext (Nat.mod_eq_of_lt r.isLt).symm
  | m + 1, r, tr => by
      simp only [gccIter, gccRoundStep]
      rw [gccIter_coord ht x y j m]
      ext
      simp only [Nat.mod_add_mod]
      congr 1; omega

private theorem gccIter_prefix_track {n t k : ℕ} (ht : 0 < t) (x : Fin n → Bool)
    (y : BHHInput n t k) (j : Fin k) :
    ∀ (m : ℕ), m < t → ∀ (tr : Bool),
      (gccIter ht x y j m (⟨0, ht⟩, tr)).2 =
        xor tr (((List.finRange t).take m).foldl
          (fun acc r => xor acc (x (y.M.vert j r))) false)
  | 0, _, tr => by simp [gccIter]
  | m + 1, hm, tr => by
      have hmt : m < t := by omega
      have hne : m + 1 ≠ t := by omega
      have htake : (List.finRange t).take (m + 1) =
          (List.finRange t).take m ++ [⟨m, hmt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [List.getElem_finRange]
      rw [gccIter_succ_right ht x y j m (⟨0, ht⟩, tr)]
      have hc : (gccIter ht x y j m (⟨0, ht⟩, tr)).1 = ⟨m, hmt⟩ := by
        rw [gccIter_coord ht x y j m ⟨0, ht⟩ tr]
        ext; simp [Nat.mod_eq_of_lt hmt]
      simp only [gccRoundStep, hc, hne, ↓reduceIte]
      have ih_m := gccIter_prefix_track ht x y j m hmt tr
      rw [ih_m, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [Bool.xor_false, Bool.xor_assoc]

private theorem gccIter_t_track {n t k : ℕ} (ht : 0 < t) (x : Fin n → Bool)
    (y : BHHInput n t k) (j : Fin k) (tr : Bool) :
    gccIter ht x y j t (⟨0, ht⟩, tr) = (⟨0, ht⟩, xor tr (xor (y.M.parity x j) (y.w j))) := by
  have hm1 : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have hmt : t - 1 < t := by omega
  have hlast := gccIter_succ_right ht x y j (t - 1) (⟨0, ht⟩, tr)
  rw [hm1] at hlast
  rw [hlast]
  have hc : (gccIter ht x y j (t - 1) (⟨0, ht⟩, tr)).1 = ⟨t - 1, hmt⟩ := by
    rw [gccIter_coord]
    ext; simp [Nat.mod_eq_of_lt hmt]
  have htrack := gccIter_prefix_track ht x y j (t - 1) hmt tr
  have hfull : (List.finRange t).take (t - 1) ++ [⟨t - 1, hmt⟩] = List.finRange t := by
    have htake := List.take_succ_eq_append_getElem (l := List.finRange t) (i := t - 1)
      (by simp; omega)
    have htk : (List.finRange t).take t = List.finRange t := List.take_of_length_le (by simp)
    rw [hm1, htk] at htake
    simpa [List.getElem_finRange] using htake.symm
  ext
  · simp [gccRoundStep, hc, hm1]
  · simp only [gccRoundStep, hc, hm1, ↓reduceIte, htrack]
    have hx : xor (xor tr (((List.finRange t).take (t - 1)).foldl
        (fun acc r => xor acc (x (y.M.vert j r))) false)) (x (y.M.vert j ⟨t - 1, hmt⟩)) =
        xor tr (y.M.parity x j) := by
      conv_rhs =>
        unfold Hypermatching.parity foldXor
        rw [← hfull, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [Bool.xor_assoc]
    rw [hx, Bool.xor_assoc]

/-- **Cycle-Length Dichotomy of `VY '11` `Gap-Cycle-Counting`.**
After `t` bipartite round-trips (`2t` graph edges) along hyperedge `j`, starting at track `tr`:
- if `BHHPromise x y false` (`b = false`), the walk returns to the **same** track `(0, tr)` (two
  disjoint `2t`-cycles per hyperedge, `2k` cycles total);
- if `BHHPromise x y true` (`b = true`), the walk moves to the **opposite** track `(0, !tr)` and
  closes only after `2t` round-trips (`4t`-cycle per hyperedge, `k` cycles total). -/
theorem vy11_gcc_cycle_dichotomy {n t k : ℕ} (ht : 0 < t) (x : Fin n → Bool)
    (y : BHHInput n t k) (j : Fin k) (tr : Bool) :
    (BHHPromise x y false → gccIter ht x y j t (⟨0, ht⟩, tr) = (⟨0, ht⟩, tr)) ∧
    (BHHPromise x y true →
      gccIter ht x y j t (⟨0, ht⟩, tr) = (⟨0, ht⟩, !tr) ∧
      gccIter ht x y j (2 * t) (⟨0, ht⟩, tr) = (⟨0, ht⟩, tr)) := by
  constructor
  · intro h0
    rw [gccIter_t_track ht x y j tr, h0 j]
    simp
  · intro h1
    have hstep1 : gccIter ht x y j t (⟨0, ht⟩, tr) = (⟨0, ht⟩, !tr) := by
      rw [gccIter_t_track ht x y j tr, h1 j]
      simp
    refine ⟨hstep1, ?_⟩
    rw [show 2 * t = t + t by ring, gccIter_add ht x y j t t (⟨0, ht⟩, tr), hstep1,
      gccIter_t_track ht x y j (!tr), h1 j]
    simp

/-- Edge list emitted by Alice for `Gap-Cycle-Counting`: `2 * n` bipartite edges encoding `x`. -/
def gccAliceEdges {n : ℕ} (x : Fin n → Bool) : List (Sym2 (GCCVert n)) :=
  (List.finRange n).flatMap fun i =>
    [s((i, false, false), gccAliceStep x i false),
     s((i, false, true), gccAliceStep x i true)]

/-- Edge list emitted by Bob for `Gap-Cycle-Counting`: `2 * t * k` bipartite edges encoding
`y : BHHInput n t k`. -/
def gccBobEdges {n t k : ℕ} (ht : 0 < t) (y : BHHInput n t k) : List (Sym2 (GCCVert n)) :=
  (List.finRange k).flatMap fun j =>
    (List.finRange t).flatMap fun r =>
      [s((y.M.vert j r, true, false), gccBobStep ht y j r false),
       s((y.M.vert j r, true, true), gccBobStep ht y j r true)]

/-- **Verbin–Yu (`VY '11`) `Gap-Cycle-Counting` 1-Pass Streaming Lower Bound
(`doi:10.1137/1.9781611973082.2`):**
Any `S`-bit public-coin single-pass streaming algorithm distinguishing `2k` disjoint `2t`-cycles
(`BHHPromise x y false`) from `k` disjoint `4t`-cycles (`BHHPromise x y true`) on `gccAliceEdges x ++
gccBobEdges ht y` with error `≤ 1/3` when `3 ≤ t` and `128 * t * k ≤ n` satisfies
`n ^ (t - 1) < (16 * (S + 3)) ^ t` (`S = Ω(n^{1 - 1/t})`). -/
theorem vy11_gap_cycle_counting_streaming_lb (n t k S : ℕ) (ht : 3 ≤ t) (hk : 128 * t * k ≤ n)
    (A : RandOnePassStreamAlgo (Sym2 (GCCVert n)) Bool S)
    (hA : A.SolvesTwoParty gccAliceEdges (gccBobEdges (by omega : 0 < t))
      (BHHPromise (n := n) (t := t) (k := k)) (1 / 3)) :
    n ^ (t - 1) < (16 * (S + 3)) ^ t := by
  have hcost := onePassStream_to_oneWayRand A gccAliceEdges (gccBobEdges (by omega : 0 < t))
    (BHHPromise (n := n) (t := t) (k := k)) hA
  exact vy11_bhh_classical_one_way_lb n t k S ht hk hcost

/-- Concrete choice-free `decide` witness of the `VY '11` `t = 3` `Gap-Cycle-Counting`
dichotomy: on `n = 4, t = 3, k = 1`, `x = (true, false, true, false)` vs `x' = (false, false, true, false)`
changes parity on `M = (0, 1, 2)` and flips the `3`-step track return from `!tr` (`1` `12`-cycle)
to `tr` (`2` `6`-cycles). -/
theorem vy11_gcc_decide_witness :
    let M : Hypermatching 4 3 1 :=
      ⟨fun _ r => ⟨r.1, by omega⟩, fun ⟨_, r₁⟩ ⟨_, r₂⟩ h => by
        fin_cases r₁ <;> fin_cases r₂ <;> simp_all [Fin.ext_iff]⟩
    let y : BHHInput 4 3 1 := ⟨M, fun _ => false⟩
    let xEven : Fin 4 → Bool := fun i => i.1 == 0 || i.1 == 2
    let xOdd : Fin 4 → Bool := fun i => i.1 == 2
    (gccIter (by omega : 0 < 3) xEven y ⟨0, by omega⟩ 3 (⟨0, by omega⟩, false) =
      (⟨0, by omega⟩, false)) ∧
    (gccIter (by omega : 0 < 3) xOdd y ⟨0, by omega⟩ 3 (⟨0, by omega⟩, false) =
      (⟨0, by omega⟩, true)) ∧
    (gccIter (by omega : 0 < 3) xOdd y ⟨0, by omega⟩ 6 (⟨0, by omega⟩, false) =
      (⟨0, by omega⟩, false)) := by
  decide

/-! ## Section 5: 1-Pass `MAX-CUT` `(1/2 + ε)`-Approximation Barriers (`KKS '15`, `KKSV '17`, `KK '19`) -/

private theorem bne_symm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

private theorem bne_not_not (a b : Bool) : ((!a) != (!b)) = (a != b) := by
  cases a <;> cases b <;> rfl

/-- A finite loopless undirected graph represented by a `Finset (Sym2 V)` of edges. -/
structure UndirGraph (V : Type*) where
  -- Edge set.
  edges : Finset (Sym2 V)
  -- No self-loops.
  loopless : ∀ e ∈ edges, ¬e.IsDiag

/-- Number of edges of `G` crossing the Boolean vertex partition `C : V → Bool`. -/
def UndirGraph.cutSize {V : Type*} (G : UndirGraph V) (C : V → Bool) : ℕ :=
  (G.edges.filter fun e => Sym2.lift ⟨fun u v => C u != C v, fun u v => bne_symm (C u) (C v)⟩ e).card

/-- Maximum cut value `max_{C : V → Bool} cutSize G C` of a finite graph. -/
noncomputable def UndirGraph.maxCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) : ℕ :=
  (univ : Finset (V → Bool)).sup G.cutSize

/-- Every `C : V → Bool` has `cutSize G C ≤ maxCut G`. -/
theorem UndirGraph.cutSize_le_maxCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (C : V → Bool) :
    G.cutSize C ≤ G.maxCut :=
  Finset.le_sup (Finset.mem_univ C)

/-- `G` is bipartite if some vertex 2-coloring cuts every edge (`cutSize G C = G.edges.card`). -/
def UndirGraph.IsBipartite {V : Type*} (G : UndirGraph V) : Prop :=
  ∃ C : V → Bool, G.cutSize C = G.edges.card

private theorem sum_cuts_edge {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (hne : u ≠ v) :
    (∑ C : V → Bool, if C u ≠ C v then (1 : ℕ) else 0) * 2 = 2 ^ Fintype.card V := by
  let flipU : (V → Bool) ≃ (V → Bool) :=
    { toFun := fun C w => if w = u then !C w else C w
      invFun := fun C w => if w = u then !C w else C w
      left_inv := fun C => by funext w; by_cases h : w = u <;> simp [h]
      right_inv := fun C => by funext w; by_cases h : w = u <;> simp [h] }
  have hsum : ∑ C : V → Bool, (if C u ≠ C v then (1 : ℕ) else 0) +
      ∑ C : V → Bool, (if (flipU C) u ≠ (flipU C) v then (1 : ℕ) else 0) =
      ∑ C : V → Bool, (1 : ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hfu : (flipU C) u = !C u := by simp [flipU]
    have hfv : (flipU C) v = C v := by simp [flipU, hne.symm]
    rw [hfu, hfv]
    cases C u <;> cases C v <;> simp
  have heq : ∑ C : V → Bool, (if (flipU C) u ≠ (flipU C) v then (1 : ℕ) else 0) =
      ∑ C : V → Bool, (if C u ≠ C v then (1 : ℕ) else 0) :=
    Fintype.sum_equiv flipU _ _ fun _ => rfl
  rw [heq, ← Nat.mul_two, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, smul_eq_mul, mul_one] at hsum
  exact hsum

/-- **Probabilistic-Method `1/2`-Cut Existence (`KKS '15` Baseline):**
Every finite loopless graph `G` with `m` edges has a vertex cut `C : V → Bool` crossing at least
`m / 2` edges (`G.edges.card ≤ 2 * G.cutSize C`). -/
theorem exists_cut_ge_half_edges {V : Type*} [Fintype V] [DecidableEq V] (G : UndirGraph V) :
    ∃ C : V → Bool, G.edges.card ≤ 2 * G.cutSize C := by
  have hsum : (∑ C : V → Bool, G.cutSize C) * 2 = G.edges.card * 2 ^ Fintype.card V := by
    have hexp : ∀ C : V → Bool, G.cutSize C =
        ∑ e ∈ G.edges, if Sym2.lift ⟨fun u v => C u != C v, fun u v => bne_symm (C u) (C v)⟩ e
          then 1 else 0 := by
      intro C
      unfold UndirGraph.cutSize
      rw [Finset.card_filter]
    simp_rw [hexp, Finset.sum_mul, Finset.sum_comm (s := univ) (t := G.edges), ← Finset.sum_mul]
    have hedge : ∀ e ∈ G.edges,
        (∑ C : V → Bool,
          if Sym2.lift ⟨fun u v => C u != C v, fun u v => bne_symm (C u) (C v)⟩ e then (1 : ℕ) else 0) *
          2 = 2 ^ Fintype.card V := by
      intro e he
      have hnd := G.loopless e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.IsDiag] using hnd
        simpa [bne_iff_ne] using sum_cuts_edge u v huv
    rw [Finset.sum_mul, Finset.sum_congr rfl hedge, Finset.sum_const, smul_eq_mul]
  by_contra hnone
  push Not at hnone
  have hlt : (∑ C : V → Bool, G.cutSize C) * 2 <
      ∑ _C : V → Bool, G.edges.card := by
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun C _ => by
      have := hnone C; omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul,
    mul_comm (2 ^ Fintype.card V) G.edges.card] at hlt
  omega

private def edgeCounterStep (mBound : ℕ) (q : Fin (2 ^ Nat.clog 2 (mBound + 1))) :
    Fin (2 ^ Nat.clog 2 (mBound + 1)) :=
  ⟨min (q.1 + 1) mBound, by
    have hm : mBound < 2 ^ Nat.clog 2 (mBound + 1) := by
      have h := Nat.le_pow_clog (by norm_num : 1 < 2) (mBound + 1)
      omega
    exact lt_of_le_of_lt (Nat.min_le_right _ _) hm⟩

/-- Deterministic `O(log(m + 1))`-bit edge-counting streaming algorithm returning `⌊m / 2⌋`. -/
def edgeCounterHalfCutAlgo (V : Type) (mBound : ℕ) :
    OnePassStreamAlgo (Sym2 V) ℕ (Nat.clog 2 (mBound + 1)) where
  init := ⟨0, Nat.two_pow_pos _⟩
  step q _ := edgeCounterStep mBound q
  decode q := q.1 / 2

/-- **Trivial `1/2`-Approximation in `O(log m)` Space:** On any edge stream of length
`m ≤ mBound` forming a loopless graph `G`, `edgeCounterHalfCutAlgo` outputs `m / 2`, which
achieves at least `(G.maxCut - 1) / 2` (exact `1/2` when `2 ∣ m`) using `⌈log₂(mBound + 1)⌉` bits. -/
theorem half_approx_maxcut_trivial_stream {V : Type} [Fintype V] [DecidableEq V]
    (mBound : ℕ) (es : List (Sym2 V)) (hes : es.length ≤ mBound) (G : UndirGraph V)
    (hG : G.edges.card = es.length) :
    let out := (edgeCounterHalfCutAlgo V mBound).eval es
    2 * out + 1 ≥ G.edges.card ∧ out ≤ G.maxCut := by
  have hm : ∀ (l : List (Sym2 V)) (q : Fin (2 ^ Nat.clog 2 (mBound + 1))),
      q.1 + l.length ≤ mBound →
      ((edgeCounterHalfCutAlgo V mBound).runFrom q l).1 = q.1 + l.length := by
    intro l q hq
    induction l generalizing q with
    | nil => simp [OnePassStreamAlgo.runFrom]
    | cons e l ih =>
        simp only [OnePassStreamAlgo.runFrom, List.length_cons] at hq ⊢
        have hstep := ih (edgeCounterStep mBound q) (by
          simp only [edgeCounterStep, Nat.min_eq_left (by omega : q.1 + 1 ≤ mBound)]; omega)
        change ((edgeCounterHalfCutAlgo V mBound).runFrom (edgeCounterStep mBound q) l).1 =
          q.1 + (l.length + 1)
        rw [hstep]
        simp only [edgeCounterStep, Nat.min_eq_left (by omega : q.1 + 1 ≤ mBound)]
        omega
  have heval : (edgeCounterHalfCutAlgo V mBound).eval es = es.length / 2 := by
    have hrun := hm es (edgeCounterHalfCutAlgo V mBound).init
      (by simp [edgeCounterHalfCutAlgo]; exact hes)
    change ((edgeCounterHalfCutAlgo V mBound).runFrom (edgeCounterHalfCutAlgo V mBound).init es).1 =
      0 + es.length at hrun
    change ((edgeCounterHalfCutAlgo V mBound).runFrom (edgeCounterHalfCutAlgo V mBound).init es).1 / 2 =
      es.length / 2
    rw [hrun, Nat.zero_add]
  dsimp only
  rw [heval]
  obtain ⟨C, hC⟩ := exists_cut_ge_half_edges G
  have hmax : G.edges.card ≤ 2 * G.maxCut := le_trans hC (Nat.mul_le_mul_left 2 (G.cutSize_le_maxCut C))
  have hmax_ge : es.length ≤ 2 * G.maxCut := hG ▸ hmax
  omega

/-- Doubled vertex set `Fin n × Bool` for the `KKS '15` `BHM`-to-`MAX-CUT` reduction:
`(i, false)` carries bit `x i` and `(i, true)` carries `!x i`, balancing the bipartition. -/
abbrev KKS2Vert (n : ℕ) := Fin n × Bool

/-- Balanced cut `balancedCut x` on `KKS2Vert n` sending `(i, false) ↦ x i` and
`(i, true) ↦ !x i`. -/
def balancedCut {n : ℕ} (x : Fin n → Bool) : KKS2Vert n → Bool
  | (i, false) => x i
  | (i, true) => !(x i)

/-- Symmetric Hamming distance of a cut `C` to the nearest of `{C₀, !C₀}`. -/
def cutSymDiff {V : Type*} [Fintype V] (C C₀ : V → Bool) : ℕ :=
  min ((univ.filter fun v => C v != C₀ v).card) ((univ.filter fun v => C v == C₀ v).card)

/-- A bipartite graph `G` on `V` is an `α`-cut-expander with respect to `C₀` if every edge of `G`
crosses `C₀` and any cut `C` misses at least `α * cutSymDiff C C₀` edges of `G`. -/
def IsBipartiteCutExpander {V : Type*} [Fintype V] (G : UndirGraph V) (C₀ : V → Bool) (α : ℕ) :
    Prop :=
  G.cutSize C₀ = G.edges.card ∧
    ∀ C : V → Bool, α * cutSymDiff C C₀ ≤ G.edges.card - G.cutSize C

/-- Bob's `BHM` parity-matching edge set on `KKS2Vert n`: for each edge `j` of `M`, adds the two
disjoint edges `{(u_j, false), (v_j, !w_j)}` and `{(u_j, true), (v_j, w_j)}`. -/
def kksBobEdges {n k : ℕ} (y : BHHInput n 2 k) : List (Sym2 (KKS2Vert n)) :=
  (List.finRange k).flatMap fun j =>
    [s((y.M.vert j ⟨0, by decide⟩, false), (y.M.vert j ⟨1, by decide⟩, !(y.w j))),
     s((y.M.vert j ⟨0, by decide⟩, true), (y.M.vert j ⟨1, by decide⟩, y.w j))]

/-- Cut value of `balancedCut x` on a `kksBobEdges` pair at hyperedge `j`: `2` when
`BHHPromise x y false` and `0` when `BHHPromise x y true`. -/
theorem kksBobEdge_cut_iff {n k : ℕ} (x : Fin n → Bool) (y : BHHInput n 2 k) (j : Fin k) :
    (balancedCut x (y.M.vert j ⟨0, by decide⟩, false) !=
      balancedCut x (y.M.vert j ⟨1, by decide⟩, !(y.w j))) = !(xor (y.M.parity x j) (y.w j)) ∧
    (balancedCut x (y.M.vert j ⟨0, by decide⟩, true) !=
      balancedCut x (y.M.vert j ⟨1, by decide⟩, y.w j)) = !(xor (y.M.parity x j) (y.w j)) := by
  have h0 : ∀ h, (⟨0, h⟩ : Fin 2) = 0 := fun _ => rfl
  have h1 : ∀ h, (⟨1, h⟩ : Fin 2) = 1 := fun _ => rfl
  have hp : y.M.parity x j = xor (x (y.M.vert j 0)) (x (y.M.vert j 1)) := by
    unfold Hypermatching.parity foldXor
    have hr : List.finRange 2 = [(0 : Fin 2), 1] := by decide
    rw [hr]
    simp
  cases hw : y.w j
  · simp only [balancedCut, hp, h0, h1, Bool.not_false]
    generalize x (y.M.vert j 0) = a
    generalize x (y.M.vert j 1) = b
    cases a <;> cases b <;> decide
  · simp only [balancedCut, hp, h0, h1, Bool.not_true]
    generalize x (y.M.vert j 0) = a
    generalize x (y.M.vert j 1) = b
    cases a <;> cases b <;> decide

private theorem kksBobEdges_mem_iff {n k : ℕ} (y : BHHInput n 2 k) (e : Sym2 (KKS2Vert n)) :
    e ∈ kksBobEdges y ↔ ∃ j : Fin k,
      e = s((y.M.vert j ⟨0, by decide⟩, false), (y.M.vert j ⟨1, by decide⟩, !(y.w j))) ∨
      e = s((y.M.vert j ⟨0, by decide⟩, true), (y.M.vert j ⟨1, by decide⟩, y.w j)) := by
  unfold kksBobEdges
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]

private theorem kksBobEdges_loopless {n k : ℕ} (y : BHHInput n 2 k)
    (e : Sym2 (KKS2Vert n)) (he : e ∈ (kksBobEdges y).toFinset) : ¬e.IsDiag := by
  rw [List.mem_toFinset, kksBobEdges_mem_iff] at he
  rcases he with ⟨j, rfl | rfl⟩ <;>
  · intro hdiag
    have h01 : y.M.vert j ⟨0, by decide⟩ = y.M.vert j ⟨1, by decide⟩ := by
      have hp := Sym2.mk_isDiag_iff.mp hdiag
      exact congrArg Prod.fst hp
    have hinj := y.M.inj (a₁ := (j, ⟨0, by decide⟩)) (a₂ := (j, ⟨1, by decide⟩)) h01
    simp at hinj

private theorem kksBobEdges_disjoint {n k : ℕ} (y : BHHInput n 2 k) :
    ∀ e₁ ∈ (kksBobEdges y).toFinset, ∀ e₂ ∈ (kksBobEdges y).toFinset,
      e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset := by
  intro e₁ he₁ e₂ he₂ hne
  rw [List.mem_toFinset, kksBobEdges_mem_iff] at he₁ he₂
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [Sym2.mem_toFinset] at hv₁ hv₂
  rcases he₁ with ⟨j₁, rfl | rfl⟩ <;> rcases he₂ with ⟨j₂, rfl | rfl⟩ <;>
  · simp only [Sym2.mem_iff, Prod.ext_iff] at hv₁ hv₂
    rcases hv₁ with ⟨hv1a, hv1b⟩ | ⟨hv1a, hv1b⟩ <;> rcases hv₂ with ⟨hv2a, hv2b⟩ | ⟨hv2a, hv2b⟩
    · have h := y.M.inj (a₁ := (j₁, ⟨0, by decide⟩)) (a₂ := (j₂, ⟨0, by decide⟩)) (hv1a.symm.trans hv2a)
      have hj : j₁ = j₂ := (Prod.mk.inj h).1
      subst hj
      first | exact hne rfl | exact absurd (hv1b.symm.trans hv2b) (by decide)
    · have h := y.M.inj (a₁ := (j₁, ⟨0, by decide⟩)) (a₂ := (j₂, ⟨1, by decide⟩)) (hv1a.symm.trans hv2a)
      simp at h
    · have h := y.M.inj (a₁ := (j₁, ⟨1, by decide⟩)) (a₂ := (j₂, ⟨0, by decide⟩)) (hv1a.symm.trans hv2a)
      simp at h
    · have h := y.M.inj (a₁ := (j₁, ⟨1, by decide⟩)) (a₂ := (j₂, ⟨1, by decide⟩)) (hv1a.symm.trans hv2a)
      have hj : j₁ = j₂ := (Prod.mk.inj h).1
      subst hj
      first | exact hne rfl | (have := hv1b.symm.trans hv2b; cases y.w j₁ <;> simp at this)

private theorem kksBobEdges_nodup {n k : ℕ} (y : BHHInput n 2 k) : (kksBobEdges y).Nodup := by
  unfold kksBobEdges
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, and_true]
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp at h1
    · have := y.M.inj (a₁ := (j, ⟨0, by decide⟩)) (a₂ := (j, ⟨1, by decide⟩)) (congrArg Prod.fst h1)
      simp at this
  · exact (List.nodup_finRange k).imp fun {j₁ j₂} hj e he₁ he₂ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with h2 | h2 <;>
      · rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hinj := y.M.inj (a₁ := (j₁, ⟨0, by decide⟩)) (a₂ := (j₂, ⟨0, by decide⟩))
            (congrArg Prod.fst h1)
          exact hj (Prod.mk.inj hinj).1
        · have hinj := y.M.inj (a₁ := (j₁, ⟨0, by decide⟩)) (a₂ := (j₂, ⟨1, by decide⟩))
            (congrArg Prod.fst h1)
          simp at hinj

private theorem kksBobEdges_card {n k : ℕ} (y : BHHInput n 2 k) :
    (kksBobEdges y).toFinset.card = 2 * k := by
  rw [List.toFinset_card_of_nodup (kksBobEdges_nodup y)]
  unfold kksBobEdges
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate, Nat.mul_comm]

/-- Undirected graph `kksBobGraph y` on `KKS2Vert n` encoding Bob's `BHM` matching and parity
string as `2 * k` vertex-disjoint edges. -/
def kksBobGraph {n k : ℕ} (y : BHHInput n 2 k) : UndirGraph (KKS2Vert n) where
  edges := (kksBobEdges y).toFinset
  loopless := kksBobEdges_loopless y

/-- Number of edges in `kksBobGraph y` is `2 * k`. -/
theorem kksBobGraph_card {n k : ℕ} (y : BHHInput n 2 k) :
    (kksBobGraph y).edges.card = 2 * k :=
  kksBobEdges_card y

/-- Exact cut value of `balancedCut x` on `kksBobGraph y`: equals `2 * k` under
`BHHPromise x y false` and `0` under `BHHPromise x y true`. -/
theorem kksBobGraph_cutSize {n k : ℕ} (x : Fin n → Bool) (y : BHHInput n 2 k) :
    (BHHPromise x y false → (kksBobGraph y).cutSize (balancedCut x) = 2 * k) ∧
    (BHHPromise x y true → (kksBobGraph y).cutSize (balancedCut x) = 0) := by
  constructor
  · intro h0
    rw [← kksBobGraph_card y]
    unfold UndirGraph.cutSize
    rw [Finset.card_filter_eq_iff]
    intro e he
    change e ∈ (kksBobEdges y).toFinset at he
    rw [List.mem_toFinset, kksBobEdges_mem_iff] at he
    rcases he with ⟨j, rfl | rfl⟩
    · have hc := (kksBobEdge_cut_iff x y j).1
      rw [h0 j] at hc
      simpa using hc
    · have hc := (kksBobEdge_cut_iff x y j).2
      rw [h0 j] at hc
      simpa using hc
  · intro h1
    unfold UndirGraph.cutSize
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    change e ∈ (kksBobEdges y).toFinset at he
    rw [List.mem_toFinset, kksBobEdges_mem_iff] at he
    rcases he with ⟨j, rfl | rfl⟩
    · have hc := (kksBobEdge_cut_iff x y j).1
      rw [h1 j] at hc
      simpa using hc
    · have hc := (kksBobEdge_cut_iff x y j).2
      rw [h1 j] at hc
      simpa using hc

private theorem finset_card_cut_change_le {V : Type*} [Fintype V] [DecidableEq V] (s : Finset (Sym2 V))
    (hdisj : ∀ e₁ ∈ s, ∀ e₂ ∈ s, e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset)
    (C C₀ : V → Bool) :
    (s.filter fun e => Sym2.lift ⟨fun u v => C u != C v, fun u v => bne_symm (C u) (C v)⟩ e).card ≤
      (s.filter fun e => Sym2.lift ⟨fun u v => C₀ u != C₀ v, fun u v => bne_symm (C₀ u) (C₀ v)⟩ e).card +
        (univ.filter fun v => C v != C₀ v).card := by
  classical
  set chg : Finset V := univ.filter fun v => C v != C₀ v
  let bad := s.filter fun e =>
    (Sym2.lift ⟨fun u v => C u != C v, fun u v => bne_symm (C u) (C v)⟩ e) &&
    !(Sym2.lift ⟨fun u v => C₀ u != C₀ v, fun u v => bne_symm (C₀ u) (C₀ v)⟩ e)
  have hsub : (s.filter fun e => Sym2.lift ⟨fun u v => C u != C v, fun u v => bne_symm (C u) (C v)⟩ e) ⊆
      (s.filter fun e => Sym2.lift ⟨fun u v => C₀ u != C₀ v, fun u v => bne_symm (C₀ u) (C₀ v)⟩ e) ∪ bad := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h0 : Sym2.lift ⟨fun u v => C₀ u != C₀ v, fun u v => bne_symm (C₀ u) (C₀ v)⟩ e = true
    · left; exact ⟨he.1, h0⟩
    · right; exact ⟨he.1, by simp [he.2, h0]⟩
  have hbad_le : bad.card ≤ chg.card := by
    have hex : ∀ e ∈ bad, ∃ v ∈ e, v ∈ chg := by
      intro e he
      rw [Finset.mem_filter] at he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', Sym2.lift_mk] at he
        by_cases hu : C u = C₀ u
        · have hv : C v ≠ C₀ v := by
            intro hveq
            rw [hu, hveq] at he
            exact absurd he.2.1 (by simp [he.2.2])
          exact ⟨v, Sym2.mem_mk_right u v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bne_iff_ne.mpr hv⟩⟩
        · exact ⟨u, Sym2.mem_mk_left u v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bne_iff_ne.mpr hu⟩⟩
    rcases bad.eq_empty_or_nonempty with hbe | ⟨e₀, he₀⟩
    · simp [hbe]
    · obtain ⟨v₀, _, _⟩ := hex e₀ he₀
      let pick : Sym2 V → V := fun e => if h : e ∈ bad then (hex e h).choose else v₀
      refine Finset.card_le_card_of_injOn pick (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hf => ?_)
      · simp only [Finset.mem_coe] at he ⊢
        simpa only [pick, dite_eq_left he] using (hex e he).choose_spec.2
      · simp only [Finset.mem_coe] at he₁ he₂
        simp only [pick, dite_eq_left he₁, dite_eq_left he₂] at hf
        by_contra hne
        have hdis := hdisj e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne
        exact Finset.disjoint_left.mp hdis
          (Sym2.mem_toFinset.mpr (hex e₁ he₁).choose_spec.1)
          (by rw [hf]; exact Sym2.mem_toFinset.mpr (hex e₂ he₂).choose_spec.1)
  have hunion := Finset.card_le_card hsub
  have hadd := Finset.card_union_le
    (s.filter fun e => Sym2.lift ⟨fun u v => C₀ u != C₀ v, fun u v => bne_symm (C₀ u) (C₀ v)⟩ e) bad
  omega

/-- **`KKS '15` `BHM`-to-`MAX-CUT` Gap Reduction (`doi:10.1137/1.9781611973730.84`):**
Given any `2`-cut-expander constructor `expGraph : (Fin n → Bool) → UndirGraph (KKS2Vert n)`
satisfying `IsBipartiteCutExpander (expGraph x) (balancedCut x) 2`, the disjoint-edge sum
`(expGraph x).cutSize C + (kksBobGraph y).cutSize C` satisfies:
- when `BHHPromise x y false` (`b = false`), `balancedCut x` cuts ALL `|E(expGraph x)| + 2k` edges;
- when `BHHPromise x y true` (`b = true`), EVERY cut `C` cuts at most `|E(expGraph x)|` edges! -/
theorem kks15_bhm_to_maxcut_gap_reduction {n k : ℕ}
    (expGraph : (Fin n → Bool) → UndirGraph (KKS2Vert n))
    (hexp : ∀ x, IsBipartiteCutExpander (expGraph x) (balancedCut x) 2)
    (x : Fin n → Bool) (y : BHHInput n 2 k) :
    (BHHPromise x y false →
      (expGraph x).cutSize (balancedCut x) + (kksBobGraph y).cutSize (balancedCut x) =
        (expGraph x).edges.card + 2 * k) ∧
    (BHHPromise x y true → ∀ C : KKS2Vert n → Bool,
      (expGraph x).cutSize C + (kksBobGraph y).cutSize C ≤ (expGraph x).edges.card) := by
  refine ⟨fun h0 => by rw [(hexp x).1, (kksBobGraph_cutSize x y).1 h0], fun h1 C => ?_⟩
  have hB0 : (kksBobGraph y).cutSize C ≤
      (kksBobGraph y).cutSize (balancedCut x) + (univ.filter fun v => C v != balancedCut x v).card :=
    finset_card_cut_change_le (kksBobGraph y).edges (kksBobEdges_disjoint y) C (balancedCut x)
  have hB0' : (kksBobGraph y).cutSize C ≤
      (kksBobGraph y).cutSize (fun v => !(balancedCut x v)) +
        (univ.filter fun v => C v != !(balancedCut x v)).card :=
    finset_card_cut_change_le (kksBobGraph y).edges (kksBobEdges_disjoint y) C
      (fun v => !(balancedCut x v))
  have hflipB : (kksBobGraph y).cutSize (fun v => !(balancedCut x v)) =
      (kksBobGraph y).cutSize (balancedCut x) := by
    unfold UndirGraph.cutSize
    congr 1
    refine Finset.filter_congr fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v => simp
  rw [(kksBobGraph_cutSize x y).2 h1] at hB0 hflipB
  rw [hflipB] at hB0'
  have hfilt : (univ.filter fun v => C v != !(balancedCut x v)) =
      (univ.filter fun v => C v == balancedCut x v) := by
    ext v; simp
  rw [hfilt] at hB0'
  have hBsym : (kksBobGraph y).cutSize C ≤ cutSymDiff C (balancedCut x) := by
    unfold cutSymDiff
    exact le_min (by simpa using hB0) (by simpa using hB0')
  have hAexp := (hexp x).2 C
  have hAle : (expGraph x).cutSize C ≤ (expGraph x).edges.card := by
    unfold UndirGraph.cutSize
    exact Finset.card_filter_le _ _
  omega

/-- **`KKS '15` `Ω(√n)` 1-Pass `MAX-CUT` Streaming Lower Bound (`doi:10.1137/1.9781611973730.84`):**
For any sparse `2`-cut-expander family `expGraph`, any `S`-bit 1-pass streaming algorithm
distinguishing cut value `≥ |E(expGraph x)| + 2k` from cut value `≤ |E(expGraph x)|` on
`streamA x ++ streamB y` with error `≤ 1/3` (when `64 * k ≤ n`) solves `BHM` and therefore
satisfies `n < 128 * (S + 3)^2 + 256` (`S = Ω(√n)`). -/
theorem kks15_maxcut_sqrt_streaming_lb {n k S : ℕ} (hk : 64 * k ≤ n)
    (expGraph : (Fin n → Bool) → UndirGraph (KKS2Vert n))
    (hexp : ∀ x, IsBipartiteCutExpander (expGraph x) (balancedCut x) 2)
    (A : RandOnePassStreamAlgo (Sym2 (KKS2Vert n)) Bool S)
    (streamA : (Fin n → Bool) → List (Sym2 (KKS2Vert n)))
    (streamB : BHMInput n k → List (Sym2 (KKS2Vert n)))
    (hsol : A.SolvesTwoParty streamA streamB
      (fun x y b => b = false ∧
        (expGraph x).cutSize (balancedCut x) +
            (kksBobGraph ⟨Hypermatching.ofMatching y.M, y.w⟩).cutSize (balancedCut x) ≥
          (expGraph x).edges.card + 2 * k ∨
        b = true ∧ ∀ C,
          (expGraph x).cutSize C +
            (kksBobGraph ⟨Hypermatching.ofMatching y.M, y.w⟩).cutSize C ≤
              (expGraph x).edges.card) (1 / 3)) :
    n < 128 * (S + 3) ^ 2 + 256 := by
  have hBHM : A.SolvesTwoParty streamA streamB (BHMPromise (n := n) (k := k)) (1 / 3) := by
    intro x y b hb
    apply hsol x y b
    have hred := kks15_bhm_to_maxcut_gap_reduction expGraph hexp x
      ⟨Hypermatching.ofMatching y.M, y.w⟩
    have hb' : BHHPromise x ⟨Hypermatching.ofMatching y.M, y.w⟩ b :=
      (bhh_two_reduces_to_bhm x y.M y.w b).mpr hb
    cases b
    · left; exact ⟨rfl, (hred.1 hb').ge⟩
    · right; exact ⟨rfl, hred.2 hb'⟩
  exact gkkrw_classical_one_way_lb n k S hk (onePassStream_to_oneWayRand A streamA streamB _ hBHM)

/-- Multi-player (`T`-player) Implicit Hidden Partition (`IHP_T`) edge-stream instance on `V`:
each player `p : Fin T` receives a matching `edges p` of size `k` and a sign vector
`signs p : Fin k → Bool` specifying whether each gadget-edge encodes parity `0` or `1`. -/
structure IHPInstance (n T k : ℕ) where
  -- Edge-pair endpoints `(u, v)` per player and index, all within `Fin n`.
  u : Fin T → Fin k → Fin n
  v : Fin T → Fin k → Fin n
  -- No self-loops inside any edge pair.
  loopless : ∀ p j, u p j ≠ v p j
  -- Sign bit selecting `(u, false) -- (v, !w)` vs `(u, false) -- (v, w)` on `KKS2Vert n`.
  signs : Fin T → Fin k → Bool

/-- Total number of edges in an `IHPInstance` on `KKS2Vert n`: `2 * T * k`. -/
def ihpEdgeList {n T k : ℕ} (I : IHPInstance n T k) : List (Sym2 (KKS2Vert n)) :=
  (List.finRange T).flatMap fun p =>
    (List.finRange k).flatMap fun j =>
      [s((I.u p j, false), (I.v p j, !(I.signs p j))),
       s((I.u p j, true), (I.v p j, I.signs p j))]

/-- **YES-Case Exact Bipartiteness of `IHP_T`:** If there exists a hidden bipartition
`x : Fin n → Bool` matching every sign `xor (x (I.u p j)) (x (I.v p j)) = I.signs p j`, then
`balancedCut x` cuts ALL edges in `ihpEdgeList I`. -/
theorem ihp_yes_bipartite {n T k : ℕ} (I : IHPInstance n T k) (x : Fin n → Bool)
    (hx : ∀ p j, xor (x (I.u p j)) (x (I.v p j)) = I.signs p j) :
    ∀ e ∈ (ihpEdgeList I).toFinset,
      Sym2.lift ⟨fun a b => balancedCut x a != balancedCut x b,
        fun a b => bne_symm (balancedCut x a) (balancedCut x b)⟩ e = true := by
  intro e he
  rw [List.mem_toFinset] at he
  unfold ihpEdgeList at he
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨p, j, rfl | rfl⟩
  · have h := hx p j
    simp only [Sym2.lift_mk, balancedCut]
    cases ha : x (I.u p j) <;> cases hb : x (I.v p j) <;> simp_all
  · have h := hx p j
    simp only [Sym2.lift_mk, balancedCut]
    cases ha : x (I.u p j) <;> cases hb : x (I.v p j) <;> simp_all

/-- **NO-Case Uniform-Sign Expectation Identity on Antipodal Cuts:**
For any antipodal cut `C : KKS2Vert n → Bool` (`C (v, true) = !C (v, false)`), flipping the
parity choice `(v, false)` vs `(v, true)` cuts `C` on exactly `1` of the `2` sign outcomes. -/
theorem ihp_sign_average_half {n : ℕ} (C : KKS2Vert n → Bool)
    (hanti : ∀ v, C (v, true) = !(C (v, false))) (a : KKS2Vert n) (v : Fin n) :
    (if C a != C (v, false) then (1 : ℕ) else 0) +
      (if C a != C (v, true) then (1 : ℕ) else 0) = 1 := by
  rw [hanti v]
  cases C a <;> cases C (v, false) <;> decide

/-- **Kapralov–Krachun (`KK '19`) Optimal `(1/2 + ε)`-Approximation `MAX-CUT` Lower Bound Interface
(`doi:10.1145/3313276.3316364`):**
Formalizes the `KK '19` `ℓ₁`-Fourier convolution lower bound for `T`-player Implicit Hidden
Partition (`IHP`) as an explicit, named structural hypothesis: any `S`-bit single-pass randomized
streaming algorithm distinguishing YES instances (`maxCut = |E|`) from NO instances
(`maxCut ≤ (1/2 + ε) * |E|`) on `n`-vertex `IHP` streams requires `S ≥ c₀ * n` bits for a
constant `c₀ > 0` depending only on `ε > 0`. Coupled with `exists_cut_ge_half_edges` and
`half_approx_maxcut_trivial_stream`, this isolates the sharp `1/2` vs `1/2 + ε` streaming space
phase transition (`O(log m)` vs `Ω(n)`). -/
def KK19IHPStreamingLBHypothesis (ε : ℝ) (c₀ : ℝ) : Prop :=
  0 < ε → 0 < c₀ ∧
    ∀ (n S : ℕ) (A : RandOnePassStreamAlgo (Sym2 (KKS2Vert n)) Bool S),
      (∀ G : UndirGraph (KKS2Vert n),
        (G.IsBipartite → 2 / 3 ≤ A.successProb G.edges.toList true) ∧
        ((G.maxCut : ℝ) ≤ (1 / 2 + ε) * G.edges.card →
          2 / 3 ≤ A.successProb G.edges.toList false)) →
      c₀ * (n : ℝ) ≤ (S : ℝ)

/-- **Optimal `1/2` vs `(1/2 + ε)` `MAX-CUT` Streaming Phase Transition (`KK '19`):**
Under `KK19IHPStreamingLBHypothesis ε c₀`, any `1`-pass streaming algorithm breaking the `1/2`
random-cut ratio requires `Ω(n)` bits of space (`c₀ * n ≤ S`), whereas `1/2`-approximation
needs only `⌈log₂(mBound + 1)⌉` bits (`half_approx_maxcut_trivial_stream`). -/
theorem kk19_optimal_half_plus_eps_maxcut_lb {ε c₀ : ℝ} (hε : 0 < ε)
    (hKK : KK19IHPStreamingLBHypothesis ε c₀) :
    (∀ (n mBound : ℕ) (es : List (Sym2 (KKS2Vert n))), es.length ≤ mBound →
      ∀ (G : UndirGraph (KKS2Vert n)), G.edges.card = es.length →
      let out := (edgeCounterHalfCutAlgo (KKS2Vert n) mBound).eval es
      2 * out + 1 ≥ G.edges.card ∧ out ≤ G.maxCut) ∧
    (0 < c₀ ∧ ∀ (n S : ℕ) (A : RandOnePassStreamAlgo (Sym2 (KKS2Vert n)) Bool S),
      (∀ G : UndirGraph (KKS2Vert n),
        (G.IsBipartite → 2 / 3 ≤ A.successProb G.edges.toList true) ∧
        ((G.maxCut : ℝ) ≤ (1 / 2 + ε) * G.edges.card →
          2 / 3 ≤ A.successProb G.edges.toList false)) →
      c₀ * (n : ℝ) ≤ (S : ℝ)) :=
  ⟨fun _n mBound es hes G hG => half_approx_maxcut_trivial_stream mBound es hes G hG, hKK hε⟩

/-- Concrete choice-free `decide` witness verifying `C_5` (`maxCut = 4 < 5 = |E|`, non-bipartite
`4/5` cut ratio) vs `K_{2,2}` (`maxCut = 4 = |E|`, bipartite) under `UndirGraph.cutSize`. -/
theorem kks15_kk19_maxcut_decide_witness :
    let edgesC5 : Finset (Sym2 (Fin 5)) :=
      {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)}
    let Gc5 : UndirGraph (Fin 5) := ⟨edgesC5, by decide⟩
    let edgesK22 : Finset (Sym2 (Fin 4)) :=
      {s(0, 2), s(0, 3), s(1, 2), s(1, 3)}
    let Gk22 : UndirGraph (Fin 4) := ⟨edgesK22, by decide⟩
    (Gc5.edges.card = 5 ∧ (∀ C : Fin 5 → Bool, Gc5.cutSize C ≤ 4) ∧
      ∃ C : Fin 5 → Bool, Gc5.cutSize C = 4) ∧
    (Gk22.edges.card = 4 ∧ ∃ C : Fin 4 → Bool, Gk22.cutSize C = 4) := by
  decide

end PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
