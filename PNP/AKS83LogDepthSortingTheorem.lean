/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.FinCases
import PNP.AKS83SeparatorTreeCore

/-!
# AKS (1983) Logarithmic-Depth Sorting Networks, Monotone `NC¹` Thresholds, and Lower Bounds

This module completes the main theorem suite for the logarithmic-depth sorting network of
M. Ajtai, J. Komlós, and E. Szemerédi (*"Sorting in `c log n` parallel steps"*, *Combinatorica*
3(1):1–19, 1983, `doi:10.1007/bf02579338`):

1. **Arbitrary-`n` Logarithmic-Depth Sorting Network (`Section 1`):**
   - Defines `aksNet (n : ℕ) : CompNet n` for every `n : ℕ` by restricting the power-of-two bag-tree
     network `aksTreeNet (Nat.clog 2 n)` to its first `n` wires via `CompNet.restrict`.
   - Proves **Flagship Theorem 1 (`aks83_log_depth_sorting_network`)**: for every `n ≥ 1`,
     `aksNet n` is a valid sorting network over every `[LinearOrder α]` with logarithmic depth
     `≤ aksDepthConst * (Nat.log 2 n + 1)` and `O(n log n)` comparator size
     `≤ aksSizeConst * n * (Nat.log 2 n + 1)`.
2. **Monotone `NC¹` Circuits for Threshold and Majority Functions (`Section 2`):**
   - Defines a concrete fan-in-2 monotone layered Boolean circuit model (`MonoGate`, `MonoLayer`,
     `MonoCircuit`) with exact depth and gate count, and proves monotonicity of `MonoCircuit.eval`.
   - Compiles any `CompNet n` into a `MonoCircuit n` of identical depth and `2 * N.size` monotone
     gates (`compNetToMonoCircuit`).
   - Extracts every symmetric threshold function `Th_k^n` (`1 ≤ k ≤ n`) and `MAJ_n` (`n ≥ 1`) from
     a single output wire of `aksNet n`, proving **Flagship Theorem 2
     (`aks83_monotone_nc1_threshold_and_majority`)**.
3. **Information-Theoretic Depth & Size Lower Bounds (`Section 3`):**
   - Proves the cone-of-influence depth lower bound (`sortingNet_depth_lower_bound`): every sorting
     network `N : CompNet n` (`n ≥ 1`) satisfies `n ≤ 2 ^ N.depth`, hence `Nat.clog 2 n ≤ N.depth`
     and `Nat.log 2 n ≤ N.depth`.
   - Proves the comparison swap-trace size lower bound (`sortingNet_size_lower_bound`): every
     sorting network `N : CompNet n` satisfies `Nat.factorial n ≤ 2 ^ N.size`, yielding the
     `Ω(n log n)` lower bound `(n / 2) * Nat.log 2 (n / 2) ≤ N.size` for all `n ≥ 2`.
   - Packages asymptotic optimality in **Flagship Theorem 3
     (`aks83_comparison_lower_bound_tightness`)**.
4. **Concrete Kernel-Verified Witnesses (`Section 4`):**
   - Explicit optimal `n = 4` sorting network `sortNet4` (depth `3`, `5` comparators) and `n = 8`
     Batcher odd-even sorting network `sortNet8` (depth `6`, `19` comparators), both verified
     directly inside the Lean kernel.
   - Explicit kernel-verified `ε`-halver witnesses `halverNet4` (`n = 4`, depth `2`) and
     `halverNet8` (`n = 8`, depth `4`).
-/

namespace PNP.AKS83LogDepthSortingTheorem

open Finset PNP.AKS83ComparatorAndHalverCore PNP.AKS83SeparatorTreeCore

/-! ## Section 1: Arbitrary-`n` AKS Logarithmic-Depth Sorting Network -/

/-- Explicit depth constant `C_d = 7 * aksRoundDepth` for the arbitrary-`n` AKS sorting network. -/
def aksDepthConst : ℕ := 7 * aksRoundDepth

/-- Explicit size constant `C_s = 7 * aksRoundDepth` for the arbitrary-`n` AKS sorting network. -/
def aksSizeConst : ℕ := 7 * aksRoundDepth

/-- `aksDepthConst` is strictly positive. -/
theorem aksDepthConst_pos : 0 < aksDepthConst := by
  simp only [aksDepthConst, aksRoundDepth, aksP, aksR, halverDepth]
  omega

/-- `aksSizeConst` is strictly positive. -/
theorem aksSizeConst_pos : 0 < aksSizeConst := aksDepthConst_pos

/-- Elementary ceiling-vs-floor binary logarithm bound: `Nat.clog 2 n ≤ Nat.log 2 n + 1`. -/
theorem clog_two_le_log_add_one (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  exact (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt hlt)

/-- The arbitrary-`n` AKS sorting network obtained by restricting `aksTreeNet (Nat.clog 2 n)` to
its first `n` wires (and `[]` for `n = 0`). -/
noncomputable def aksNet (n : ℕ) : CompNet n :=
  (aksTreeNet (Nat.clog 2 n)).restrict n (Nat.le_pow_clog (by omega) n)

/-- `aksNet n` is a valid sorting network for every `n : ℕ` over every `[LinearOrder α]`. -/
theorem aksNet_isSortingNet (n : ℕ) : IsSortingNet (aksNet n) :=
  IsSortingNet.restrict (aksTreeNet_isSortingNet (Nat.clog 2 n)) (Nat.le_pow_clog (by omega) n)

/-- Exact logarithmic depth upper bound for `aksNet n` (`n ≥ 1`). -/
theorem aksNet_depth_le {n : ℕ} (_hn : 1 ≤ n) :
    (aksNet n).depth ≤ aksDepthConst * (Nat.log 2 n + 1) := by
  unfold aksNet
  rw [CompNet.depth_restrict]
  calc (aksTreeNet (Nat.clog 2 n)).depth
      ≤ 7 * aksRoundDepth * Nat.clog 2 n := aksTreeNet_depth_le (Nat.clog 2 n)
    _ ≤ 7 * aksRoundDepth * (Nat.log 2 n + 1) :=
        Nat.mul_le_mul_left _ (clog_two_le_log_add_one n)
    _ = aksDepthConst * (Nat.log 2 n + 1) := rfl

/-- Exact `O(n log n)` comparator count upper bound for `aksNet n` (`n ≥ 1`). -/
theorem aksNet_size_le {n : ℕ} (hn : 1 ≤ n) :
    (aksNet n).size ≤ aksSizeConst * n * (Nat.log 2 n + 1) := by
  have h1 : (aksNet n).size ≤ (aksNet n).depth * (n / 2) := (aksNet n).size_le_depth_mul_half
  have h2 : (aksNet n).depth ≤ aksDepthConst * (Nat.log 2 n + 1) := aksNet_depth_le hn
  have h3 : n / 2 ≤ n := Nat.div_le_self n 2
  calc (aksNet n).size
      ≤ (aksNet n).depth * (n / 2) := h1
    _ ≤ (aksDepthConst * (Nat.log 2 n + 1)) * n := Nat.mul_le_mul h2 h3
    _ = aksSizeConst * n * (Nat.log 2 n + 1) := by simp only [aksSizeConst, aksDepthConst]; ring

/-- Tighter half-factor comparator bound: `2 * (aksNet n).size ≤ aksDepthConst * n * (Nat.log 2 n + 1)`. -/
theorem aksNet_two_mul_size_le {n : ℕ} (hn : 1 ≤ n) :
    2 * (aksNet n).size ≤ aksDepthConst * n * (Nat.log 2 n + 1) := by
  have h1 := (aksNet n).two_mul_size_le
  have h2 := aksNet_depth_le hn
  calc 2 * (aksNet n).size
      ≤ (aksNet n).depth * n := h1
    _ ≤ (aksDepthConst * (Nat.log 2 n + 1)) * n := Nat.mul_le_mul_right n h2
    _ = aksDepthConst * n * (Nat.log 2 n + 1) := by ring

/-- **Flagship Theorem 1 (`aks83_log_depth_sorting_network`):**
For every `n ≥ 1`, there exists an `n`-wire comparator network `N : CompNet n` that sorts every
vector over every `[LinearOrder α]` in depth `≤ C_d * (Nat.log 2 n + 1)` and comparator count
`≤ C_s * n * (Nat.log 2 n + 1)` for universal constants `C_d, C_s > 0`. -/
theorem aks83_log_depth_sorting_network :
    ∃ C_d C_s : ℕ, 0 < C_d ∧ 0 < C_s ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ N : CompNet n,
          IsSortingNet N ∧
          N.depth ≤ C_d * (Nat.log 2 n + 1) ∧
          N.size ≤ C_s * n * (Nat.log 2 n + 1) :=
  ⟨aksDepthConst, aksSizeConst, aksDepthConst_pos, aksSizeConst_pos,
    fun n hn => ⟨aksNet n, aksNet_isSortingNet n, aksNet_depth_le hn, aksNet_size_le hn⟩⟩

/-! ## Section 2: Monotone `NC¹` Circuits for Threshold and Majority Functions -/

/-- A single fan-in-2 monotone Boolean gate (wire passthrough, `AND`, or `OR`) reading from the
preceding layer of `n` wires. -/
inductive MonoGate (n : ℕ) where
  | id (i : Fin n)
  | and2 (i j : Fin n)
  | or2 (i j : Fin n)
  deriving DecidableEq, Repr

/-- Boolean evaluation of a `MonoGate n` on a layer state `v : Fin n → Bool`. -/
def MonoGate.eval {n : ℕ} (v : Fin n → Bool) : MonoGate n → Bool
  | .id i => v i
  | .and2 i j => v i && v j
  | .or2 i j => v i || v j

/-- Predicate distinguishing active binary gates (`and2`/`or2`) from wire passthroughs (`id`). -/
def MonoGate.isBinary {n : ℕ} : MonoGate n → Bool
  | .id _ => false
  | .and2 _ _ => true
  | .or2 _ _ => true

/-- Every `MonoGate` is monotone in its input vector (with `false ≤ true`). -/
theorem MonoGate.eval_monotone {n : ℕ} (g : MonoGate n) {u v : Fin n → Bool}
    (huv : ∀ i, u i ≤ v i) : g.eval u ≤ g.eval v := by
  cases g with
  | id i => exact huv i
  | and2 i j =>
      simp only [MonoGate.eval]
      have hi := huv i; have hj := huv j
      cases hu1 : u i <;> cases hu2 : u j <;> cases hv1 : v i <;> cases hv2 : v j <;>
        simp_all
  | or2 i j =>
      simp only [MonoGate.eval]
      have hi := huv i; have hj := huv j
      cases hu1 : u i <;> cases hu2 : u j <;> cases hv1 : v i <;> cases hv2 : v j <;>
        simp_all

/-- One parallel layer of `n` fan-in-2 monotone gates. -/
abbrev MonoLayer (n : ℕ) := Fin n → MonoGate n

/-- Parallel evaluation of a `MonoLayer n` on a wire vector `v : Fin n → Bool`. -/
def MonoLayer.eval {n : ℕ} (L : MonoLayer n) (v : Fin n → Bool) : Fin n → Bool :=
  fun i => (L i).eval v

/-- Number of active binary monotone gates (`and2` or `or2`) in a `MonoLayer n`. -/
def MonoLayer.gateCount {n : ℕ} (L : MonoLayer n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => (L i).isBinary = true)).card

/-- A layered fan-in-2 monotone Boolean circuit on `n` input wires with designated output wire. -/
structure MonoCircuit (n : ℕ) where
  -- Sequence of parallel fan-in-2 monotone gate layers.
  layers : List (MonoLayer n)
  -- Designated output wire index.
  outWire : Fin n

/-- Circuit depth (number of parallel fan-in-2 monotone layers). -/
def MonoCircuit.depth {n : ℕ} (C : MonoCircuit n) : ℕ := C.layers.length

/-- Total number of active binary monotone gates (`AND`/`OR`) across all layers. -/
def MonoCircuit.gateCount {n : ℕ} (C : MonoCircuit n) : ℕ :=
  (C.layers.map MonoLayer.gateCount).sum

/-- Full wire-vector evaluation of a list of monotone layers. -/
def evalMonoLayers {n : ℕ} (Ls : List (MonoLayer n)) (v : Fin n → Bool) : Fin n → Bool :=
  Ls.foldl (fun acc L => L.eval acc) v

/-- Output evaluation of a `MonoCircuit n` on Boolean input `v : Fin n → Bool`. -/
def MonoCircuit.eval {n : ℕ} (C : MonoCircuit n) (v : Fin n → Bool) : Bool :=
  evalMonoLayers C.layers v C.outWire

/-- Every `MonoCircuit` computes a monotone Boolean function. -/
theorem MonoCircuit.eval_monotone {n : ℕ} (C : MonoCircuit n) {u v : Fin n → Bool}
    (huv : ∀ i, u i ≤ v i) : C.eval u ≤ C.eval v := by
  suffices h : ∀ (Ls : List (MonoLayer n)) (a b : Fin n → Bool),
      (∀ i, a i ≤ b i) → ∀ i, evalMonoLayers Ls a i ≤ evalMonoLayers Ls b i from
    h C.layers u v huv C.outWire
  intro Ls
  induction Ls with
  | nil => intro a b hab i; exact hab i
  | cons L rest ih =>
      intro a b hab i
      exact ih (L.eval a) (L.eval b) (fun j => (L j).eval_monotone hab) i

/-- Compile a single comparator layer `L : CompLayer n` into a monotone fan-in-2 gate layer:
each comparator `(i, j)` with `i < j` becomes `AND(i, j)` at wire `i` and `OR(i, j)` at wire `j`. -/
def compLayerToMonoLayer {n : ℕ} (L : CompLayer n) : MonoLayer n :=
  fun i =>
    let j := L.partner i
    if i < j then MonoGate.and2 i j
    else if j < i then MonoGate.or2 j i
    else MonoGate.id i

/-- Exact Boolean equivalence between `compLayerToMonoLayer L` and `L.eval`. -/
theorem compLayerToMonoLayer_eval {n : ℕ} (L : CompLayer n) (v : Fin n → Bool) :
    (compLayerToMonoLayer L).eval v = L.eval v := by
  funext i
  simp only [MonoLayer.eval, compLayerToMonoLayer, CompLayer.eval]
  split_ifs
  · simp only [MonoGate.eval]; cases v i <;> cases v (L.partner i) <;> rfl
  · simp only [MonoGate.eval]; cases v (L.partner i) <;> cases v i <;> rfl
  · rfl

/-- Exact gate count of `compLayerToMonoLayer L`: `2 * L.size`. -/
theorem compLayerToMonoLayer_gateCount {n : ℕ} (L : CompLayer n) :
    (compLayerToMonoLayer L).gateCount = 2 * L.size := by
  let lo := Finset.univ.filter (fun i : Fin n => i < L.partner i)
  let hi := Finset.univ.filter (fun i : Fin n => L.partner i < i)
  have hdisj : Disjoint lo hi := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; exact lt_asymm h1 h2
  have hcard : lo.card = hi.card := by
    refine Finset.card_bij (fun i _ => L.partner i) ?_ ?_ ?_
    · intro i hi_mem
      simp only [lo, hi, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem ⊢
      rwa [L.involutive i]
    · intro i₁ _ i₂ _ h; exact L.involutive.injective h
    · intro j hj
      refine ⟨L.partner j, ?_, L.involutive j⟩
      simp only [lo, hi, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [L.involutive j]
  have hunion : Finset.univ.filter (fun i : Fin n => (compLayerToMonoLayer L i).isBinary = true) =
      lo ∪ hi := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, lo, hi]
    by_cases h1 : i < L.partner i
    · simp [compLayerToMonoLayer, MonoGate.isBinary, h1]
    · by_cases h2 : L.partner i < i
      · simp [compLayerToMonoLayer, MonoGate.isBinary, h1, h2]
      · simp [compLayerToMonoLayer, MonoGate.isBinary, h1, h2]
  unfold MonoLayer.gateCount
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hcard]
  change lo.card + lo.card = 2 * lo.card
  omega

/-- Compile a comparator network `N : CompNet n` and output wire `out` into a monotone circuit. -/
def compNetToMonoCircuit {n : ℕ} (N : CompNet n) (out : Fin n) : MonoCircuit n where
  layers := N.map compLayerToMonoLayer
  outWire := out

/-- Exact depth preservation of `compNetToMonoCircuit`. -/
@[simp] theorem compNetToMonoCircuit_depth {n : ℕ} (N : CompNet n) (out : Fin n) :
    (compNetToMonoCircuit N out).depth = N.depth := by
  simp [compNetToMonoCircuit, MonoCircuit.depth, CompNet.depth]

/-- Exact gate-count identity of `compNetToMonoCircuit`: `2 * N.size`. -/
theorem compNetToMonoCircuit_gateCount {n : ℕ} (N : CompNet n) (out : Fin n) :
    (compNetToMonoCircuit N out).gateCount = 2 * N.size := by
  induction N with
  | nil => simp [compNetToMonoCircuit, MonoCircuit.gateCount, CompNet.size]
  | cons L rest ih =>
      simp only [compNetToMonoCircuit, MonoCircuit.gateCount, CompNet.size, List.map_cons,
        List.sum_cons, compLayerToMonoLayer_gateCount] at ih ⊢
      omega

/-- Exact Boolean semantics of `compNetToMonoCircuit`: matches `N.eval v out`. -/
theorem compNetToMonoCircuit_eval {n : ℕ} (N : CompNet n) (out : Fin n) (v : Fin n → Bool) :
    (compNetToMonoCircuit N out).eval v = N.eval v out := by
  suffices h : ∀ (M : CompNet n) (u : Fin n → Bool),
      evalMonoLayers (M.map compLayerToMonoLayer) u = M.eval u from
    congrFun (h N v) out
  intro M
  induction M with
  | nil => intro u; rfl
  | cons L rest ih =>
      intro u
      simp only [List.map_cons, evalMonoLayers, List.foldl_cons, compLayerToMonoLayer_eval]
      exact ih (L.eval u)

/-- Hamming weight (number of `true` entries) of a Boolean vector `v : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => v i = true)).card

/-- Symmetric Boolean threshold function `Th_k^n(v) = 1 ↔ k ≤ hammingWeight v`. -/
def thresholdFn (n k : ℕ) (v : Fin n → Bool) : Bool :=
  decide (k ≤ hammingWeight v)

/-- Symmetric Boolean majority function `MAJ_n(v) = Th_{⌊n/2⌋+1}^n(v)`. -/
def majorityFn (n : ℕ) (v : Fin n → Bool) : Bool :=
  thresholdFn n (n / 2 + 1) v

/-- For any monotone Boolean vector `y : Fin n → Bool` with `c` ones (`c = hammingWeight y`),
wire `i` equals `true` iff `n - c ≤ i.val`. -/
theorem monotone_bool_apply_eq_true_iff {n : ℕ} {y : Fin n → Bool} (hmono : Monotone y)
    (i : Fin n) : y i = true ↔ n - hammingWeight y ≤ i.val := by
  set c := hammingWeight y
  have hc_le : c ≤ n := by
    have := Finset.card_le_univ (Finset.univ.filter (fun j : Fin n => y j = true))
    simpa [c, hammingWeight] using this
  constructor
  · intro hyi
    have hsub : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) ⊆
        Finset.univ.filter (fun j : Fin n => y j = true) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hle := hmono (show i ≤ j from hj)
      rw [hyi] at hle
      exact Bool.eq_true_of_true_le hle
    have hcard_ge : n - i.val ≤ c := by
      have hcard_tail : (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)).card = n - i.val := by
        have hbij : (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)).card =
            (Finset.Ico i.val n).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_Ico.mpr ⟨hj, j.isLt⟩
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro x hx
            have hxi := Finset.mem_Ico.mp hx
            exact ⟨⟨x, hxi.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      rw [← hcard_tail]
      exact Finset.card_le_card hsub
    omega
  · intro hge
    by_contra hne
    have hyi : y i = false := Bool.eq_false_iff.mpr hne
    have hsub : Finset.univ.filter (fun j : Fin n => y j = true) ⊆
        Finset.univ.filter (fun j : Fin n => i.val < j.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hle
      have hji : j ≤ i := Nat.le_of_not_lt hle
      have h1 := hmono hji
      rw [hj, hyi] at h1
      exact absurd h1 (by decide)
    have hcard_gt : (Finset.univ.filter (fun j : Fin n => i.val < j.val)).card = n - (i.val + 1) := by
      have hbij : (Finset.univ.filter (fun j : Fin n => i.val < j.val)).card =
          (Finset.Ico (i.val + 1) n).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro x hx
          have hxi := Finset.mem_Ico.mp hx
          exact ⟨⟨x, hxi.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_succ_le hxi.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have hc_lt : c ≤ n - (i.val + 1) := by
      rw [← hcard_gt]
      exact Finset.card_le_card hsub
    have := i.isLt
    omega

/-- Any sorting network `N : CompNet n` computes `Th_k^n` (`1 ≤ k ≤ n`) on output wire `n - k`. -/
theorem sortingNet_eval_threshold {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {N : CompNet n} (hN : IsSortingNet N) (v : Fin n → Bool) :
    N.eval v ⟨n - k, by omega⟩ = thresholdFn n k v := by
  have hmono : Monotone (N.eval v) := hN.eval_monotone v
  have hwt : hammingWeight (N.eval v) = hammingWeight v :=
    N.eval_card_filter_eq v (fun b => b = true)
  apply Bool.eq_iff_iff.mpr
  rw [monotone_bool_apply_eq_true_iff hmono, hwt]
  simp only [thresholdFn, decide_eq_true_eq]
  have hw_le : hammingWeight v ≤ n := by
    have := Finset.card_le_univ (Finset.univ.filter (fun j : Fin n => v j = true))
    simpa [hammingWeight] using this
  omega

/-- AKS monotone `NC¹` circuit computing the symmetric threshold function `Th_k^n` (`1 ≤ k ≤ n`). -/
noncomputable def aksThresholdCircuit (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : MonoCircuit n :=
  compNetToMonoCircuit (aksNet n) ⟨n - k, by omega⟩

/-- AKS monotone `NC¹` circuit computing `MAJ_n` (`n ≥ 1`). -/
noncomputable def aksMajorityCircuit (n : ℕ) (hn : 1 ≤ n) : MonoCircuit n :=
  aksThresholdCircuit n (n / 2 + 1) (by omega) (by omega)

/-- Exact correctness, logarithmic depth, and `O(n log n)` gate count of `aksThresholdCircuit`. -/
theorem aksThresholdCircuit_spec {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (∀ v : Fin n → Bool, (aksThresholdCircuit n k hk1 hkn).eval v = thresholdFn n k v) ∧
    (aksThresholdCircuit n k hk1 hkn).depth ≤ aksDepthConst * (Nat.log 2 n + 1) ∧
    (aksThresholdCircuit n k hk1 hkn).gateCount ≤ aksDepthConst * n * (Nat.log 2 n + 1) := by
  have hn : 1 ≤ n := by omega
  refine ⟨fun v => ?_, ?_, ?_⟩
  · rw [aksThresholdCircuit, compNetToMonoCircuit_eval]
    exact sortingNet_eval_threshold hk1 hkn (aksNet_isSortingNet n) v
  · rw [aksThresholdCircuit, compNetToMonoCircuit_depth]
    exact aksNet_depth_le hn
  · rw [aksThresholdCircuit, compNetToMonoCircuit_gateCount]
    exact aksNet_two_mul_size_le hn

/-- Exact correctness, logarithmic depth, and `O(n log n)` gate count of `aksMajorityCircuit`. -/
theorem aksMajorityCircuit_spec {n : ℕ} (hn : 1 ≤ n) :
    (∀ v : Fin n → Bool, (aksMajorityCircuit n hn).eval v = majorityFn n v) ∧
    (aksMajorityCircuit n hn).depth ≤ aksDepthConst * (Nat.log 2 n + 1) ∧
    (aksMajorityCircuit n hn).gateCount ≤ aksDepthConst * n * (Nat.log 2 n + 1) :=
  aksThresholdCircuit_spec (by omega) (by omega)

/-- **Flagship Theorem 2 (`aks83_monotone_nc1_threshold_and_majority`):**
There exists a universal constant `C > 0` such that for every `n ≥ 1`:
1. every symmetric threshold function `Th_k^n` (`1 ≤ k ≤ n`) is computed by a fan-in-2 monotone
   layered circuit of depth `≤ C * (Nat.log 2 n + 1)` and gate count `≤ C * n * (Nat.log 2 n + 1)`;
2. in particular, `MAJ_n` lies in monotone `NC¹` with `O(log n)` depth and `O(n log n)` gates. -/
theorem aks83_monotone_nc1_threshold_and_majority :
    ∃ C : ℕ, 0 < C ∧
      (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∃ M : MonoCircuit n,
          (∀ v : Fin n → Bool, M.eval v = thresholdFn n k v) ∧
          M.depth ≤ C * (Nat.log 2 n + 1) ∧
          M.gateCount ≤ C * n * (Nat.log 2 n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ M : MonoCircuit n,
          (∀ v : Fin n → Bool, M.eval v = majorityFn n v) ∧
          M.depth ≤ C * (Nat.log 2 n + 1) ∧
          M.gateCount ≤ C * n * (Nat.log 2 n + 1)) := by
  refine ⟨aksDepthConst, aksDepthConst_pos, ?_, ?_⟩
  · intro n k hk1 hkn
    exact ⟨aksThresholdCircuit n k hk1 hkn, aksThresholdCircuit_spec hk1 hkn⟩
  · intro n hn
    exact ⟨aksMajorityCircuit n hn, aksMajorityCircuit_spec hn⟩

/-! ## Section 3: Information-Theoretic Depth & Size Lower Bounds -/

/-- Backward one-layer cone of influence: the input wires of layer `L` that can affect output
wires in `S`. -/
def coneOfLayer {n : ℕ} (L : CompLayer n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ S.image L.partner

/-- Backward cone of influence of a comparator network `N` on output wire set `S`. -/
def coneOfNet {n : ℕ} : CompNet n → Finset (Fin n) → Finset (Fin n)
  | [], S => S
  | L :: rest, S => coneOfLayer L (coneOfNet rest S)

/-- Each layer at most doubles the cone-of-influence cardinality. -/
theorem card_coneOfLayer_le {n : ℕ} (L : CompLayer n) (S : Finset (Fin n)) :
    (coneOfLayer L S).card ≤ 2 * S.card := by
  unfold coneOfLayer
  calc (S ∪ S.image L.partner).card
      ≤ S.card + (S.image L.partner).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * S.card := by omega

/-- Cone-of-influence growth bound: `(coneOfNet N S).card ≤ 2 ^ N.depth * S.card`. -/
theorem card_coneOfNet_le {n : ℕ} (N : CompNet n) (S : Finset (Fin n)) :
    (coneOfNet N S).card ≤ 2 ^ N.depth * S.card := by
  induction N with
  | nil => simp [coneOfNet, CompNet.depth]
  | cons L rest ih =>
      simp only [coneOfNet, CompNet.depth, List.length_cons, Nat.pow_succ]
      calc (coneOfLayer L (coneOfNet rest S)).card
          ≤ 2 * (coneOfNet rest S).card := card_coneOfLayer_le L _
        _ ≤ 2 * (2 ^ rest.length * S.card) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ rest.length * 2 * S.card := by ring

/-- One-layer locality: agreeing on `coneOfLayer L S` implies `L.eval` agrees on `S`. -/
theorem compLayer_eval_eq_on_of_cone {n : ℕ} {α : Type*} [LinearOrder α]
    (L : CompLayer n) (S : Finset (Fin n)) {u v : Fin n → α}
    (h : ∀ i ∈ coneOfLayer L S, u i = v i) :
    ∀ i ∈ S, L.eval u i = L.eval v i := by
  intro i hi
  have hi_cone : i ∈ coneOfLayer L S := Finset.mem_union_left _ hi
  have hp_cone : L.partner i ∈ coneOfLayer L S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem L.partner hi)
  simp only [CompLayer.eval, h i hi_cone, h (L.partner i) hp_cone]

/-- Multi-layer locality: agreeing on `coneOfNet N S` implies `N.eval` agrees on `S`. -/
theorem compNet_eval_eq_on_of_cone {n : ℕ} {α : Type*} [LinearOrder α]
    (N : CompNet n) (S : Finset (Fin n)) {u v : Fin n → α}
    (h : ∀ i ∈ coneOfNet N S, u i = v i) :
    ∀ i ∈ S, N.eval u i = N.eval v i := by
  induction N generalizing u v with
  | nil =>
      intro i hi
      exact h i hi
  | cons L rest ih =>
      simp only [coneOfNet] at h
      have hL := compLayer_eval_eq_on_of_cone L (coneOfNet rest S) h
      exact ih hL

/-- **Information-Theoretic Depth Lower Bound (`sortingNet_depth_lower_bound`):**
Every sorting network `N : CompNet n` on `n ≥ 1` wires satisfies `n ≤ 2 ^ N.depth`, and therefore
`Nat.clog 2 n ≤ N.depth` and `Nat.log 2 n ≤ N.depth`. -/
theorem sortingNet_depth_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {N : CompNet n} (hN : IsSortingNet N) :
    n ≤ 2 ^ N.depth ∧ Nat.clog 2 n ≤ N.depth ∧ Nat.log 2 n ≤ N.depth := by
  have hpow : n ≤ 2 ^ N.depth := by
    by_contra hlt
    have hlt' : 2 ^ N.depth < n := not_le.mp hlt
    let i0 : Fin n := ⟨0, by omega⟩
    let C := coneOfNet N {i0}
    have hC_card : C.card < n := by
      have h1 := card_coneOfNet_le N {i0}
      simp only [Finset.card_singleton, mul_one] at h1
      exact lt_of_le_of_lt h1 hlt'
    have hne_univ : C ≠ Finset.univ := by
      intro heq
      rw [heq, Finset.card_univ, Fintype.card_fin] at hC_card
      exact lt_irrefl n hC_card
    have hssub : C ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne_univ
    rcases Finset.exists_of_ssubset hssub with ⟨j0, _, hj0_not⟩
    let u : Fin n → Bool := fun _ => true
    let v : Fin n → Bool := fun i => decide (i ≠ j0)
    have hagree : ∀ i ∈ C, u i = v i := by
      intro i hi
      have hne : i ≠ j0 := fun heq => hj0_not (heq ▸ hi)
      simp [u, v, hne]
    have heq0 : N.eval u i0 = N.eval v i0 :=
      compNet_eval_eq_on_of_cone N {i0} hagree i0 (Finset.mem_singleton_self i0)
    have hu0 : N.eval u i0 = true := by
      have hfix := N.eval_of_monotone (v := u) (fun _ _ _ => le_refl true)
      rw [congrFun hfix i0]
    have hv0 : N.eval v i0 = false := by
      have hmono := hN.eval_monotone v
      by_contra hne
      have htrue : N.eval v i0 = true := Bool.eq_true_of_not_eq_false hne
      have hall : ∀ i : Fin n, N.eval v i = true := fun i =>
        Bool.eq_true_of_true_le (htrue ▸ hmono (show i0 ≤ i from Nat.zero_le _))
      have hwt := N.eval_card_filter_eq v (fun b => b = true)
      have hlhs : (Finset.univ.filter (fun i : Fin n => N.eval v i = true)).card = n := by
        have : Finset.univ.filter (fun i : Fin n => N.eval v i = true) = Finset.univ := by
          ext i; simp [hall i]
        rw [this, Finset.card_univ, Fintype.card_fin]
      rw [hlhs] at hwt
      have hj0_not_mem : j0 ∉ Finset.univ.filter (fun i : Fin n => v i = true) := by
        simp [v]
      have hlt_n : (Finset.univ.filter (fun i : Fin n => v i = true)).card < n := by
        have hss : Finset.univ.filter (fun i : Fin n => v i = true) ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr fun heq => by
            have hmem : j0 ∈ Finset.univ := Finset.mem_univ j0
            rw [← heq] at hmem
            exact hj0_not_mem hmem
        simpa [Fintype.card_fin] using Finset.card_lt_card hss
      omega
    rw [hu0, hv0] at heq0
    exact Bool.noConfusion heq0
  refine ⟨hpow, (Nat.clog_le_iff_le_pow (by omega)).mpr hpow, ?_⟩
  by_contra hlt
  have hge : N.depth + 1 ≤ Nat.log 2 n := by omega
  have h1 : 2 ^ (N.depth + 1) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by omega) hge
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  rw [Nat.pow_succ] at h1
  have hpos : 0 < 2 ^ N.depth := Nat.pos_of_ne_zero (by positivity)
  omega

/-- One-layer fiber bound: the preimage of any fixed output vector `y` under `L.eval` has size
at most `2 ^ L.size` (since the swap bit at each comparator `i < L.partner i` uniquely reconstructs
the input vector from `y`). -/
theorem compLayer_fiber_card_le {n : ℕ} {α : Type*} [LinearOrder α] [DecidableEq α]
    (L : CompLayer n) (S : Finset (Fin n → α)) (y : Fin n → α)
    (hS : ∀ u ∈ S, L.eval u = y) :
    S.card ≤ 2 ^ L.size := by
  let idxSet := Finset.univ.filter (fun i : Fin n => i < L.partner i)
  let bits : (Fin n → α) → (idxSet → Bool) :=
    fun u i => decide (u (L.partner i.val) < u i.val)
  have hinj : Set.InjOn bits S := by
    intro u₁ hu₁ u₂ hu₂ hbits
    have hev1 : L.eval u₁ = y := hS u₁ hu₁
    have hev2 : L.eval u₂ = y := hS u₂ hu₂
    funext i
    have hevi : L.eval u₁ i = L.eval u₂ i := by rw [hev1, hev2]
    have hevp : L.eval u₁ (L.partner i) = L.eval u₂ (L.partner i) := by rw [hev1, hev2]
    by_cases hlt : i < L.partner i
    · have him : i ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      have hb : decide (u₁ (L.partner i) < u₁ i) = decide (u₂ (L.partner i) < u₂ i) :=
        congrFun hbits ⟨i, him⟩
      have h1 : L.eval u₁ i = min (u₁ i) (u₁ (L.partner i)) := by
        simp [CompLayer.eval, hlt]
      have h2 : L.eval u₂ i = min (u₂ i) (u₂ (L.partner i)) := by
        simp [CompLayer.eval, hlt]
      have h1p : L.eval u₁ (L.partner i) = max (u₁ i) (u₁ (L.partner i)) := by
        simp [CompLayer.eval, L.involutive i, lt_asymm hlt, hlt]
      have h2p : L.eval u₂ (L.partner i) = max (u₂ i) (u₂ (L.partner i)) := by
        simp [CompLayer.eval, L.involutive i, lt_asymm hlt, hlt]
      by_cases hsw : u₁ (L.partner i) < u₁ i
      · have hsw2 : u₂ (L.partner i) < u₂ i := by
          rw [decide_eq_true hsw] at hb
          exact of_decide_eq_true hb.symm
        rw [h1p, h2p, max_eq_left (le_of_lt hsw), max_eq_left (le_of_lt hsw2)] at hevp
        exact hevp
      · have hle1 : u₁ i ≤ u₁ (L.partner i) := not_lt.mp hsw
        have hle2 : u₂ i ≤ u₂ (L.partner i) := by
          rw [decide_eq_false hsw] at hb
          exact not_lt.mp (of_decide_eq_false hb.symm)
        rw [h1, h2, min_eq_left hle1, min_eq_left hle2] at hevi
        exact hevi
    · by_cases hgt : L.partner i < i
      · set j := L.partner i
        have hji : L.partner j = i := L.involutive i
        have hjm : j ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hji]; exact hgt⟩
        have hb : decide (u₁ i < u₁ j) = decide (u₂ i < u₂ j) := by
          have := congrFun hbits ⟨j, hjm⟩
          simpa [bits, hji] using this
        have h1 : L.eval u₁ i = max (u₁ j) (u₁ i) := by
          simp [CompLayer.eval, hlt, hgt, j]
        have h2 : L.eval u₂ i = max (u₂ j) (u₂ i) := by
          simp [CompLayer.eval, hlt, hgt, j]
        have h1p : L.eval u₁ j = min (u₁ j) (u₁ i) := by
          simp [CompLayer.eval, hji, hgt]
        have h2p : L.eval u₂ j = min (u₂ j) (u₂ i) := by
          simp [CompLayer.eval, hji, hgt]
        by_cases hsw : u₁ i < u₁ j
        · have hsw2 : u₂ i < u₂ j := by
            rw [decide_eq_true hsw] at hb
            exact of_decide_eq_true hb.symm
          rw [h1p, h2p, min_eq_right (le_of_lt hsw), min_eq_right (le_of_lt hsw2)] at hevp
          exact hevp
        · have hle1 : u₁ j ≤ u₁ i := not_lt.mp hsw
          have hle2 : u₂ j ≤ u₂ i := by
            rw [decide_eq_false hsw] at hb
            exact not_lt.mp (of_decide_eq_false hb.symm)
          rw [h1, h2, max_eq_right hle1, max_eq_right hle2] at hevi
          exact hevi
      · have h1 : L.eval u₁ i = u₁ i := by simp [CompLayer.eval, hlt, hgt]
        have h2 : L.eval u₂ i = u₂ i := by simp [CompLayer.eval, hlt, hgt]
        rw [h1, h2] at hevi
        exact hevi
  have hcard_le : S.card ≤ (Finset.univ : Finset (idxSet → Bool)).card :=
    Finset.card_le_card_of_injOn bits (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard_le
  exact hcard_le

/-- Multi-layer fiber bound: any finite set `S` of input vectors mapped by `N : CompNet n` to the
same output vector has cardinality at most `2 ^ N.size`. -/
theorem compNet_fiber_card_le {n : ℕ} {α : Type*} [LinearOrder α] [DecidableEq α]
    (N : CompNet n) (S : Finset (Fin n → α)) (y : Fin n → α)
    (hS : ∀ u ∈ S, N.eval u = y) :
    S.card ≤ 2 ^ N.size := by
  induction N generalizing S with
  | nil =>
      by_cases hemp : S = ∅
      · subst hemp; simp
      · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨u0, hu0⟩
        have hsub : S ⊆ {u0} := by
          intro u hu
          rw [Finset.mem_singleton]
          have h1 := hS u hu
          have h2 := hS u0 hu0
          simp only [CompNet.eval_nil] at h1 h2
          exact h1.trans h2.symm
        simpa [CompNet.size] using Finset.card_le_card hsub
  | cons L rest ih =>
      let T := S.image L.eval
      have hT : ∀ z ∈ T, CompNet.eval rest z = y := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
        simpa [CompNet.eval_cons] using hS u hu
      have hT_card : T.card ≤ 2 ^ CompNet.size rest := ih T hT
      have hpart : S.card = ∑ z ∈ T, (S.filter (fun u => L.eval u = z)).card := by
        symm
        rw [← Finset.card_biUnion]
        · congr 1
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_image]
          constructor
          · rintro ⟨_, _, hu, _⟩; exact hu
          · intro hu; exact ⟨L.eval u, ⟨u, hu, rfl⟩, hu, rfl⟩
        · intro z₁ _ z₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_filter]
          intro u _ h1 h2
          exact hne (h1.symm.trans h2)
      have hfib : ∀ z ∈ T, (S.filter (fun u => L.eval u = z)).card ≤ 2 ^ L.size := fun z _ =>
        compLayer_fiber_card_le L (S.filter (fun u => L.eval u = z)) z
          (fun u hu => (Finset.mem_filter.mp hu).2)
      calc S.card
          = ∑ z ∈ T, (S.filter (fun u => L.eval u = z)).card := hpart
        _ ≤ ∑ _z ∈ T, 2 ^ L.size := Finset.sum_le_sum hfib
        _ = T.card * 2 ^ L.size := by rw [Finset.sum_const]; simp
        _ ≤ 2 ^ CompNet.size rest * 2 ^ L.size := Nat.mul_le_mul_right _ hT_card
        _ = 2 ^ CompNet.size (L :: rest) := by
            simp only [CompNet.size, List.map_cons, List.sum_cons, Nat.pow_add, mul_comm]

/-- Elementary factorial lower bound: `a ^ b ≤ (a + b)!` for all `a, b : ℕ`. -/
theorem pow_le_factorial_add (a b : ℕ) : a ^ b ≤ Nat.factorial (a + b) := by
  induction b with
  | zero =>
      simp only [pow_zero, add_zero]
      exact Nat.factorial_pos a
  | succ b ih =>
      rw [Nat.pow_succ, show a + (b + 1) = (a + b) + 1 by omega, Nat.factorial_succ,
        mul_comm (a + b + 1)]
      exact Nat.mul_le_mul ih (by omega)

/-- **Information-Theoretic Comparison Size Lower Bound (`sortingNet_size_lower_bound`):**
Every sorting network `N : CompNet n` satisfies `Nat.factorial n ≤ 2 ^ N.size`, and for every
`n ≥ 2`, `(n / 2) * Nat.log 2 (n / 2) ≤ N.size`. -/
theorem sortingNet_size_lower_bound {n : ℕ} {N : CompNet n} (hN : IsSortingNet N) :
    Nat.factorial n ≤ 2 ^ N.size ∧
    (2 ≤ n → (n / 2) * Nat.log 2 (n / 2) ≤ N.size) := by
  let S : Finset (Fin n → Fin n) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n))
  have hS_eval : ∀ u ∈ S, N.eval u = id := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨σ, _, rfl⟩
    exact (sortingNet_iff_eval_perm_eq_id N).mp hN σ
  have hS_card : S.card = Nat.factorial n := by
    rw [Finset.card_image_of_injective _ DFunLike.coe_injective, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
  have hfact : Nat.factorial n ≤ 2 ^ N.size := by
    rw [← hS_card]
    exact compNet_fiber_card_le N S id hS_eval
  refine ⟨hfact, fun hn2 => ?_⟩
  have hpow_le : 2 ^ ((n / 2) * Nat.log 2 (n / 2)) ≤ 2 ^ N.size := by
    have hlog : 2 ^ Nat.log 2 (n / 2) ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ ((n / 2) * Nat.log 2 (n / 2))
        = (2 ^ Nat.log 2 (n / 2)) ^ (n / 2) := by rw [mul_comm, Nat.pow_mul]
      _ ≤ (n / 2) ^ (n / 2) := Nat.pow_le_pow_left hlog (n / 2)
      _ ≤ Nat.factorial (n / 2 + n / 2) := pow_le_factorial_add (n / 2) (n / 2)
      _ ≤ Nat.factorial n := Nat.factorial_le (by omega)
      _ ≤ 2 ^ N.size := hfact
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le

/-- **Flagship Theorem 3 (`aks83_comparison_lower_bound_tightness`):**
Every sorting network `N : CompNet n` meets the unconditional information-theoretic lower bounds
`Nat.log 2 n ≤ N.depth` (for `n ≥ 1`), `Nat.factorial n ≤ 2 ^ N.size`, and
`(n / 2) * Nat.log 2 (n / 2) ≤ N.size` (for `n ≥ 2`), while `aksNet n` simultaneously matches both
asymptotically with depth `≤ aksDepthConst * (Nat.log 2 n + 1)` and size
`≤ aksSizeConst * n * (Nat.log 2 n + 1)`. -/
theorem aks83_comparison_lower_bound_tightness :
    (∀ (n : ℕ) (N : CompNet n), 1 ≤ n → IsSortingNet N →
      n ≤ 2 ^ N.depth ∧ Nat.clog 2 n ≤ N.depth ∧ Nat.log 2 n ≤ N.depth) ∧
    (∀ (n : ℕ) (N : CompNet n), IsSortingNet N →
      Nat.factorial n ≤ 2 ^ N.size ∧ (2 ≤ n → (n / 2) * Nat.log 2 (n / 2) ≤ N.size)) ∧
    (∀ n : ℕ, 1 ≤ n →
      IsSortingNet (aksNet n) ∧
      (aksNet n).depth ≤ aksDepthConst * (Nat.log 2 n + 1) ∧
      (aksNet n).size ≤ aksSizeConst * n * (Nat.log 2 n + 1)) :=
  ⟨fun _ _ hn hN => sortingNet_depth_lower_bound hn hN,
   fun _ _ hN => sortingNet_size_lower_bound hN,
   fun n hn => ⟨aksNet_isSortingNet n, aksNet_depth_le hn, aksNet_size_le hn⟩⟩

/-! ## Section 4: Concrete Kernel-Verified Witnesses -/

/-- Layer 1 of the optimal 4-wire sorting network: comparators `(0, 1)` and `(2, 3)`. -/
def sortLayer4_1 : CompLayer 4 where
  partner := fun i => match i.val with
    | 0 => ⟨1, by omega⟩ | 1 => ⟨0, by omega⟩
    | 2 => ⟨3, by omega⟩ | _ => ⟨2, by omega⟩
  involutive := by intro i; fin_cases i <;> rfl

/-- Layer 2 of the optimal 4-wire sorting network: comparators `(0, 2)` and `(1, 3)`. -/
def sortLayer4_2 : CompLayer 4 where
  partner := fun i => match i.val with
    | 0 => ⟨2, by omega⟩ | 2 => ⟨0, by omega⟩
    | 1 => ⟨3, by omega⟩ | _ => ⟨1, by omega⟩
  involutive := by intro i; fin_cases i <;> rfl

/-- Layer 3 of the optimal 4-wire sorting network: comparator `(1, 2)`. -/
def sortLayer4_3 : CompLayer 4 where
  partner := fun i => match i.val with
    | 1 => ⟨2, by omega⟩ | 2 => ⟨1, by omega⟩
    | _ => i
  involutive := by intro i; fin_cases i <;> rfl

/-- Optimal 4-wire sorting network of depth `3` and `5` comparators. -/
def sortNet4 : CompNet 4 := [sortLayer4_1, sortLayer4_2, sortLayer4_3]

/-- Exact depth (`3`) and comparator count (`5`) of `sortNet4`. -/
theorem sortNet4_depth_size : sortNet4.depth = 3 ∧ sortNet4.size = 5 := by
  constructor
  · rfl
  · decide

/-- Kernel-verified sorting correctness of `sortNet4` (via Knuth's Zero–One Principle). -/
theorem sortNet4_isSortingNet : IsSortingNet sortNet4 := by
  rw [knuth_zero_one_principle]
  intro v
  have hdec : ∀ (b0 b1 b2 b3 : Bool) (i j : Fin 4), i ≤ j →
      sortNet4.eval (fun k : Fin 4 => match k.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) i ≤
      sortNet4.eval (fun k : Fin 4 => match k.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) j := by
    decide
  have hv : v = fun i : Fin 4 => match i.val with
      | 0 => v 0 | 1 => v 1 | 2 => v 2 | _ => v 3 := by
    funext i; fin_cases i <;> rfl
  rw [hv]
  exact hdec (v 0) (v 1) (v 2) (v 3)

/-- Layer 1 of the 8-wire Batcher odd-even sorting network: `(0,1),(2,3),(4,5),(6,7)`. -/
def sortLayer8_1 : CompLayer 8 where
  partner := fun i => match i.val with
    | 0 => ⟨1, by omega⟩ | 1 => ⟨0, by omega⟩
    | 2 => ⟨3, by omega⟩ | 3 => ⟨2, by omega⟩
    | 4 => ⟨5, by omega⟩ | 5 => ⟨4, by omega⟩
    | 6 => ⟨7, by omega⟩ | _ => ⟨6, by omega⟩
  involutive := by intro i; fin_cases i <;> rfl

/-- Layer 2 of the 8-wire Batcher odd-even sorting network: `(0,2),(1,3),(4,6),(5,7)`. -/
def sortLayer8_2 : CompLayer 8 where
  partner := fun i => match i.val with
    | 0 => ⟨2, by omega⟩ | 2 => ⟨0, by omega⟩
    | 1 => ⟨3, by omega⟩ | 3 => ⟨1, by omega⟩
    | 4 => ⟨6, by omega⟩ | 6 => ⟨4, by omega⟩
    | 5 => ⟨7, by omega⟩ | _ => ⟨5, by omega⟩
  involutive := by intro i; fin_cases i <;> rfl

/-- Layer 3 of the 8-wire Batcher odd-even sorting network: `(1,2),(5,6)`. -/
def sortLayer8_3 : CompLayer 8 where
  partner := fun i => match i.val with
    | 1 => ⟨2, by omega⟩ | 2 => ⟨1, by omega⟩
    | 5 => ⟨6, by omega⟩ | 6 => ⟨5, by omega⟩
    | _ => i
  involutive := by intro i; fin_cases i <;> rfl

/-- Layer 4 of the 8-wire Batcher odd-even sorting network: `(0,4),(1,5),(2,6),(3,7)`. -/
def sortLayer8_4 : CompLayer 8 where
  partner := fun i => match i.val with
    | 0 => ⟨4, by omega⟩ | 4 => ⟨0, by omega⟩
    | 1 => ⟨5, by omega⟩ | 5 => ⟨1, by omega⟩
    | 2 => ⟨6, by omega⟩ | 6 => ⟨2, by omega⟩
    | 3 => ⟨7, by omega⟩ | _ => ⟨3, by omega⟩
  involutive := by intro i; fin_cases i <;> rfl

/-- Layer 5 of the 8-wire Batcher odd-even sorting network: `(2,4),(3,5)`. -/
def sortLayer8_5 : CompLayer 8 where
  partner := fun i => match i.val with
    | 2 => ⟨4, by omega⟩ | 4 => ⟨2, by omega⟩
    | 3 => ⟨5, by omega⟩ | 5 => ⟨3, by omega⟩
    | _ => i
  involutive := by intro i; fin_cases i <;> rfl

/-- Layer 6 of the 8-wire Batcher odd-even sorting network: `(1,2),(3,4),(5,6)`. -/
def sortLayer8_6 : CompLayer 8 where
  partner := fun i => match i.val with
    | 1 => ⟨2, by omega⟩ | 2 => ⟨1, by omega⟩
    | 3 => ⟨4, by omega⟩ | 4 => ⟨3, by omega⟩
    | 5 => ⟨6, by omega⟩ | 6 => ⟨5, by omega⟩
    | _ => i
  involutive := by intro i; fin_cases i <;> rfl

/-- Batcher's 8-wire odd-even mergesort network of depth `6` and `19` comparators. -/
def sortNet8 : CompNet 8 :=
  [sortLayer8_1, sortLayer8_2, sortLayer8_3, sortLayer8_4, sortLayer8_5, sortLayer8_6]

/-- Exact depth (`6`) and comparator count (`19`) of `sortNet8`. -/
theorem sortNet8_depth_size : sortNet8.depth = 6 ∧ sortNet8.size = 19 := by
  constructor
  · rfl
  · decide

/-- Prefix of `sortNet8` sorting the two 4-wire halves independently. -/
private def sortNet8Prefix : CompNet 8 := [sortLayer8_1, sortLayer8_2, sortLayer8_3]

/-- Merge suffix of `sortNet8` merging two sorted 4-wire halves. -/
private def sortNet8Merge : CompNet 8 := [sortLayer8_4, sortLayer8_5, sortLayer8_6]

/-- Kernel-verified sorting correctness of `sortNet8` (via half-sorting and a 25-state kernel
`decide` merge check). -/
theorem sortNet8_isSortingNet : IsSortingNet sortNet8 := by
  rw [knuth_zero_one_principle]
  intro v
  have hsplit : sortNet8 = sortNet8Prefix ++ sortNet8Merge := rfl
  rw [hsplit, CompNet.eval_append]
  set u := sortNet8Prefix.eval v
  -- First half of u agrees with sortNet4.eval on [0..3], second half with sortNet4.eval on [4..7].
  have hfirst : ∀ i : Fin 4, u ⟨i.val, by omega⟩ =
      sortNet4.eval (fun j : Fin 4 => v ⟨j.val, by omega⟩) i := by
    have hL1 : ∀ (x : Fin 8 → Bool) (i : Fin 4),
        sortLayer8_1.eval x ⟨i.val, by omega⟩ =
          sortLayer4_1.eval (fun j : Fin 4 => x ⟨j.val, by omega⟩) i := by
      intro x i; fin_cases i <;> rfl
    have hL2 : ∀ (x : Fin 8 → Bool) (i : Fin 4),
        sortLayer8_2.eval x ⟨i.val, by omega⟩ =
          sortLayer4_2.eval (fun j : Fin 4 => x ⟨j.val, by omega⟩) i := by
      intro x i; fin_cases i <;> rfl
    have hL3 : ∀ (x : Fin 8 → Bool) (i : Fin 4),
        sortLayer8_3.eval x ⟨i.val, by omega⟩ =
          sortLayer4_3.eval (fun j : Fin 4 => x ⟨j.val, by omega⟩) i := by
      intro x i; fin_cases i <;> rfl
    intro i
    simp only [u, sortNet8Prefix, sortNet4, CompNet.eval_cons, CompNet.eval_nil]
    rw [hL3]
    congr 1
    funext j
    rw [hL2]
    congr 1
    funext k
    exact hL1 v k
  have hsecond : ∀ i : Fin 4, u ⟨i.val + 4, by omega⟩ =
      sortNet4.eval (fun j : Fin 4 => v ⟨j.val + 4, by omega⟩) i := by
    have hL1 : ∀ (x : Fin 8 → Bool) (i : Fin 4),
        sortLayer8_1.eval x ⟨i.val + 4, by omega⟩ =
          sortLayer4_1.eval (fun j : Fin 4 => x ⟨j.val + 4, by omega⟩) i := by
      intro x i; fin_cases i <;> rfl
    have hL2 : ∀ (x : Fin 8 → Bool) (i : Fin 4),
        sortLayer8_2.eval x ⟨i.val + 4, by omega⟩ =
          sortLayer4_2.eval (fun j : Fin 4 => x ⟨j.val + 4, by omega⟩) i := by
      intro x i; fin_cases i <;> rfl
    have hL3 : ∀ (x : Fin 8 → Bool) (i : Fin 4),
        sortLayer8_3.eval x ⟨i.val + 4, by omega⟩ =
          sortLayer4_3.eval (fun j : Fin 4 => x ⟨j.val + 4, by omega⟩) i := by
      intro x i; fin_cases i <;> rfl
    intro i
    simp only [u, sortNet8Prefix, sortNet4, CompNet.eval_cons, CompNet.eval_nil]
    rw [hL3]
    congr 1
    funext j
    rw [hL2]
    congr 1
    funext k
    exact hL1 v k
  have hm1 : Monotone (fun i : Fin 4 => u ⟨i.val, by omega⟩) := by
    have heq : (fun i : Fin 4 => u ⟨i.val, by omega⟩) =
        sortNet4.eval (fun j : Fin 4 => v ⟨j.val, by omega⟩) := funext hfirst
    rw [heq]
    exact sortNet4_isSortingNet.eval_monotone _
  have hm2 : Monotone (fun i : Fin 4 => u ⟨i.val + 4, by omega⟩) := by
    have heq : (fun i : Fin 4 => u ⟨i.val + 4, by omega⟩) =
        sortNet4.eval (fun j : Fin 4 => v ⟨j.val + 4, by omega⟩) := funext hsecond
    rw [heq]
    exact sortNet4_isSortingNet.eval_monotone _
  -- Parameterize any two sorted 4-bit halves by their Hamming weights a, b ∈ Fin 5!
  let a : Fin 5 := ⟨hammingWeight (fun i : Fin 4 => u ⟨i.val, by omega⟩), by
    have hle := Finset.card_le_univ (Finset.univ.filter (fun i : Fin 4 => u ⟨i.val, by omega⟩ = true))
    simp only [Fintype.card_fin] at hle
    exact Nat.lt_succ_of_le hle⟩
  let b : Fin 5 := ⟨hammingWeight (fun i : Fin 4 => u ⟨i.val + 4, by omega⟩), by
    have hle := Finset.card_le_univ (Finset.univ.filter (fun i : Fin 4 => u ⟨i.val + 4, by omega⟩ = true))
    simp only [Fintype.card_fin] at hle
    exact Nat.lt_succ_of_le hle⟩
  have hu_eq : u = fun i : Fin 8 =>
      if i.val < 4 then decide (4 - a.val ≤ i.val)
      else decide (4 - b.val ≤ i.val - 4) := by
    funext i
    by_cases hlt : i.val < 4
    · simp only [hlt, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact monotone_bool_apply_eq_true_iff hm1 ⟨i.val, hlt⟩
    · simp only [hlt, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      have hidx : (⟨(i.val - 4) + 4, by omega⟩ : Fin 8) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_lt hlt))
      have := monotone_bool_apply_eq_true_iff hm2 ⟨i.val - 4, by omega⟩
      simpa [hidx] using this
  rw [hu_eq]
  have hmerge : ∀ (x y : Fin 5) (i j : Fin 8), i ≤ j →
      sortNet8Merge.eval (fun k : Fin 8 =>
        if k.val < 4 then decide (4 - x.val ≤ k.val) else decide (4 - y.val ≤ k.val - 4)) i ≤
      sortNet8Merge.eval (fun k : Fin 8 =>
        if k.val < 4 then decide (4 - x.val ≤ k.val) else decide (4 - y.val ≤ k.val - 4)) j := by
    decide
  exact hmerge a b

/-- Cyclic shift permutation `x ↦ (x + shift) % s` on `Fin s` (used for explicit `K_{s,s}`
matching-decomposed halver witnesses). -/
def cyclicShiftPerm (s : ℕ) (shift : Fin s) : Equiv.Perm (Fin s) where
  toFun x := ⟨(x.val + shift.val) % s, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h; subst h; exact Fin.elim0 shift))⟩
  invFun y := ⟨(y.val + s - shift.val) % s, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h; subst h; exact Fin.elim0 shift))⟩
  left_inv x := by
    apply Fin.ext
    have hs : 0 < s := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 shift)
    have hx := x.isLt; have hsh := shift.isLt
    change ((x.val + shift.val) % s + s - shift.val) % s = x.val
    by_cases hlt : x.val + shift.val < s
    · rw [Nat.mod_eq_of_lt hlt, show x.val + shift.val + s - shift.val = x.val + s by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have hmod : (x.val + shift.val) % s = x.val + shift.val - s := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show x.val + shift.val - s + s - shift.val = x.val by omega, Nat.mod_eq_of_lt hx]
  right_inv y := by
    apply Fin.ext
    have hs : 0 < s := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 shift)
    have hy := y.isLt; have hsh := shift.isLt
    change ((y.val + s - shift.val) % s + shift.val) % s = y.val
    by_cases hle : shift.val ≤ y.val
    · have hmod : (y.val + s - shift.val) % s = y.val - shift.val := by
        rw [show y.val + s - shift.val = (y.val - shift.val) + s by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show y.val - shift.val + shift.val = y.val by omega, Nat.mod_eq_of_lt hy]
    · have hlt_mod : y.val + s - shift.val < s := by omega
      rw [Nat.mod_eq_of_lt hlt_mod,
        show y.val + s - shift.val + shift.val = y.val + s by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hy]

/-- Complete bipartite `K_{s,s}` matching halver on `2 * s` wires (depth `s`, size `s ^ 2`),
which is an exact `0`-error halver (`IsEpsHalver r` for EVERY `r ≥ 1`)! -/
def completeHalverNet (s : ℕ) : CompNet (2 * s) :=
  matchingHalverNet (cyclicShiftPerm s)

/-- Exact depth (`s`) and size (`s * s`) of `completeHalverNet s`. -/
theorem completeHalverNet_depth_size (s : ℕ) :
    (completeHalverNet s).depth = s ∧ (completeHalverNet s).size = s * s :=
  ⟨matchingHalverNet_depth _, matchingHalverNet_size _⟩

/-- `completeHalverNet s` is a valid `r`-halver for EVERY `r ≥ 1` (exact `0`-halver!). -/
theorem completeHalverNet_isEpsHalver (s r : ℕ) (_hr : 1 ≤ r) :
    IsEpsHalver r (completeHalverNet s) := by
  refine matchingExpander_to_eps_halver (r := r) (π := cyclicShiftPerm s) ⟨?_, ?_⟩
  · intro T hlt
    by_cases hne : T = ∅
    · subst hne; simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨b0, hb0⟩
      have hfull : leftNbr (cyclicShiftPerm s) T = Finset.univ := by
        ext a
        simp only [leftNbr, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        let sh : Fin s := ⟨(b0.val + s - a.val) % s, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
          intro h; subst h; exact Fin.elim0 b0))⟩
        refine ⟨sh, ?_⟩
        have heq : cyclicShiftPerm s sh a = b0 := by
          apply Fin.ext
          have ha := a.isLt; have hb := b0.isLt
          change (a.val + (b0.val + s - a.val) % s) % s = b0.val
          by_cases hle : a.val ≤ b0.val
          · have hm : (b0.val + s - a.val) % s = b0.val - a.val := by
              rw [show b0.val + s - a.val = (b0.val - a.val) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm, show a.val + (b0.val - a.val) = b0.val by omega, Nat.mod_eq_of_lt hb]
          · have hlt_m : b0.val + s - a.val < s := by omega
            rw [Nat.mod_eq_of_lt hlt_m,
              show a.val + (b0.val + s - a.val) = b0.val + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hb]
        rwa [heq]
      rw [hfull, Finset.card_univ, Fintype.card_fin] at hlt
      have : 0 < T.card := Finset.card_pos.mpr ⟨b0, hb0⟩
      omega
  · intro S hlt
    by_cases hne : S = ∅
    · subst hne; simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨a0, ha0⟩
      have hfull : rightNbr (cyclicShiftPerm s) S = Finset.univ := by
        ext b
        simp only [rightNbr, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        let sh : Fin s := ⟨(b.val + s - a0.val) % s, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
          intro h; subst h; exact Fin.elim0 a0))⟩
        refine ⟨sh, ?_⟩
        have heq : (cyclicShiftPerm s sh).symm b = a0 := by
          apply Fin.ext
          have ha := a0.isLt; have hb := b.isLt
          change (b.val + s - (b.val + s - a0.val) % s) % s = a0.val
          by_cases hle : a0.val ≤ b.val
          · have hm : (b.val + s - a0.val) % s = b.val - a0.val := by
              rw [show b.val + s - a0.val = (b.val - a0.val) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm, show b.val + s - (b.val - a0.val) = a0.val + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ha]
          · have hlt_m : b.val + s - a0.val < s := by omega
            rw [Nat.mod_eq_of_lt hlt_m,
              show b.val + s - (b.val + s - a0.val) = a0.val by omega, Nat.mod_eq_of_lt ha]
        rwa [heq]
      rw [hfull, Finset.card_univ, Fintype.card_fin] at hlt
      have : 0 < S.card := Finset.card_pos.mpr ⟨a0, ha0⟩
      omega

/-- Explicit kernel-verified `ε`-halver witness on `n = 4` wires (`s = 2`, depth `2`, size `4`). -/
def halverNet4 : CompNet (2 * 2) := completeHalverNet 2

/-- Explicit kernel-verified `ε`-halver witness on `n = 8` wires (`s = 4`, depth `4`, size `16`). -/
def halverNet8 : CompNet (2 * 4) := completeHalverNet 4

/-- Concrete kernel-verified witnesses summary: optimal `n = 4` sorter, `n = 8` Batcher odd-even
sorter, and explicit `n = 4, 8` halvers for every `r ≥ 1`. -/
theorem concrete_sorting_and_halver_witnesses :
    (IsSortingNet sortNet4 ∧ sortNet4.depth = 3 ∧ sortNet4.size = 5) ∧
    (IsSortingNet sortNet8 ∧ sortNet8.depth = 6 ∧ sortNet8.size = 19) ∧
    (halverNet4.depth = 2 ∧ halverNet4.size = 4 ∧ ∀ r ≥ 1, IsEpsHalver r halverNet4) ∧
    (halverNet8.depth = 4 ∧ halverNet8.size = 16 ∧ ∀ r ≥ 1, IsEpsHalver r halverNet8) :=
  ⟨⟨sortNet4_isSortingNet, sortNet4_depth_size⟩,
   ⟨sortNet8_isSortingNet, sortNet8_depth_size⟩,
   ⟨(completeHalverNet_depth_size 2).1, (completeHalverNet_depth_size 2).2,
     fun r hr => completeHalverNet_isEpsHalver 2 r hr⟩,
   ⟨(completeHalverNet_depth_size 4).1, (completeHalverNet_depth_size 4).2,
     fun r hr => completeHalverNet_isEpsHalver 4 r hr⟩⟩

end PNP.AKS83LogDepthSortingTheorem
