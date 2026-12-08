/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HiddenPointerChasingMultipassLBCore

/-!
# Formal Refutation and Vacuity Audit of Broken Streaming Lower-Bound Hypotheses

This module audits all seven graph-streaming lower-bound hypothesis interfaces defined in
`PNP.HiddenPointerChasingMultipassLBCore`, `PNP.RuzsaSzemerediEdgeArrivalMatchingCore`, and
`PNP.BooleanHiddenHypermatchingAndMaxCutLBCore`, cleanly separating **vacuously `True`**
definitions from **constructively refutable** definitions over the untouched constructors
`RandMultiPassStreamAlgo` and `RandOnePassStreamAlgo`:

1. **Untouched Vacuity Equivalences (Unrefutable As Written):**
   - `MultiPassHPCSpaceExponentHypothesis c ↔ 0 < c`: quantifies `target : Fin n` inside
     `∀ A`, forcing any admissible `A` to assign probability `≥ 2/3` to both `true` and `false`
     on the identical stream `pcEdgeStream (const 0)`.
   - `KK19IHPStreamingLBHypothesis ε c₀ ↔ 0 < c₀` (for `0 < ε`): omits `G.edges.Nonempty`, so
     the empty graph `G = ∅` is simultaneously bipartite and satisfies `maxCut = 0 ≤ (1/2 + ε) * 0`.
     Even with `G.edges.Nonempty`, any `ε ≥ 1/2` remains vacuously `True` on `K₂`.
   - `Kapralov21EdgeArrivalLBHypothesis ε c ↔ 0 < c` for `ε > 1 - 1 / (1 + ln 2)`: no matching
     estimator can lie simultaneously in `[(1 / (1 + ln 2) + ε) · 1, 1]`.

2. **Direct Constructive Refutations Over Untouched Streaming Algorithms:**
   - **Target-Lifted Out-Degree-1 `PCGraph` (`targetLiftedMultiPassHPC_refuted`):** lifting
     `target` outside `∀ A` still fails because out-degree-1 `PCGraph` has only `(p + 1) * n`
     edges, allowing a `1`-pass-stabilizing `(p + 1) * n * ⌈log₂ n⌉`-bit full-table algorithm
     (`O(p n log n)`) under arbitrary stream permutations.
   - **`Assadi22TwoPassMatchingLBHypothesis` (`α ≥ 1/2`):** refuted for all `α ≥ 1/2` via a
     `1`-pass greedy maximal matching algorithm in `2 * n + ⌈log₂(n + 1)⌉` bits whose second pass
     is idempotent.
   - **`AssadiRaz20TwoPassReachabilityHypothesis` (`0 < δ < 1`):** refuted trivially at `s = t`
     in `S = 0` bits, AND (even when restricting to `s ≠ t` on `UndirGraph`) via a `1`-pass
     Union-Find spanning-forest algorithm in `N * ⌈log₂ N⌉` bits (`O(N log N)`).
   - **`AKSY20MultiPassCycleCountingHypothesis` (`c, d`):** documents the `k = 0` promise
     ambiguity and directly refutes ALL `c, d` at `t = 3, p = 4, k = 1` via a `3 * ⌈log₂ n⌉ + 6`-bit
     algorithm (`O(log n)` space).
   - **`Kapralov21EdgeArrivalLBHypothesis` (`0 < ε ≤ 1 - 1 / (1 + ln 2)`, `2 ≤ c`):** refuted at
     `n = 16` via a `496`-bit exact off-diagonal `Sym2` edge-bitmap matcher (`C(32, 2) = 496`).
   - **`AssadiSundaresan23HiddenPermLBHypothesis` & `ALT '21` Boundary:** refutes `c₀ ≤ 0` and
     establishes the `β → 1⁻` divergence of `c₀ · log(1 / ε) / log(1 / β)` past any fixed `O_ε(1)`
     pass bound (`Assadi–Liu–Tarjan '21`).

## Citations
- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson (1998), *On Data Structures
  and Asymmetric Communication Complexity*, *Journal of Computer and System Sciences*
  **57**(1):37–49, `doi:10.1006/jcss.1998.1577`.
- Sepehr Assadi, Yu Chen, and Sanjeev Khanna (2019), *Polynomial Pass Lower Bounds for Graph
  Streaming Algorithms*, *STOC 2019*, pp. 265–276, `doi:10.1145/3313276.3316361`.
- Michael Kapralov and Dmitry Krachun (2019), *An Optimal Space Lower Bound for Approximating
  MAX-CUT*, *STOC 2019*, pp. 277–288, `doi:10.1145/3313276.3316364`.
- Sepehr Assadi, Gillat Kol, Raghuvansh R. Saxena, and Huacheng Yu (2020), *Multi-Pass Graph
  Streaming Lower Bounds for Cycle Counting, MAX-CUT, Matching Size, and Other Problems*,
  *FOCS 2020*, pp. 354–364, `doi:10.1109/FOCS46700.2020.00041`.
- Sepehr Assadi and Ran Raz (2020), *Near-Quadratic Lower Bounds for Two-Pass Graph Streaming
  Algorithms*, *FOCS 2020*, pp. 342–353, `doi:10.1109/FOCS46700.2020.00040`.
- Michael Kapralov (2021), *Space Lower Bounds for Approximating Maximum Matching in the Edge
  Arrival Model*, *SODA 2021*, pp. 1874–1893, `doi:10.1137/1.9781611976465.112`.
- Sepehr Assadi, S. Cliff Liu, and Robert E. Tarjan (2021), *An Auction Algorithm for Bipartite
  Matching in the Semi-Streaming Model*, *SODA 2021*, pp. 1624–1638,
  `doi:10.1137/1.9781611976496.18`.
- Sepehr Assadi (2022), *A Two-Pass (Conditional) Lower Bound for Semi-Streaming Maximum
  Matching*, *SODA 2022*, pp. 708–742, `doi:10.1137/1.9781611977073.32`.
- Sepehr Assadi and Janani Sundaresan (2023), *Hidden Permutations to the Rescue: Multi-Pass
  Semi-Streaming Lower Bounds for Approximate Matchings*, *FOCS 2023*,
  `doi:10.1109/FOCS57990.2023.00058`.
-/

set_option autoImplicit false

namespace PNP.StreamingHypothesisRefutationCore

open Finset
open PNP.GKKRWHiddenMatchingQuantumCore
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore
open PNP.HiddenPointerChasingMultipassLBCore

/-! ## Section 1: Probability Conservation, Bit-Packing Codecs, and Growth Bounds -/

/-- Total Boolean outcome probabilities of a `RandMultiPassStreamAlgo` sum to `1`. -/
theorem randMultiPass_successProb_add_bool {Item : Type} {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Bool S) (p : ℕ) (σ : List Item) :
    A.successProb p σ true + A.successProb p σ false = 1 := by
  unfold RandMultiPassStreamAlgo.successProb
  rw [← Finset.sum_add_distrib]
  calc ∑ r : Fin A.seeds,
        ((if (A.algo r).evalPasses p σ = true then A.μ r else 0) +
         (if (A.algo r).evalPasses p σ = false then A.μ r else 0))
      = ∑ r : Fin A.seeds, A.μ r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          cases (A.algo r).evalPasses p σ <;> simp
    _ = 1 := A.μ_sum

/-- No `RandMultiPassStreamAlgo` can output both `true` and `false` with probability `≥ 2/3` on
the same stream. -/
theorem not_both_two_thirds_multiPass {Item : Type} {S : ℕ}
    (A : RandMultiPassStreamAlgo Item Bool S) (p : ℕ) (σ : List Item)
    (ht : 2 / 3 ≤ A.successProb p σ true) (hf : 2 / 3 ≤ A.successProb p σ false) :
    False := by
  have hsum := randMultiPass_successProb_add_bool A p σ
  linarith

/-- Total Boolean outcome probabilities of a `RandOnePassStreamAlgo` sum to `1`. -/
theorem randOnePass_successProb_add_bool {Item : Type} {S : ℕ}
    (A : RandOnePassStreamAlgo Item Bool S) (σ : List Item) :
    A.successProb σ true + A.successProb σ false = 1 := by
  unfold RandOnePassStreamAlgo.successProb
  rw [← Finset.sum_add_distrib]
  calc ∑ r : Fin A.seeds,
        ((if (A.algo r).eval σ = true then A.μ r else 0) +
         (if (A.algo r).eval σ = false then A.μ r else 0))
      = ∑ r : Fin A.seeds, A.μ r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          cases (A.algo r).eval σ <;> simp
    _ = 1 := A.μ_sum

/-- No `RandOnePassStreamAlgo` can output both `true` and `false` with probability `≥ 2/3` on
the same stream. -/
theorem not_both_two_thirds_onePass {Item : Type} {S : ℕ}
    (A : RandOnePassStreamAlgo Item Bool S) (σ : List Item)
    (ht : 2 / 3 ≤ A.successProb σ true) (hf : 2 / 3 ≤ A.successProb σ false) :
    False := by
  have hsum := randOnePass_successProb_add_bool A σ
  linarith

/-- Pack a fixed-length vector of `b`-bit numbers `Fin m → Fin (2 ^ b)` into `Fin (2 ^ (m * b))`. -/
def packFinPow2 (b : ℕ) : ∀ m : ℕ, (Fin m → Fin (2 ^ b)) → Fin (2 ^ (m * b))
  | 0, _ => ⟨0, by simp⟩
  | m + 1, f =>
      let rest := packFinPow2 b m (fun i => f i.succ)
      ⟨(f 0).1 + 2 ^ b * rest.1, by
        have h0 : (f 0).1 < 2 ^ b := (f 0).isLt
        have hr : rest.1 < 2 ^ (m * b) := rest.isLt
        have hpow : (2 ^ b) * (2 ^ (m * b)) = 2 ^ ((m + 1) * b) := by
          rw [← pow_add, Nat.add_mul, Nat.one_mul, Nat.add_comm b (m * b)]
        have hmul : (f 0).1 + 2 ^ b * rest.1 < 2 ^ b * (rest.1 + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        exact lt_of_lt_of_le hmul (hpow ▸ Nat.mul_le_mul_left (2 ^ b) hr)⟩

/-- Unpack `Fin (2 ^ (m * b))` back into `Fin m → Fin (2 ^ b)`. -/
def unpackFinPow2 (b : ℕ) : ∀ m : ℕ, Fin (2 ^ (m * b)) → (Fin m → Fin (2 ^ b))
  | 0, _ => Fin.elim0
  | m + 1, q =>
      let head : Fin (2 ^ b) := ⟨q.1 % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
      let tailFin : Fin (2 ^ (m * b)) := ⟨q.1 / 2 ^ b, by
        have hpow : 2 ^ ((m + 1) * b) = 2 ^ (m * b) * 2 ^ b := by
          rw [← pow_add, Nat.add_mul, Nat.one_mul]
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr (hpow ▸ q.isLt)⟩
      Fin.cons head (unpackFinPow2 b m tailFin)

/-- Left inverse law: `unpackFinPow2` recovers every packed `b`-bit array identically. -/
theorem unpackFinPow2_packFinPow2 (b : ℕ) :
    ∀ (m : ℕ) (f : Fin m → Fin (2 ^ b)), unpackFinPow2 b m (packFinPow2 b m f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | m + 1, f => by
      have ih := unpackFinPow2_packFinPow2 b m (fun i => f i.succ)
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hmod : ((f 0).1 + 2 ^ b * (packFinPow2 b m (fun i => f i.succ)).1) % 2 ^ b = (f 0).1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      have hdiv : ((f 0).1 + 2 ^ b * (packFinPow2 b m (fun i => f i.succ)).1) / 2 ^ b =
          (packFinPow2 b m (fun i => f i.succ)).1 := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      funext i
      refine Fin.cases ?_ ?_ i
      · exact Fin.ext hmod
      · intro j
        change unpackFinPow2 b m ⟨((f 0).1 + 2 ^ b * (packFinPow2 b m (fun i => f i.succ)).1) / 2 ^ b, _⟩ j =
          f j.succ
        have hsub : (⟨((f 0).1 + 2 ^ b * (packFinPow2 b m (fun i => f i.succ)).1) / 2 ^ b, by
            have hpow : 2 ^ ((m + 1) * b) = 2 ^ (m * b) * 2 ^ b := by
              rw [← pow_add, Nat.add_mul, Nat.one_mul]
            exact (Nat.div_lt_iff_lt_mul hpos).mpr
              (hpow ▸ (packFinPow2 b (m + 1) f).isLt)⟩ : Fin (2 ^ (m * b))) =
            packFinPow2 b m (fun i => f i.succ) := Fin.ext hdiv
        rw [hsub, ih]

/-- Right inverse law: `packFinPow2` reconstructs every `Fin (2 ^ (m * b))` identically from
`unpackFinPow2`. -/
theorem packFinPow2_unpackFinPow2 (b : ℕ) :
    ∀ (m : ℕ) (q : Fin (2 ^ (m * b))), packFinPow2 b m (unpackFinPow2 b m q) = q
  | 0, q => by
      ext
      have hlt : q.1 < 2 ^ (0 * b) := q.isLt
      simp only [Nat.zero_mul, Nat.pow_zero] at hlt
      simp only [packFinPow2]
      omega
  | m + 1, q => by
      have ih := packFinPow2_unpackFinPow2 b m
        ⟨q.1 / 2 ^ b, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr (by
          have hpow : 2 ^ ((m + 1) * b) = 2 ^ (m * b) * 2 ^ b := by
            rw [← pow_add, Nat.add_mul, Nat.one_mul]
          exact hpow ▸ q.isLt)⟩
      ext
      change q.1 % 2 ^ b + 2 ^ b * (packFinPow2 b m (unpackFinPow2 b m ⟨q.1 / 2 ^ b, _⟩)).1 = q.1
      have hih : (packFinPow2 b m (unpackFinPow2 b m ⟨q.1 / 2 ^ b, _⟩)).1 = q.1 / 2 ^ b :=
        congrArg Fin.val ih
      rw [hih, Nat.add_comm, Nat.mul_comm (2 ^ b)]
      exact Nat.div_add_mod' q.1 (2 ^ b)

/-- Pack an `m`-bit Boolean vector `Fin m → Bool` into `Fin (2 ^ m)`. -/
def packBoolVec (m : ℕ) (v : Fin m → Bool) : Fin (2 ^ m) :=
  ⟨(packFinPow2 1 m (fun i => ⟨if v i then 1 else 0, by cases v i <;> decide⟩)).1, by
    calc (packFinPow2 1 m (fun i => ⟨if v i then 1 else 0, by cases v i <;> decide⟩)).1
        < 2 ^ (m * 1) := (packFinPow2 1 m _).isLt
      _ = 2 ^ m := by rw [Nat.mul_one]⟩

/-- Unpack `Fin (2 ^ m)` into a Boolean vector `Fin m → Bool`. -/
def unpackBoolVec (m : ℕ) (q : Fin (2 ^ m)) (i : Fin m) : Bool :=
  (unpackFinPow2 1 m ⟨q.1, by calc q.1 < 2 ^ m := q.isLt
      _ = 2 ^ (m * 1) := by rw [Nat.mul_one]⟩ i).1 == 1

/-- Exact round-trip law for `unpackBoolVec` and `packBoolVec`. -/
theorem unpackBoolVec_packBoolVec (m : ℕ) (v : Fin m → Bool) :
    unpackBoolVec m (packBoolVec m v) = v := by
  funext i
  unfold unpackBoolVec packBoolVec
  dsimp only [Fin.eta]
  have heq : unpackFinPow2 1 m
      (packFinPow2 1 m fun j => ⟨if v j then 1 else 0, by cases v j <;> decide⟩) i =
      ⟨if v i then 1 else 0, by cases v i <;> decide⟩ := by
    rw [unpackFinPow2_packFinPow2]
  rw [heq]
  cases v i <;> decide

/-- Pack a pair `(Fin (2 ^ a), Fin (2 ^ b))` into `Fin (2 ^ (a + b))`. -/
def packPairPow2 {a b : ℕ} (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) : Fin (2 ^ (a + b)) :=
  ⟨x.1 + 2 ^ a * y.1, by
    have hmul : x.1 + 2 ^ a * y.1 < 2 ^ a * (y.1 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hx : x.1 < 2 ^ a := x.isLt
      omega
    have hpow : 2 ^ a * 2 ^ b = 2 ^ (a + b) := (pow_add 2 a b).symm
    exact lt_of_lt_of_le hmul (hpow ▸ Nat.mul_le_mul_left (2 ^ a) y.isLt)⟩

/-- Unpack the first `a`-bit component of `Fin (2 ^ (a + b))`. -/
def unpackPairPow2Fst {a b : ℕ} (q : Fin (2 ^ (a + b))) : Fin (2 ^ a) :=
  ⟨q.1 % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a)⟩

/-- Unpack the second `b`-bit component of `Fin (2 ^ (a + b))`. -/
def unpackPairPow2Snd {a b : ℕ} (q : Fin (2 ^ (a + b))) : Fin (2 ^ b) :=
  ⟨q.1 / 2 ^ a, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr
    (by rw [mul_comm, ← pow_add]; exact q.isLt)⟩

/-- First projection of `packPairPow2`. -/
theorem unpackPairPow2Fst_pack {a b : ℕ} (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) :
    unpackPairPow2Fst (packPairPow2 x y) = x := by
  ext
  simp only [unpackPairPow2Fst, packPairPow2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

/-- Second projection of `packPairPow2`. -/
theorem unpackPairPow2Snd_pack {a b : ℕ} (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) :
    unpackPairPow2Snd (packPairPow2 x y) = y := by
  ext
  simp only [unpackPairPow2Snd, packPairPow2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos a),
    Nat.div_eq_of_lt x.isLt, Nat.zero_add]

/-- Polynomial vs. exponential bound: `s ^ 2 ≤ 2 ^ s` for every `s ≥ 4`. -/
theorem nat_sq_le_two_pow : ∀ s : ℕ, 4 ≤ s → s ^ 2 ≤ 2 ^ s
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | s + 5, _ => by
      have ih := nat_sq_le_two_pow (s + 4) (by omega)
      have hsq : (s + 5) ^ 2 ≤ 2 * (s + 4) ^ 2 := by nlinarith
      have hpow : 2 * 2 ^ (s + 4) = 2 ^ (s + 5) := by ring
      omega

/-- For every positive exponent `γ > 0` and prefactor `A ≥ 1`, there exists `m ≥ 4` such that
`(A * m + B : ℝ) < (2 ^ m : ℝ) ^ γ` (and `Nat.clog 2 (2 ^ m) = m`), letting `n ^ γ` beat
`O(log n)` factors cleanly without transcendental asymptotics. -/
theorem exists_pow2_log_beats_linear {γ : ℝ} (hγ : 0 < γ) (A B : ℕ) :
    ∃ m : ℕ, 4 ≤ m ∧ ((A * m + B : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ) ^ γ := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hγ
  let s : ℕ := max 4 (A * (k + 1) + B + 1)
  have hs4 : 4 ≤ s := le_max_left 4 _
  refine ⟨(k + 1) * s, by nlinarith [Nat.succ_pos k], ?_⟩
  have hsq : s ^ 2 ≤ 2 ^ s := nat_sq_le_two_pow s hs4
  have hnat : A * ((k + 1) * s) + B < 2 ^ s := by
    have hmul : A * (k + 1) + B + 1 ≤ s := le_max_right 4 _
    have h1 : A * ((k + 1) * s) + B < (A * (k + 1) + B + 1) * s := by
      have hs1 : 1 ≤ s := by omega
      nlinarith
    have h2 : (A * (k + 1) + B + 1) * s ≤ s * s := Nat.mul_le_mul_right s hmul
    have h3 : s * s = s ^ 2 := (sq s).symm
    omega
  have hreal_lt : ((A * ((k + 1) * s) + B : ℕ) : ℝ) < ((2 ^ s : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hexp : (s : ℝ) ≤ (((k + 1) * s : ℕ) : ℝ) * γ := by
    have hpos : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hinv : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * γ := by
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      exact (div_le_iff₀' hk1).mp (by simpa [one_div] using hk.le)
    calc (s : ℝ) = (s : ℝ) * 1 := (mul_one _).symm
      _ ≤ (s : ℝ) * (((k + 1 : ℕ) : ℝ) * γ) := mul_le_mul_of_nonneg_left hinv hpos
      _ = (((k + 1) * s : ℕ) : ℝ) * γ := by push_cast; ring
  have hpow : ((2 ^ s : ℕ) : ℝ) ≤ ((2 ^ ((k + 1) * s) : ℕ) : ℝ) ^ γ := by
    have h2s : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ (s : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    have h2m : ((2 ^ ((k + 1) * s) : ℕ) : ℝ) ^ γ =
        (2 : ℝ) ^ ((((k + 1) * s : ℕ) : ℝ) * γ) := by
      have hbase : ((2 ^ ((k + 1) * s) : ℕ) : ℝ) = (2 : ℝ) ^ (((k + 1) * s : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      rw [hbase, ← Real.rpow_mul (by norm_num)]
    rw [h2s, h2m]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  exact lt_of_lt_of_le hreal_lt hpow

/-- Canonical enumeration of all `N * (N - 1) / 2` loopless unordered pairs `Sym2 (Fin N)`. -/
def offDiagPairs (N : ℕ) : List (Sym2 (Fin N)) :=
  (List.finRange N).flatMap fun j =>
    (List.finRange j.1).map fun i => s(⟨i.1, Nat.lt_trans i.isLt j.isLt⟩, j)

/-- `offDiagPairs N` contains no duplicate edges. -/
theorem offDiagPairs_nodup (N : ℕ) : (offDiagPairs N).Nodup := by
  unfold offDiagPairs
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · refine (List.nodup_finRange j.1).map ?_
    intro a b hab
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · simp only [Fin.ext_iff] at h1
      exact Fin.ext h1
    · have ha : a.1 < j.1 := a.isLt
      simp only [Fin.ext_iff] at h2
      omega
  · exact (List.nodup_finRange N).imp fun {j₁ j₂} hj e he₁ he₂ => by
      simp only [List.mem_map, List.mem_finRange, true_and] at he₁ he₂
      rcases he₁ with ⟨i₁, rfl⟩
      rcases he₂ with ⟨i₂, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact hj h2.symm
      · have hi1 : i₁.1 < j₁.1 := i₁.isLt
        have hi2 : i₂.1 < j₂.1 := i₂.isLt
        simp only [Fin.ext_iff] at h1 h2
        omega

/-- Membership in `offDiagPairs N` holds iff `e` is non-diagonal. -/
theorem mem_offDiagPairs_iff {N : ℕ} (e : Sym2 (Fin N)) :
    e ∈ offDiagPairs N ↔ ¬e.IsDiag := by
  induction e using Sym2.ind with
  | _ u v =>
    unfold offDiagPairs
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨j, i, heq⟩ hdiag
      subst hdiag
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi : i.1 < j.1 := i.isLt
        have e1 : i.1 = u.1 := by simpa using congrArg Fin.val h1
        have e2 : j.1 = u.1 := congrArg Fin.val h2
        omega
      · have hi : i.1 < j.1 := i.isLt
        have e1 : i.1 = u.1 := by simpa using congrArg Fin.val h1
        have e2 : j.1 = u.1 := congrArg Fin.val h2
        omega
    · intro hne
      rcases Nat.lt_trichotomy u.1 v.1 with huv | heq | hvu
      · exact ⟨v, ⟨u.1, huv⟩, rfl⟩
      · exact absurd (Fin.ext heq) hne
      · exact ⟨u, ⟨v.1, hvu⟩, Sym2.eq_swap⟩

private theorem sum_map_add_one (l : List ℕ) : (l.map (· + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      omega

private theorem list_finRange_val_sum (N : ℕ) :
    ((List.finRange N).map Fin.val).sum = ∑ j ∈ Finset.range N, j := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [List.finRange_succ, List.map_cons, Fin.val_zero, List.sum_cons, Nat.zero_add,
        List.map_map]
      have hcomp : (List.map (Fin.val ∘ Fin.succ) (List.finRange n)) =
          ((List.finRange n).map Fin.val).map (· + 1) := by
        rw [List.map_map]
        refine List.map_congr_left fun x _ => ?_
        simp
      rw [hcomp, sum_map_add_one, List.length_map, List.length_finRange, ih, Finset.sum_range_succ]

/-- Exact edge count: `(offDiagPairs N).length = N * (N - 1) / 2`. -/
theorem offDiagPairs_length (N : ℕ) : (offDiagPairs N).length = N * (N - 1) / 2 := by
  unfold offDiagPairs
  rw [List.length_flatMap]
  have hmap : ((List.finRange N).map fun j : Fin N =>
      ((List.finRange j.1).map fun i : Fin j.1 =>
        s((⟨i.1, Nat.lt_trans i.isLt j.isLt⟩ : Fin N), j)).length) =
      (List.finRange N).map Fin.val := by
    refine List.map_congr_left fun j _ => ?_
    simp
  rw [hmap, list_finRange_val_sum]
  have h2 := Finset.sum_range_id_mul_two N
  omega

/-- Generic `1`-pass exact edge-bitmap streaming state fold over `offDiagPairs N`. -/
def edgeBitmapStep (N : ℕ) (q : Fin (2 ^ (offDiagPairs N).length)) (e : Sym2 (Fin N)) :
    Fin (2 ^ (offDiagPairs N).length) :=
  packBoolVec (offDiagPairs N).length fun k =>
    decide ((offDiagPairs N)[k] = e) || unpackBoolVec (offDiagPairs N).length q k

/-- Exact fold invariant for `edgeBitmapStep` across any edge list `es`. -/
theorem edgeBitmapStep_foldl {N : ℕ} :
    ∀ (es : List (Sym2 (Fin N))) (q : Fin (2 ^ (offDiagPairs N).length))
      (k : Fin (offDiagPairs N).length),
      unpackBoolVec (offDiagPairs N).length (es.foldl (edgeBitmapStep N) q) k =
        (decide ((offDiagPairs N)[k] ∈ es) || unpackBoolVec (offDiagPairs N).length q k)
  | [], q, k => by simp
  | e :: es, q, k => by
      rw [List.foldl_cons, edgeBitmapStep_foldl es (edgeBitmapStep N q e) k]
      simp only [edgeBitmapStep, unpackBoolVec_packBoolVec, List.mem_cons]
      cases h1 : decide ((offDiagPairs N)[k] ∈ es) <;>
        cases h2 : decide ((offDiagPairs N)[k] = e) <;>
        cases h3 : unpackBoolVec (offDiagPairs N).length q k <;>
        simp_all

/-- Reconstruct the loopless graph encoded by a `Fin (2 ^ (offDiagPairs N).length)` bitmap. -/
def decodeEdgeBitmapGraph (N : ℕ) (q : Fin (2 ^ (offDiagPairs N).length)) :
    UndirGraph (Fin N) where
  edges := (((List.finRange (offDiagPairs N).length).filter fun k =>
    unpackBoolVec (offDiagPairs N).length q k).map fun k => (offDiagPairs N)[k]).toFinset
  loopless := fun e he => by
    rw [List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨k, _, rfl⟩
    exact (mem_offDiagPairs_iff _).mp (List.getElem_mem k.isLt)

/-- On any edge stream `es` with `es.toFinset = G.edges`, `decodeEdgeBitmapGraph` recovers
`G` identically. -/
theorem decodeEdgeBitmapGraph_eq {N : ℕ} (G : UndirGraph (Fin N)) (es : List (Sym2 (Fin N)))
    (hes : es.toFinset = G.edges) :
    decodeEdgeBitmapGraph N
      (es.foldl (edgeBitmapStep N) (packBoolVec (offDiagPairs N).length fun _ => false)) = G := by
  rcases G with ⟨edges, hloop⟩
  have hes' : es.toFinset = edges := hes
  have hedge : (decodeEdgeBitmapGraph N
      (es.foldl (edgeBitmapStep N) (packBoolVec (offDiagPairs N).length fun _ => false))).edges =
      edges := by
    ext e
    simp only [decodeEdgeBitmapGraph, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [edgeBitmapStep_foldl, unpackBoolVec_packBoolVec, Bool.or_false, decide_eq_true_eq] at hk
      exact hes' ▸ List.mem_toFinset.mpr hk
    · intro he
      have hm : e ∈ offDiagPairs N := (mem_offDiagPairs_iff e).mpr (hloop e he)
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
      refine ⟨⟨idx, hidx⟩, ?_, hget⟩
      rw [edgeBitmapStep_foldl, unpackBoolVec_packBoolVec, Bool.or_false, decide_eq_true_eq]
      exact List.mem_toFinset.mp (hes'.symm ▸ (hget ▸ he))
  cases hedge
  rfl

/-! ## Section 2: Vacuity Equivalences (`MultiPassHPC`, `KK19`) & Target-Lifted `O(p n log n)` Refutation -/

/-- **Untouched `MultiPassHPCSpaceExponentHypothesis` Vacuity Equivalence:**
Because `target : Fin n` is quantified inside `∀ A`, while `pcEdgeStream P` omits `target`,
no streaming algorithm can satisfy the premise on `P := const 0` for both `target = 0` and
`target = 1`. Consequently `MultiPassHPCSpaceExponentHypothesis c ↔ 0 < c` holds identically
for every real `c` (it is vacuously `True` whenever `0 < c`, not refutable as written). -/
theorem multiPassHPCSpaceExponentHypothesis_iff (c : ℝ) :
    MultiPassHPCSpaceExponentHypothesis c ↔ 0 < c := by
  constructor
  · intro h
    exact h.1
  · intro hc
    refine ⟨hc, fun n p S hn _ A hA => ?_⟩
    exfalso
    let P₀ : PCInstance (p + 1) n := ⟨fun _ _ => ⟨0, by omega⟩⟩
    have hchase : pcChase P₀ (p + 1) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      have hstep : ∀ t : ℕ, pcChase P₀ t ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
            dsimp only [pcChase]
            split_ifs
            · rfl
            · exact ih
      exact hstep (p + 1)
    have htrue : 2 / 3 ≤ A.successProb p (pcEdgeStream P₀) true := by
      have h := hA P₀ ⟨0, by omega⟩
      rw [hchase] at h
      simp only [decide_true] at h
      linarith
    have hfalse : 2 / 3 ≤ A.successProb p (pcEdgeStream P₀) false := by
      have h := hA P₀ ⟨1, by omega⟩
      rw [hchase] at h
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        simp [Fin.ext_iff]
      simp only [hne, decide_false] at h
      linarith
    exact not_both_two_thirds_multiPass A p (pcEdgeStream P₀) htrue hfalse

/-- Target-lifted variant of `MultiPassHPCSpaceExponentHypothesis` on out-degree-1 `PCGraph`,
pulling `target : Fin n` outside `∀ A` (eliminating the `4/3 ≤ 1` vacuity). -/
def TargetLiftedMultiPassHPCHyp (c : ℝ) : Prop :=
  0 < c ∧
    ∀ (n p S : ℕ) (_hn : 16 ≤ n), 1 ≤ p → ∀ (target : Fin n)
      (A : RandMultiPassStreamAlgo (Sym2 (PCVert (p + 1) n)) Bool S),
      (∀ (P : PCInstance (p + 1) n),
        1 - (1 / 3 : ℝ) ≤ A.successProb p (pcEdgeStream P)
          (decide (pcChase P (p + 1) ⟨0, by omega⟩ = target))) →
      (n : ℝ) ^ (1 + c * passDoublingExp (p + 1)) ≤ (S : ℝ)

private def pcFlatIdx (p n : ℕ) (ℓ : Fin (p + 1)) (u : Fin n) : Fin ((p + 1) * n) :=
  ⟨ℓ.1 * n + u.1, by
    have h1 : ℓ.1 * n + u.1 < (ℓ.1 + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : (ℓ.1 + 1) * n ≤ (p + 1) * n := Nat.mul_le_mul_right n ℓ.isLt
    exact lt_of_lt_of_le h1 h2⟩

private theorem pcFlatIdx_inj (p n : ℕ) (hn : 0 < n) (ℓ₁ ℓ₂ : Fin (p + 1)) (u₁ u₂ : Fin n)
    (h : pcFlatIdx p n ℓ₁ u₁ = pcFlatIdx p n ℓ₂ u₂) : ℓ₁ = ℓ₂ ∧ u₁ = u₂ := by
  have hv : ℓ₁.1 * n + u₁.1 = ℓ₂.1 * n + u₂.1 := congrArg Fin.val h
  have hd₁ : (ℓ₁.1 * n + u₁.1) / n = ℓ₁.1 := by
    rw [Nat.mul_comm ℓ₁.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt u₁.isLt, Nat.add_zero]
  have hd₂ : (ℓ₂.1 * n + u₂.1) / n = ℓ₂.1 := by
    rw [Nat.mul_comm ℓ₂.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt u₂.isLt, Nat.add_zero]
  have hm₁ : (ℓ₁.1 * n + u₁.1) % n = u₁.1 := by
    rw [Nat.mul_comm ℓ₁.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt u₁.isLt]
  have hm₂ : (ℓ₂.1 * n + u₂.1) % n = u₂.1 := by
    rw [Nat.mul_comm ℓ₂.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt u₂.isLt]
  exact ⟨Fin.ext (hd₁ ▸ hd₂ ▸ congrArg (· / n) hv),
    Fin.ext (hm₁ ▸ hm₂ ▸ congrArg (· % n) hv)⟩

/-- `1`-pass-stabilizing `((p + 1) * n * Nat.clog 2 n)`-bit full-table streaming algorithm for
out-degree-1 `PCGraph`, storing all `(p + 1) * n` pointer entries regardless of stream order. -/
def fullTablePCAlgo (p n : ℕ) (hn : 0 < n) (target : Fin n) :
    MultiPassStreamAlgo (Sym2 (PCVert (p + 1) n)) Bool ((p + 1) * n * Nat.clog 2 n) where
  init := packFinPow2 (Nat.clog 2 n) ((p + 1) * n) fun _ => ⟨0, Nat.two_pow_pos _⟩
  step q e :=
    let t := symEdgeToTuple (p + 1) n e
    if h : t.1 < p + 1 ∧ t.2.1 < n ∧ t.2.2.1 = t.1 + 1 ∧ t.2.2.2 < n then
      let tbl := unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n) q
      let idx := pcFlatIdx p n ⟨t.1, h.1⟩ ⟨t.2.1, h.2.1⟩
      let val : Fin (2 ^ Nat.clog 2 n) :=
        ⟨t.2.2.2, lt_of_lt_of_le h.2.2.2 (Nat.le_pow_clog (by norm_num) n)⟩
      packFinPow2 (Nat.clog 2 n) ((p + 1) * n) fun k => if k = idx then val else tbl k
    else
      q
  decode q :=
    let tbl := unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n) q
    let P' : PCInstance (p + 1) n :=
      ⟨fun ℓ u => ⟨min (tbl (pcFlatIdx p n ℓ u)).1 (n - 1), by omega⟩⟩
    decide (pcChase P' (p + 1) ⟨0, hn⟩ = target)

private theorem symEdgeToTuple_layerEdge_full {r n : ℕ} (ℓ : Fin r) (u v : Fin n) :
    symEdgeToTuple r n (pcLayerEdge ℓ u v) = (ℓ.1, u.1, ℓ.1 + 1, v.1) := by
  unfold symEdgeToTuple pcLayerEdge
  have hsym : ∀ a b : PCVert r n,
      (if a.1.1 * n + a.2.1 ≤ b.1.1 * n + b.2.1 then
        (a.1.1, a.2.1, b.1.1, b.2.1)
      else
        (b.1.1, b.2.1, a.1.1, a.2.1)) =
      (if b.1.1 * n + b.2.1 ≤ a.1.1 * n + a.2.1 then
        (b.1.1, b.2.1, a.1.1, a.2.1)
      else
        (a.1.1, a.2.1, b.1.1, b.2.1)) := by
    intro a b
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
      have hd : a.1.1 = b.1.1 := hda ▸ hdb ▸ congrArg (· / n) heq
      have hm : a.2.1 = b.2.1 := hma ▸ hmb ▸ congrArg (· % n) heq
      simp [hd, hm]
    · simp [h1, h2]
    · simp [h1, h2]
    · omega
  have hlt : ℓ.1 * n + u.1 ≤ (ℓ.1 + 1) * n + v.1 := by
    have hu : u.1 < n := u.isLt
    rw [Nat.add_mul, Nat.one_mul]
    omega
  change (if ℓ.1 * n + u.1 ≤ (ℓ.1 + 1) * n + v.1 then (ℓ.1, u.1, ℓ.1 + 1, v.1)
    else (ℓ.1 + 1, v.1, ℓ.1, u.1)) = _
  simp [hlt]

private theorem dite_true_eq {c : Prop} [Decidable c] {α : Sort*} (hc : c)
    (t : c → α) (f : α) :
    (if h : c then t h else f) = t hc := by
  split
  · rfl
  · exact absurd hc ‹_›

private theorem fullTablePCAlgo_step_spec {p n : ℕ} (hn : 0 < n) (target : Fin n)
    (P : PCInstance (p + 1) n) (ℓ : Fin (p + 1)) (u : Fin n)
    (q : Fin (2 ^ ((p + 1) * n * Nat.clog 2 n))) :
    let e := pcLayerEdge ℓ u (P.ptrs ℓ u)
    let tbl := unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n) ((fullTablePCAlgo p n hn target).step q e)
    ∀ (ℓ' : Fin (p + 1)) (u' : Fin n),
      (tbl (pcFlatIdx p n ℓ' u')).1 =
        if ℓ' = ℓ ∧ u' = u then (P.ptrs ℓ u).1
        else (unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n) q (pcFlatIdx p n ℓ' u')).1 := by
  intro e tbl ℓ' u'
  have htu : symEdgeToTuple (p + 1) n e = (ℓ.1, u.1, ℓ.1 + 1, (P.ptrs ℓ u).1) :=
    symEdgeToTuple_layerEdge_full ℓ u (P.ptrs ℓ u)
  dsimp only [tbl, fullTablePCAlgo, MultiPassStreamAlgo.step]
  have hcond : (symEdgeToTuple (p + 1) n e).1 < p + 1 ∧ (symEdgeToTuple (p + 1) n e).2.1 < n ∧
      (symEdgeToTuple (p + 1) n e).2.2.1 = (symEdgeToTuple (p + 1) n e).1 + 1 ∧
      (symEdgeToTuple (p + 1) n e).2.2.2 < n := by
    rw [htu]
    exact ⟨ℓ.isLt, u.isLt, rfl, (P.ptrs ℓ u).isLt⟩
  rw [dite_true_eq hcond, unpackFinPow2_packFinPow2]
  have hidx : pcFlatIdx p n ⟨(symEdgeToTuple (p + 1) n e).1, hcond.1⟩
      ⟨(symEdgeToTuple (p + 1) n e).2.1, hcond.2.1⟩ = pcFlatIdx p n ℓ u := by
    ext
    simp [htu, pcFlatIdx]
  rw [hidx]
  by_cases hlu : ℓ' = ℓ ∧ u' = u
  · rcases hlu with ⟨rfl, rfl⟩
    simp [htu]
  · have hne : pcFlatIdx p n ℓ' u' ≠ pcFlatIdx p n ℓ u := fun h => hlu (pcFlatIdx_inj p n hn ℓ' ℓ u' u h)
    simp [hlu, hne]

private theorem fullTablePCAlgo_runPass_spec {p n : ℕ} (hn : 0 < n) (target : Fin n)
    (P : PCInstance (p + 1) n) :
    ∀ (es : List (Sym2 (PCVert (p + 1) n))),
      (∀ e ∈ es, e ∈ (pcGraph P).edges) →
      ∀ (q : Fin (2 ^ ((p + 1) * n * Nat.clog 2 n))) (ℓ : Fin (p + 1)) (u : Fin n),
        let tbl := unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n)
          ((fullTablePCAlgo p n hn target).runPass q es)
        (tbl (pcFlatIdx p n ℓ u)).1 =
          if pcLayerEdge ℓ u (P.ptrs ℓ u) ∈ es then (P.ptrs ℓ u).1
          else (unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n) q (pcFlatIdx p n ℓ u)).1
  | [], _, q, ℓ, u => by simp [MultiPassStreamAlgo.runPass]
  | e :: es, hes, q, ℓ, u => by
      have heG : e ∈ (pcGraph P).edges := hes e List.mem_cons_self
      simp only [pcGraph, pcGraphEdges, Finset.mem_image, Finset.mem_univ, true_and] at heG
      rcases heG with ⟨⟨ℓ₀, u₀⟩, heq⟩
      subst heq
      have hrest := fullTablePCAlgo_runPass_spec hn target P es
        (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
        ((fullTablePCAlgo p n hn target).step q (pcLayerEdge ℓ₀ u₀ (P.ptrs ℓ₀ u₀))) ℓ u
      have hstep := fullTablePCAlgo_step_spec hn target P ℓ₀ u₀ q ℓ u
      change (unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n)
        ((fullTablePCAlgo p n hn target).runPass
          ((fullTablePCAlgo p n hn target).step q (pcLayerEdge ℓ₀ u₀ (P.ptrs ℓ₀ u₀))) es)
          (pcFlatIdx p n ℓ u)).1 = _
      rw [hrest, hstep]
      by_cases hm : pcLayerEdge ℓ u (P.ptrs ℓ u) ∈ es
      · simp [hm]
      · by_cases hlu : ℓ = ℓ₀ ∧ u = u₀
        · rcases hlu with ⟨rfl, rfl⟩
          simp [hm]
        · have hne : pcLayerEdge ℓ u (P.ptrs ℓ u) ≠ pcLayerEdge ℓ₀ u₀ (P.ptrs ℓ₀ u₀) := by
            intro he
            have ht := congrArg (symEdgeToTuple (p + 1) n) he
            rw [symEdgeToTuple_layerEdge_full, symEdgeToTuple_layerEdge_full] at ht
            injection ht with ht1 ht2
            injection ht2 with ht2a _
            exact hlu ⟨Fin.ext ht1, Fin.ext ht2a⟩
          simp [hm, hlu, hne]

/-- **Correctness of `fullTablePCAlgo` Across Arbitrary Permutations and Any Pass Count `q ≥ 1`:**
In `((p + 1) * n * Nat.clog 2 n)` bits (`O(p n log n)`), `fullTablePCAlgo` recovers `pcChase`
identically on EVERY `es.Perm (pcEdgeStream P)` and EVERY pass count `q ≥ 1`. -/
theorem fullTablePCAlgo_correct {p n q : ℕ} (hn : 0 < n) (hq : 1 ≤ q) (target : Fin n)
    (P : PCInstance (p + 1) n) (es : List (Sym2 (PCVert (p + 1) n)))
    (hes : es.Perm (pcEdgeStream P)) :
    (fullTablePCAlgo p n hn target).evalPasses q es =
      decide (pcChase P (p + 1) ⟨0, hn⟩ = target) := by
  have hsub : ∀ e ∈ es, e ∈ (pcGraph P).edges := fun e he => by
    rw [← pcEdgeStream_toFinset P, List.mem_toFinset]
    exact hes.mem_iff.mp he
  have hmem_all : ∀ (ℓ : Fin (p + 1)) (u : Fin n), pcLayerEdge ℓ u (P.ptrs ℓ u) ∈ es := by
    intro ℓ u
    rw [hes.mem_iff, ← List.mem_toFinset, pcEdgeStream_toFinset]
    simp only [pcGraph, pcGraphEdges, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨(ℓ, u), rfl⟩
  have hpass1 : ∀ (q0 : Fin (2 ^ ((p + 1) * n * Nat.clog 2 n))) (ℓ : Fin (p + 1)) (u : Fin n),
      (unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n)
        ((fullTablePCAlgo p n hn target).runPass q0 es) (pcFlatIdx p n ℓ u)).1 =
      (P.ptrs ℓ u).1 := by
    intro q0 ℓ u
    rw [fullTablePCAlgo_runPass_spec hn target P es hsub q0 ℓ u]
    simp [hmem_all ℓ u]
  have hpasses : ∀ (t : ℕ) (_ht : 1 ≤ t) (ℓ : Fin (p + 1)) (u : Fin n),
      (unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n)
        ((fullTablePCAlgo p n hn target).runPassesFrom es t
          (fullTablePCAlgo p n hn target).init) (pcFlatIdx p n ℓ u)).1 =
      (P.ptrs ℓ u).1 := by
    intro t ht ℓ u
    induction t with
    | zero => omega
    | succ t _ =>
        rw [(fullTablePCAlgo p n hn target).runPassesFrom_succ_right]
        exact hpass1 _ ℓ u
  unfold MultiPassStreamAlgo.evalPasses
  dsimp only [fullTablePCAlgo]
  have hPeq : (⟨fun ℓ u => ⟨min ((unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n)
      ((fullTablePCAlgo p n hn target).runPassesFrom es q
        (fullTablePCAlgo p n hn target).init) (pcFlatIdx p n ℓ u)).1) (n - 1),
      by omega⟩⟩ : PCInstance (p + 1) n) = P := by
    cases P with | mk ptrs =>
    congr 1
    funext ℓ u
    refine Fin.ext ?_
    change min ((unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n)
      ((fullTablePCAlgo p n hn target).runPassesFrom es q
        (fullTablePCAlgo p n hn target).init) (pcFlatIdx p n ℓ u)).1) (n - 1) = (ptrs ℓ u).1
    have hpv := hpasses q hq ℓ u
    change (unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n)
      ((fullTablePCAlgo p n hn target).runPassesFrom es q
        (fullTablePCAlgo p n hn target).init) (pcFlatIdx p n ℓ u)).1 = (ptrs ℓ u).1 at hpv
    rw [hpv]
    have hlt : (ptrs ℓ u).1 < n := (ptrs ℓ u).isLt
    exact Nat.min_eq_left (by omega)
  change decide (pcChase ⟨fun ℓ u => ⟨min ((unpackFinPow2 (Nat.clog 2 n) ((p + 1) * n)
    ((fullTablePCAlgo p n hn target).runPassesFrom es q
      (fullTablePCAlgo p n hn target).init) (pcFlatIdx p n ℓ u)).1) (n - 1),
    by omega⟩⟩ (p + 1) ⟨0, hn⟩ = target) = _
  rw [hPeq]

/-- **Target-Lifted Out-Degree-1 `PCGraph` Refutation (`1`-Pass `O(p n log n)` Full Table):**
Even after pulling `target` outside `∀ A`, `TargetLiftedMultiPassHPCHyp c` is **FALSE** for
every `c > 0` because `fullTablePCAlgo` stores the entire out-degree-1 pointer graph in
`2 * n * Nat.clog 2 n` bits (`p = 1`), contradicting `n ^ (1 + c / 3) ≤ 2 * n * ⌈log₂ n⌉`. -/
theorem targetLiftedMultiPassHPC_refuted (c : ℝ) : ¬ TargetLiftedMultiPassHPCHyp c := by
  intro ⟨hc, hLB⟩
  have hc3 : 0 < c / 3 := by linarith
  obtain ⟨m, hm4, hm_lt⟩ := exists_pow2_log_beats_linear hc3 2 0
  let n : ℕ := 2 ^ m
  have hn16 : 16 ≤ n := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
  have hn0 : 0 < n := by omega
  have hclog : Nat.clog 2 n = m := Nat.clog_pow 2 m (by norm_num)
  let S : ℕ := (1 + 1) * n * Nat.clog 2 n
  let target : Fin n := ⟨0, hn0⟩
  let A : RandMultiPassStreamAlgo (Sym2 (PCVert 2 n)) Bool S :=
    ⟨1, fun _ => 1, fun _ => by norm_num, by simp, fun _ => fullTablePCAlgo 1 n hn0 target⟩
  have hsol : ∀ (P : PCInstance 2 n),
      1 - (1 / 3 : ℝ) ≤ A.successProb 1 (pcEdgeStream P)
        (decide (pcChase P 2 ⟨0, by omega⟩ = target)) := by
    intro P
    unfold RandMultiPassStreamAlgo.successProb
    have hev := fullTablePCAlgo_correct (p := 1) (q := 1) hn0 (le_refl 1) target P
      (pcEdgeStream P) List.Perm.rfl
    simp [A, hev]
  have hge := hLB n 1 S hn16 (le_refl 1) target A hsol
  have hS_eq : (S : ℝ) = (n : ℝ) * ((2 * m : ℕ) : ℝ) := by
    simp only [S, hclog]
    push_cast
    ring
  have hexp : (n : ℝ) ^ (1 + c * passDoublingExp 2) = (n : ℝ) * (n : ℝ) ^ (c / 3) := by
    rw [passDoublingExp_two]
    have h1 : 1 + c * (1 / 3 : ℝ) = 1 + c / 3 := by ring
    rw [h1, Real.rpow_add (by positivity : (0 : ℝ) < n), Real.rpow_one]
  have hlt_S : (S : ℝ) < (n : ℝ) ^ (1 + c * passDoublingExp 2) := by
    rw [hS_eq, hexp]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hm_lt' : ((2 * m : ℕ) : ℝ) < (n : ℝ) ^ (c / 3) := by
      dsimp only [n]
      exact hm_lt
    simpa [Nat.add_zero] using mul_lt_mul_of_pos_left hm_lt' hnR
  linarith

/-- **Untouched `KK19IHPStreamingLBHypothesis` Vacuity Equivalence:**
Omitting `G.edges.Nonempty` allows the empty graph `G = ∅`, which is simultaneously bipartite
and satisfies `maxCut = 0 ≤ (1 / 2 + ε) * 0`, forcing `4 / 3 ≤ 1`. Thus for `0 < ε`,
`KK19IHPStreamingLBHypothesis ε c₀ ↔ 0 < c₀` (vacuously `True`, not refutable as written). -/
theorem kk19IHPStreamingLBHypothesis_iff (ε c₀ : ℝ) :
    KK19IHPStreamingLBHypothesis ε c₀ ↔ (0 < ε → 0 < c₀) := by
  constructor
  · intro h hε
    exact (h hε).1
  · intro hc hε
    refine ⟨hc hε, fun n S A hA => ?_⟩
    exfalso
    let G₀ : UndirGraph (KKS2Vert n) := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _)⟩
    have hbip : G₀.IsBipartite := ⟨fun _ => false, by simp [G₀, UndirGraph.cutSize]⟩
    have hno : (G₀.maxCut : ℝ) ≤ (1 / 2 + ε) * G₀.edges.card := by
      have hm : G₀.maxCut = 0 := by
        unfold UndirGraph.maxCut
        simp [G₀, UndirGraph.cutSize]
      simp [G₀, hm]
    have hpair := hA G₀
    exact not_both_two_thirds_onePass A G₀.edges.toList (hpair.1 hbip) (hpair.2 hno)

/-- Specialization of `kk19IHPStreamingLBHypothesis_iff` under `0 < ε`. -/
theorem kk19IHPStreamingLBHypothesis_iff_of_pos {ε : ℝ} (hε : 0 < ε) (c₀ : ℝ) :
    KK19IHPStreamingLBHypothesis ε c₀ ↔ 0 < c₀ := by
  rw [kk19IHPStreamingLBHypothesis_iff]
  exact ⟨fun h => h hε, fun h _ => h⟩

/-- Variant of `KK19IHPStreamingLBHypothesis` adding `G.edges.Nonempty`, showing that `ε ≥ 1/2`
remains vacuously `True` on `K₂` while `ε < 1/2` is refutable on `K₄` at `n = 2`. -/
def KK19NonemptyHyp (ε c₀ : ℝ) : Prop :=
  0 < ε → 0 < c₀ ∧
    ∀ (n S : ℕ) (A : RandOnePassStreamAlgo (Sym2 (KKS2Vert n)) Bool S),
      (∀ G : UndirGraph (KKS2Vert n), G.edges.Nonempty →
        (G.IsBipartite → 2 / 3 ≤ A.successProb G.edges.toList true) ∧
        ((G.maxCut : ℝ) ≤ (1 / 2 + ε) * G.edges.card →
          2 / 3 ≤ A.successProb G.edges.toList false)) →
      c₀ * (n : ℝ) ≤ (S : ℝ)

/-- Even with `G.edges.Nonempty`, `KK19NonemptyHyp ε c₀` remains vacuously `True` whenever
`1 / 2 ≤ ε`: the single-edge graph `K₂` on `KKS2Vert 1` is bipartite with `maxCut = 1 ≤ 1 / 2 + ε`. -/
theorem kk19NonemptyHyp_vacuous_of_half_le {ε : ℝ} (hε : 1 / 2 ≤ ε) (c₀ : ℝ) :
    KK19NonemptyHyp ε c₀ ↔ 0 < c₀ := by
  have hε0 : 0 < ε := by linarith
  constructor
  · intro h; exact (h hε0).1
  · intro hc _
    refine ⟨hc, fun n S A hA => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg S
    · exfalso
      let u0 : KKS2Vert n := (⟨0, hn⟩, false)
      let v0 : KKS2Vert n := (⟨0, hn⟩, true)
      have huv : u0 ≠ v0 := by simp [u0, v0]
      let G₁ : UndirGraph (KKS2Vert n) :=
        ⟨{s(u0, v0)}, fun e he => by
          rw [Finset.mem_singleton] at he
          subst he
          simpa [Sym2.mk_isDiag_iff] using huv⟩
      have hne : G₁.edges.Nonempty := ⟨s(u0, v0), Finset.mem_singleton_self _⟩
      have hbip : G₁.IsBipartite := by
        refine ⟨fun p => p.2, ?_⟩
        simp only [G₁, UndirGraph.cutSize, Finset.card_singleton]
        rw [Finset.card_eq_one]
        refine ⟨s(u0, v0), Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun e he => ?_⟩⟩
        · simp [u0, v0]
        · exact Finset.mem_singleton.mp (Finset.mem_filter.mp he).1
      have hno : (G₁.maxCut : ℝ) ≤ (1 / 2 + ε) * G₁.edges.card := by
        have hm : G₁.maxCut ≤ 1 := by
          unfold UndirGraph.maxCut
          refine Finset.sup_le fun C _ => ?_
          unfold UndirGraph.cutSize
          calc (G₁.edges.filter _).card ≤ G₁.edges.card := Finset.card_filter_le _ _
            _ = 1 := by simp [G₁]
        have hmR : (G₁.maxCut : ℝ) ≤ 1 := by exact_mod_cast hm
        have hc1 : (G₁.edges.card : ℝ) = 1 := by simp [G₁]
        rw [hc1]
        linarith
      have hpair := hA G₁ hne
      exact not_both_two_thirds_onePass A G₁.edges.toList (hpair.1 hbip) (hpair.2 hno)

/-- Concrete equivalence between `KKS2Vert 2` (`Fin 2 × Bool`) and `Fin 4`. -/
def kks2VertTwoEquivFin4 : KKS2Vert 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + if p.2 then 1 else 0, by
    have hp : p.1.1 < 2 := p.1.isLt
    cases p.2 <;> simp <;> omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, decide (k.1 % 2 = 1))
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, b⟩
    match i, b with
    | 0, false => simp
    | 0, true => simp
    | 1, false => simp
    | 1, true => simp
    | _ + 2, _ => omega
  right_inv k := by
    rcases k with ⟨k, hk⟩
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | _ + 4 => omega

private theorem offDiagPairs_four_length : (offDiagPairs 4).length = 6 := by
  rw [offDiagPairs_length 4]

/-- Concrete `K₄` witness on `KKS2Vert 2` (`6` edges, `maxCut = 4`, `(1/2 + 1/6) * 6 = 4`),
confirming that `KK19NonemptyHyp` is non-vacuous at `n = 2` for `ε ∈ [1/6, 1/2)`. -/
theorem k4_kk19_witness :
    let edgesK4 : Finset (Sym2 (Fin 4)) :=
      {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)}
    let Gk4 : UndirGraph (Fin 4) := ⟨edgesK4, by decide⟩
    Gk4.edges.card = 6 ∧ (∀ C : Fin 4 → Bool, Gk4.cutSize C ≤ 4) ∧
      ∃ C : Fin 4 → Bool, Gk4.cutSize C = 4 := by
  decide

private def isBipartiteFin4Bool (G : UndirGraph (Fin 4)) : Bool :=
  decide (∃ C : Fin 4 → Bool, G.cutSize C = G.edges.card)

private theorem isBipartiteFin4Bool_eq_true (G : UndirGraph (Fin 4)) :
    isBipartiteFin4Bool G = true ↔ G.IsBipartite := by
  unfold isBipartiteFin4Bool UndirGraph.IsBipartite
  rw [decide_eq_true_eq]

/-- `6`-bit exact-bipartiteness `1`-pass streaming algorithm on `KKS2Vert 2`, using the
`C(4, 2) = 6`-bit off-diagonal `Sym2` bitmap. -/
def edgeBitmapKK19Algo : OnePassStreamAlgo (Sym2 (KKS2Vert 2)) Bool 6 where
  init := ⟨(packBoolVec (offDiagPairs 4).length fun _ => false).1, by
    rw [← offDiagPairs_four_length]
    exact (packBoolVec _ _).isLt⟩
  step q e :=
    let q' : Fin (2 ^ (offDiagPairs 4).length) :=
      ⟨q.1, by rw [offDiagPairs_four_length]; exact q.isLt⟩
    let res := edgeBitmapStep 4 q' (e.map kks2VertTwoEquivFin4)
    ⟨res.1, by rw [← offDiagPairs_four_length]; exact res.isLt⟩
  decode q :=
    let q' : Fin (2 ^ (offDiagPairs 4).length) :=
      ⟨q.1, by rw [offDiagPairs_four_length]; exact q.isLt⟩
    isBipartiteFin4Bool (decodeEdgeBitmapGraph 4 q')

/-- **`KK19NonemptyHyp` Refutation at `n = 2` (`S = 6` bits, `ε < 1/2`, `3 < c₀`):**
With `G.edges.Nonempty` and `0 < ε < 1/2`, any `c₀ > 3` is directly refuted at `n = 2` by the
`6`-bit edge-bitmap streaming algorithm `edgeBitmapKK19Algo`. -/
theorem kk19NonemptyHyp_refuted_at_n2 {ε c₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hc₀ : 3 < c₀) : ¬ KK19NonemptyHyp ε c₀ := by
  intro hKK
  obtain ⟨_, hLB⟩ := hKK hε0
  let A : RandOnePassStreamAlgo (Sym2 (KKS2Vert 2)) Bool 6 :=
    ⟨1, fun _ => 1, fun _ => by norm_num, by simp, fun _ => edgeBitmapKK19Algo⟩
  have hA : ∀ G : UndirGraph (KKS2Vert 2), G.edges.Nonempty →
      (G.IsBipartite → 2 / 3 ≤ A.successProb G.edges.toList true) ∧
      ((G.maxCut : ℝ) ≤ (1 / 2 + ε) * G.edges.card →
        2 / 3 ≤ A.successProb G.edges.toList false) := by
    intro G hne
    let Gm : UndirGraph (Fin 4) :=
      ⟨G.edges.image (Sym2.map kks2VertTwoEquivFin4), fun e he => by
        rw [Finset.mem_image] at he
        rcases he with ⟨e0, he0, rfl⟩
        induction e0 using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using G.loopless _ he0
          simpa [Sym2.mk_isDiag_iff] using kks2VertTwoEquivFin4.injective.ne huv⟩
    have hfold : (⟨(edgeBitmapKK19Algo.runFrom edgeBitmapKK19Algo.init G.edges.toList).1, by
        rw [offDiagPairs_four_length]; exact (edgeBitmapKK19Algo.runFrom _ _).isLt⟩ :
        Fin (2 ^ (offDiagPairs 4).length)) =
        ((G.edges.toList.map (Sym2.map kks2VertTwoEquivFin4)).foldl (edgeBitmapStep 4)
          (packBoolVec (offDiagPairs 4).length fun _ => false)) := by
      have hgen : ∀ (l : List (Sym2 (KKS2Vert 2))) (q : Fin (2 ^ 6)),
          (⟨(edgeBitmapKK19Algo.runFrom q l).1, by
            rw [offDiagPairs_four_length]; exact (edgeBitmapKK19Algo.runFrom q l).isLt⟩ :
            Fin (2 ^ (offDiagPairs 4).length)) =
          (l.map (Sym2.map kks2VertTwoEquivFin4)).foldl (edgeBitmapStep 4)
            ⟨q.1, by rw [offDiagPairs_four_length]; exact q.isLt⟩ := by
        intro l q
        induction l generalizing q with
        | nil => rfl
        | cons e l ih =>
            simp only [OnePassStreamAlgo.runFrom, List.foldl_cons, List.map_cons]
            exact ih (edgeBitmapKK19Algo.step q e)
      exact hgen G.edges.toList edgeBitmapKK19Algo.init
    have hm_set : (G.edges.toList.map (Sym2.map kks2VertTwoEquivFin4)).toFinset = Gm.edges := by
      ext e
      simp [Gm]
    have hdec_G : decodeEdgeBitmapGraph 4 ⟨(edgeBitmapKK19Algo.runFrom edgeBitmapKK19Algo.init
        G.edges.toList).1, by rw [offDiagPairs_four_length]; exact (edgeBitmapKK19Algo.runFrom _ _).isLt⟩ =
        Gm := by
      rw [hfold]
      exact decodeEdgeBitmapGraph_eq Gm (G.edges.toList.map (Sym2.map kks2VertTwoEquivFin4)) hm_set
    have hbip_iff : Gm.IsBipartite ↔ G.IsBipartite := by
      constructor
      · rintro ⟨C, hC⟩
        refine ⟨C ∘ kks2VertTwoEquivFin4, ?_⟩
        have hcut : G.cutSize (C ∘ kks2VertTwoEquivFin4) = Gm.cutSize C := by
          unfold UndirGraph.cutSize
          dsimp only [Gm]
          have hinj : Function.Injective (Sym2.map kks2VertTwoEquivFin4) :=
            Sym2.map.injective kks2VertTwoEquivFin4.injective
          rw [← Finset.card_image_of_injective (G.edges.filter _) hinj]
          congr 1
          ext e
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨e0, ⟨he0, hc0⟩, rfl⟩
            refine ⟨⟨e0, he0, rfl⟩, ?_⟩
            induction e0 using Sym2.ind with
            | _ u v => simpa using hc0
          · rintro ⟨⟨e0, he0, rfl⟩, hc⟩
            refine ⟨e0, ⟨he0, ?_⟩, rfl⟩
            induction e0 using Sym2.ind with
            | _ u v => simpa using hc
        have hcard : Gm.edges.card = G.edges.card :=
          Finset.card_image_of_injective G.edges (Sym2.map.injective kks2VertTwoEquivFin4.injective)
        omega
      · rintro ⟨C, hC⟩
        refine ⟨C ∘ kks2VertTwoEquivFin4.symm, ?_⟩
        have hcut : Gm.cutSize (C ∘ kks2VertTwoEquivFin4.symm) = G.cutSize C := by
          unfold UndirGraph.cutSize
          dsimp only [Gm]
          have hinj : Function.Injective (Sym2.map kks2VertTwoEquivFin4) :=
            Sym2.map.injective kks2VertTwoEquivFin4.injective
          rw [← Finset.card_image_of_injective (G.edges.filter _) hinj]
          congr 1
          ext e
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨⟨e0, he0, rfl⟩, hc⟩
            refine ⟨e0, ⟨he0, ?_⟩, rfl⟩
            induction e0 using Sym2.ind with
            | _ u v => simpa using hc
          · rintro ⟨e0, ⟨he0, hc0⟩, rfl⟩
            refine ⟨⟨e0, he0, rfl⟩, ?_⟩
            induction e0 using Sym2.ind with
            | _ u v => simpa using hc0
        have hcard : Gm.edges.card = G.edges.card :=
          Finset.card_image_of_injective G.edges (Sym2.map.injective kks2VertTwoEquivFin4.injective)
        omega
    have heval_eq : edgeBitmapKK19Algo.eval G.edges.toList = true ↔ G.IsBipartite := by
      unfold OnePassStreamAlgo.eval
      change isBipartiteFin4Bool (decodeEdgeBitmapGraph 4 ⟨(edgeBitmapKK19Algo.runFrom
        edgeBitmapKK19Algo.init G.edges.toList).1, by
        rw [offDiagPairs_four_length]; exact (edgeBitmapKK19Algo.runFrom _ _).isLt⟩) = true ↔
        G.IsBipartite
      rw [hdec_G, isBipartiteFin4Bool_eq_true]
      exact hbip_iff
    constructor
    · intro hbip
      have ht : edgeBitmapKK19Algo.eval G.edges.toList = true := heval_eq.mpr hbip
      unfold RandOnePassStreamAlgo.successProb
      simp [A, ht]
      norm_num
    · intro hno
      have hnot_bip : ¬ G.IsBipartite := by
        rintro ⟨C, hC⟩
        have hle : G.edges.card ≤ G.maxCut := hC ▸ G.cutSize_le_maxCut C
        have hcard_pos : (0 : ℝ) < G.edges.card := by exact_mod_cast hne.card_pos
        have hlt : (1 / 2 + ε) * (G.edges.card : ℝ) < (G.edges.card : ℝ) := by
          nlinarith
        have hm_le : (G.edges.card : ℝ) ≤ G.maxCut := by exact_mod_cast hle
        linarith
      have hf : edgeBitmapKK19Algo.eval G.edges.toList = false := by
        cases h : edgeBitmapKK19Algo.eval G.edges.toList
        · rfl
        · exact absurd (heval_eq.mp h) hnot_bip
      unfold RandOnePassStreamAlgo.successProb
      simp [A, hf]
      norm_num
  have hge := hLB 2 6 A hA
  norm_num at hge
  linarith

/-! ## Section 3: Direct Constructive Refutations of `Assadi '22` and `Assadi–Raz '20` -/

private def greedyStepFn {n : ℕ} (q : Fin (2 ^ (2 * n))) (u v : Fin (2 * n)) :
    Fin (2 ^ (2 * n)) :=
  let matched := unpackBoolVec (2 * n) q
  if u ≠ v ∧ matched u = false ∧ matched v = false then
    packBoolVec (2 * n) fun w => matched w || decide (w = u) || decide (w = v)
  else q

private theorem greedyStepFn_symm {n : ℕ} (q : Fin (2 ^ (2 * n))) (u v : Fin (2 * n)) :
    greedyStepFn q u v = greedyStepFn q v u := by
  unfold greedyStepFn
  dsimp only
  by_cases huv : u = v
  · subst huv; simp
  · have hne1 : u ≠ v := huv
    have hne2 : v ≠ u := Ne.symm huv
    by_cases hu : unpackBoolVec (2 * n) q u = false <;>
      by_cases hv : unpackBoolVec (2 * n) q v = false
    · simp only [hne1, hne2, hu, hv, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      congr 1
      funext w
      cases unpackBoolVec (2 * n) q w <;> simp [Bool.or_comm]
    · simp [hne1, hne2, hu, hv]
    · simp [hne1, hne2, hu, hv]
    · simp [hne1, hne2, hu, hv]

/-- `1`-pass-stabilizing `2 * n`-bit greedy maximal matching streaming algorithm (`≤ 2 * n + ⌈log₂(n + 1)⌉`
bits): Pass 1 maintains `matched : Fin (2 * n) → Bool` indicating `edgeVerts M₁` for a maximal
matching `M₁`, Pass 2 is a complete no-op (`every edge touches edgeVerts M₁`), and `decode`
recovers `|M₁| = |edgeVerts M₁| / 2`. -/
def greedyMaximalMatchingAlgo (n : ℕ) :
    MultiPassStreamAlgo (Sym2 (Fin (2 * n))) ℕ (2 * n) where
  init := packBoolVec (2 * n) fun _ => false
  step q e := Sym2.lift ⟨greedyStepFn q, greedyStepFn_symm q⟩ e
  decode q :=
    (Finset.univ.filter fun w : Fin (2 * n) => unpackBoolVec (2 * n) q w = true).card / 2

private theorem edgeVerts_mono {V : Type*} [DecidableEq V] {M₁ M₂ : Finset (Sym2 V)}
    (h : M₁ ⊆ M₂) : edgeVerts M₁ ⊆ edgeVerts M₂ := fun _ hw =>
  let ⟨e, he, hwe⟩ := Finset.mem_biUnion.mp hw
  Finset.mem_biUnion.mpr ⟨e, h he, hwe⟩

private theorem mem_edgeVerts_insert {V : Type*} [DecidableEq V] (M : Finset (Sym2 V))
    (u v w : V) :
    w ∈ edgeVerts (insert s(u, v) M) ↔ w ∈ edgeVerts M ∨ w = u ∨ w = v := by
  simp only [edgeVerts, Finset.biUnion_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff]
  tauto

private theorem isMatching_insert_of_disjoint {V : Type*} [DecidableEq V]
    {M : Finset (Sym2 V)} (hM : IsMatching M) {u v : V} (huv : u ≠ v)
    (hu : u ∉ edgeVerts M) (hv : v ∉ edgeVerts M) :
    IsMatching (insert s(u, v) M) := by
  refine ⟨fun e' he' => ?_, fun e₁ he₁ e₂ he₂ hne w hw => ?_⟩
  · rcases Finset.mem_insert.mp he' with rfl | hm
    · simpa [Sym2.mk_isDiag_iff] using huv
    · exact hM.1 e' hm
  · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp he₂ with rfl | h2
    · exact absurd rfl hne
    · have hw1 : w = u ∨ w = v := Sym2.mem_iff.mp hw.1
      have hw2 : w ∈ edgeVerts M := Finset.mem_biUnion.mpr ⟨e₂, h2, Sym2.mem_toFinset.mpr hw.2⟩
      rcases hw1 with rfl | rfl <;> contradiction
    · have hw2 : w = u ∨ w = v := Sym2.mem_iff.mp hw.2
      have hw1 : w ∈ edgeVerts M := Finset.mem_biUnion.mpr ⟨e₁, h1, Sym2.mem_toFinset.mpr hw.1⟩
      rcases hw2 with rfl | rfl <;> contradiction
    · exact hM.2 e₁ h1 e₂ h2 hne w hw

private theorem greedyMaximalMatchingAlgo_runPass_inv {n : ℕ} (G : UndirGraph (Fin (2 * n))) :
    ∀ (es : List (Sym2 (Fin (2 * n)))),
      (∀ e ∈ es, e ∈ G.edges) →
      ∀ (M₀ : Finset (Sym2 (Fin (2 * n)))), M₀ ⊆ G.edges → IsMatching M₀ →
      ∀ (q : Fin (2 ^ (2 * n))),
        (∀ w, unpackBoolVec (2 * n) q w = true ↔ w ∈ edgeVerts M₀) →
        ∃ M₁ : Finset (Sym2 (Fin (2 * n))),
          M₀ ⊆ M₁ ∧ M₁ ⊆ G.edges ∧ IsMatching M₁ ∧
          (∀ e ∈ es, ∃ v ∈ e, v ∈ edgeVerts M₁) ∧
          (∀ w, unpackBoolVec (2 * n) ((greedyMaximalMatchingAlgo n).runPass q es) w = true ↔
            w ∈ edgeVerts M₁)
  | [], _, M₀, hsub, hM, q, hq =>
      ⟨M₀, Subset.rfl, hsub, hM, fun _ h => absurd h List.not_mem_nil, hq⟩
  | e :: es, hes, M₀, hsub, hM, q, hq => by
      have heG : e ∈ G.edges := hes e List.mem_cons_self
      have hes' : ∀ e' ∈ es, e' ∈ G.edges := fun e' he' => hes e' (List.mem_cons_of_mem _ he')
      induction e using Sym2.ind with
      | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using G.loopless s(u, v) heG
          have hstep_def : (greedyMaximalMatchingAlgo n).step q s(u, v) = greedyStepFn q u v := rfl
          by_cases hfresh : unpackBoolVec (2 * n) q u = false ∧ unpackBoolVec (2 * n) q v = false
          · have hu_out : u ∉ edgeVerts M₀ := by
              rw [← hq u]; simp [hfresh.1]
            have hv_out : v ∉ edgeVerts M₀ := by
              rw [← hq v]; simp [hfresh.2]
            have hM' : IsMatching (insert s(u, v) M₀) :=
              isMatching_insert_of_disjoint hM huv hu_out hv_out
            have hsub' : insert s(u, v) M₀ ⊆ G.edges := Finset.insert_subset_iff.mpr ⟨heG, hsub⟩
            have hq' : ∀ w, unpackBoolVec (2 * n) (greedyStepFn q u v) w = true ↔
                w ∈ edgeVerts (insert s(u, v) M₀) := by
              intro w
              dsimp only [greedyStepFn]
              split_ifs with hc
              · rw [unpackBoolVec_packBoolVec]
                simp [mem_edgeVerts_insert, hq w]
                tauto
              · exact absurd ⟨huv, hfresh⟩ hc
            rw [MultiPassStreamAlgo.runPass, List.foldl_cons, hstep_def]
            obtain ⟨M₁, h1, h2, h3, h4, h5⟩ :=
              greedyMaximalMatchingAlgo_runPass_inv G es hes' (insert s(u, v) M₀) hsub' hM'
                (greedyStepFn q u v) hq'
            refine ⟨M₁, Subset.trans (Finset.subset_insert _ _) h1, h2, h3, ?_, h5⟩
            intro e' he'
            rcases List.mem_cons.mp he' with rfl | he_tl
            · refine ⟨u, Sym2.mem_mk_left u v, ?_⟩
              have hu_in : u ∈ edgeVerts (insert s(u, v) M₀) := by simp [mem_edgeVerts_insert]
              exact edgeVerts_mono h1 hu_in
            · exact h4 e' he_tl
          · have hstep_eq : greedyStepFn q u v = q := by
              simp only [greedyStepFn]
              split_ifs with hcond
              · exact absurd hcond.2 hfresh
              · rfl
            rw [MultiPassStreamAlgo.runPass, List.foldl_cons, hstep_def, hstep_eq]
            obtain ⟨M₁, h1, h2, h3, h4, h5⟩ :=
              greedyMaximalMatchingAlgo_runPass_inv G es hes' M₀ hsub hM q hq
            refine ⟨M₁, h1, h2, h3, ?_, h5⟩
            intro e' he'
            rcases List.mem_cons.mp he' with rfl | he_tl
            · have hcover0 : u ∈ edgeVerts M₀ ∨ v ∈ edgeVerts M₀ := by
                by_cases hu : unpackBoolVec (2 * n) q u = true
                · left; exact (hq u).mp hu
                · have huf : unpackBoolVec (2 * n) q u = false := Bool.eq_false_iff.mpr hu
                  by_cases hv : unpackBoolVec (2 * n) q v = true
                  · right; exact (hq v).mp hv
                  · exact absurd ⟨huf, Bool.eq_false_iff.mpr hv⟩ hfresh
              rcases hcover0 with hu0 | hv0
              · exact ⟨u, Sym2.mem_mk_left u v, edgeVerts_mono h1 hu0⟩
              · exact ⟨v, Sym2.mem_mk_right u v, edgeVerts_mono h1 hv0⟩
            · exact h4 e' he_tl

private theorem greedyMaximalMatchingAlgo_pass2_noop {n : ℕ}
    (M₁ : Finset (Sym2 (Fin (2 * n)))) (q : Fin (2 ^ (2 * n)))
    (hq : ∀ w, unpackBoolVec (2 * n) q w = true ↔ w ∈ edgeVerts M₁) :
    ∀ (es : List (Sym2 (Fin (2 * n)))),
      (∀ e ∈ es, ∃ v ∈ e, v ∈ edgeVerts M₁) →
      (greedyMaximalMatchingAlgo n).runPass q es = q
  | [], _ => rfl
  | e :: es, hes => by
      have hcov : ∃ v ∈ e, v ∈ edgeVerts M₁ := hes e List.mem_cons_self
      have hstep : (greedyMaximalMatchingAlgo n).step q e = q := by
        induction e using Sym2.ind with
        | _ u v =>
            change greedyStepFn q u v = q
            simp only [greedyStepFn]
            split_ifs with hcond
            · exfalso
              rcases hcov with ⟨w, hw, hwM⟩
              rcases Sym2.mem_iff.mp hw with rfl | rfl
              · have := (hq w).mpr hwM; rw [hcond.2.1] at this; exact absurd this (by decide)
              · have := (hq w).mpr hwM; rw [hcond.2.2] at this; exact absurd this (by decide)
            · rfl
      rw [MultiPassStreamAlgo.runPass, List.foldl_cons, hstep]
      exact greedyMaximalMatchingAlgo_pass2_noop M₁ q hq es fun e' he' =>
        hes e' (List.mem_cons_of_mem _ he')

/-- Exact `2`-pass performance of `greedyMaximalMatchingAlgo`: outputs `M₁.card` for a genuine
maximal matching `M₁` of `G`, guaranteeing `maxMatchingSize G / 2 ≤ evalPasses 2 es ≤ maxMatchingSize G`
over every edge-arrival list `es` representing `G`. -/
theorem greedyMaximalMatchingAlgo_twoPass_correct {n : ℕ}
    (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))) (hes : es.toFinset = G.edges) :
    let out := (greedyMaximalMatchingAlgo n).evalPasses 2 es
    maxMatchingSize G ≤ 2 * out ∧ out ≤ maxMatchingSize G := by
  have hesG : ∀ e ∈ es, e ∈ G.edges := fun e he => hes ▸ List.mem_toFinset.mpr he
  have hinit : ∀ w, unpackBoolVec (2 * n) (greedyMaximalMatchingAlgo n).init w = true ↔
      w ∈ edgeVerts (∅ : Finset (Sym2 (Fin (2 * n)))) := by
    intro w
    simp [greedyMaximalMatchingAlgo, edgeVerts, unpackBoolVec_packBoolVec]
  obtain ⟨M₁, _, hsub, hM1, hcov, hq1⟩ :=
    greedyMaximalMatchingAlgo_runPass_inv G es hesG ∅ (Finset.empty_subset _) isMatching_empty _ hinit
  have hmax : IsMaximalMatching G M₁ := by
    refine ⟨hsub, hM1, fun e heG henot hIns => ?_⟩
    have hees : e ∈ es := List.mem_toFinset.mp (hes.symm ▸ heG)
    obtain ⟨v, hv, hvM⟩ := hcov e hees
    rw [edgeVerts, Finset.mem_biUnion] at hvM
    rcases hvM with ⟨e₂, he2M, hve2⟩
    have hne : e ≠ e₂ := fun heq => henot (heq ▸ he2M)
    exact hIns.2 e (Finset.mem_insert_self _ _) e₂ (Finset.mem_insert_of_mem he2M) hne v
      ⟨hv, Sym2.mem_toFinset.mp hve2⟩
  have hpass2 : (greedyMaximalMatchingAlgo n).runPass
      ((greedyMaximalMatchingAlgo n).runPass (greedyMaximalMatchingAlgo n).init es) es =
      (greedyMaximalMatchingAlgo n).runPass (greedyMaximalMatchingAlgo n).init es :=
    greedyMaximalMatchingAlgo_pass2_noop M₁ _ hq1 es hcov
  have hout : (greedyMaximalMatchingAlgo n).evalPasses 2 es = M₁.card := by
    let q1 := (greedyMaximalMatchingAlgo n).runPass (greedyMaximalMatchingAlgo n).init es
    have hfilt : (Finset.univ.filter fun w : Fin (2 * n) =>
        unpackBoolVec (2 * n) q1 w = true) = edgeVerts M₁ := by
      ext w
      simp [q1, hq1 w]
    unfold MultiPassStreamAlgo.evalPasses
    rw [(greedyMaximalMatchingAlgo n).runPassesFrom_succ_right,
      (greedyMaximalMatchingAlgo n).runPassesFrom_succ_right]
    change (greedyMaximalMatchingAlgo n).decode ((greedyMaximalMatchingAlgo n).runPass q1 es) =
      M₁.card
    rw [show (greedyMaximalMatchingAlgo n).runPass q1 es = q1 from hpass2]
    dsimp only [greedyMaximalMatchingAlgo]
    rw [hfilt, card_edgeVerts_of_isMatching M₁ hM1,
      Nat.mul_div_cancel_left M₁.card (by decide)]
  rw [hout]
  exact ⟨maxMatchingSize_le_two_mul_maximal G M₁ hmax, card_le_maxMatchingSize G M₁ hsub hM1⟩

/-- **Direct Constructive Refutation of `Assadi22TwoPassMatchingLBHypothesis α` for All `α ≥ 1 / 2`:**
Instantiating `greedyMaximalMatchingAlgo` at `n = (max n₀ 4) ^ 2` uses `S = 2 * n` bits (`< n ^ (3/2) ≤ n ^ (1 + α)`),
achieving `(1 - α) * maxMatchingSize G ≤ out ≤ maxMatchingSize G` with probability `1`. -/
theorem assadi22_refuted_of_half_le {α : ℝ} (hα : 1 / 2 ≤ α) :
    ¬ Assadi22TwoPassMatchingLBHypothesis α := by
  intro hLB
  have hα0 : 0 < α := by linarith
  obtain ⟨n₀, hn₀⟩ := hLB hα0
  let m : ℕ := max n₀ 4
  let n : ℕ := m ^ 2
  have hm4 : 4 ≤ m := le_max_right _ _
  have hnn₀ : n₀ ≤ n := by
    have : n₀ ≤ m := le_max_left _ _
    have hm1 : 1 ≤ m := by omega
    calc n₀ ≤ m * 1 := by omega
      _ ≤ m * m := Nat.mul_le_mul_left m hm1
      _ = n := by dsimp [n]; ring
  let S : ℕ := 2 * n
  let A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S :=
    ⟨1, fun _ => 1, fun _ => by norm_num, by simp, fun _ => greedyMaximalMatchingAlgo n⟩
  have hA : ∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
      es.toFinset = G.edges →
      (∑ r, if ((1 - α) * (maxMatchingSize G : ℝ) ≤ ((A.algo r).evalPasses 2 es : ℝ) ∧
          ((A.algo r).evalPasses 2 es : ℝ) ≤ maxMatchingSize G) then A.μ r else 0) ≥ 2 / 3 := by
    intro G es hes
    have ⟨hlo, hhi⟩ := greedyMaximalMatchingAlgo_twoPass_correct G es hes
    have hloR : (maxMatchingSize G : ℝ) ≤ 2 * ((greedyMaximalMatchingAlgo n).evalPasses 2 es : ℝ) := by
      exact_mod_cast hlo
    have hhiR : ((greedyMaximalMatchingAlgo n).evalPasses 2 es : ℝ) ≤ (maxMatchingSize G : ℝ) := by
      exact_mod_cast hhi
    have hleft : (1 - α) * (maxMatchingSize G : ℝ) ≤
        ((greedyMaximalMatchingAlgo n).evalPasses 2 es : ℝ) := by
      have hm0 : (0 : ℝ) ≤ maxMatchingSize G := Nat.cast_nonneg _
      nlinarith
    have hcond : (1 - α) * (maxMatchingSize G : ℝ) ≤
          ((greedyMaximalMatchingAlgo n).evalPasses 2 es : ℝ) ∧
        ((greedyMaximalMatchingAlgo n).evalPasses 2 es : ℝ) ≤ maxMatchingSize G := ⟨hleft, hhiR⟩
    simp [A, hcond]
    norm_num
  have hge := hn₀ n S hnn₀ A hA
  have h2n_lt_m3 : 2 * n < m ^ 3 := by
    dsimp [n]
    nlinarith
  have h2n_lt_R : (S : ℝ) < (m : ℝ) ^ 3 := by exact_mod_cast h2n_lt_m3
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm3_eq : (m : ℝ) ^ 3 = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hn_eq : (n : ℝ) = (m : ℝ) ^ (2 : ℕ) := by dsimp [n]; push_cast; rfl
    rw [hn_eq, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_nn, ← Real.rpow_natCast (m : ℝ) 3]
    congr 1
    norm_num
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by
      have hm1 : 1 ≤ m := by omega
      calc 1 = 1 * 1 := by norm_num
        _ ≤ m * m := Nat.mul_le_mul hm1 hm1
        _ = n := by dsimp [n]; ring : 1 ≤ n)
  have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ (1 + α) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  linarith

/-- **Trivial `s = t` `S = 0` Refutation of `AssadiRaz20TwoPassReachabilityHypothesis δ`:**
Because `s = t` is unchecked, the `0`-bit constant-`true` algorithm succeeds with probability `1`
for every graph `G`, contradicting `N ^ (2 - δ) ≤ 0`. -/
theorem assadiRaz20_refuted_trivial_s_eq_t {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ¬ AssadiRaz20TwoPassReachabilityHypothesis δ := by
  intro hLB
  obtain ⟨N₀, hN₀⟩ := hLB hδ0 hδ1
  let N : ℕ := max N₀ 1
  have hNN₀ : N₀ ≤ N := le_max_left _ _
  have hNpos : 0 < N := by omega
  let s : Fin N := ⟨0, hNpos⟩
  let A₀ : MultiPassStreamAlgo (Sym2 (Fin N)) Bool 0 :=
    ⟨⟨0, by decide⟩, fun _ _ => ⟨0, by decide⟩, fun _ => true⟩
  let A : RandMultiPassStreamAlgo (Sym2 (Fin N)) Bool 0 :=
    ⟨1, fun _ => 1, fun _ => by norm_num, by simp, fun _ => A₀⟩
  have hA : ∀ (G : UndirGraph (Fin N)) (es : List (Sym2 (Fin N))), es.toFinset = G.edges →
      ∀ (reach : Bool), (reach = true ↔ ∃ r₀, r₀ ≤ N ∧ HasGraphWalk G r₀ s s) →
        1 - (1 / 3 : ℝ) ≤ A.successProb 2 es reach := by
    intro G es _ reach hreach
    have h0 : ∃ r₀, r₀ ≤ N ∧ HasGraphWalk G r₀ s s := ⟨0, Nat.zero_le N, rfl⟩
    have hrt : reach = true := hreach.mpr h0
    subst hrt
    have hev : A₀.evalPasses 2 es = true := rfl
    unfold RandMultiPassStreamAlgo.successProb
    simp [A, hev]
  have hge := hN₀ N 0 s s hNN₀ A hA
  have hpos : (0 : ℝ) < (N : ℝ) ^ (2 - δ) := Real.rpow_pos_of_pos (by exact_mod_cast hNpos) _
  rw [Nat.cast_zero] at hge
  linarith

/-- Intermediate variant of `AssadiRaz20TwoPassReachabilityHypothesis` adding `s ≠ t` while
retaining undirected graphs `UndirGraph (Fin N)`, showing that undirectedness alone still permits
a `1`-pass `N * ⌈log₂ N⌉`-bit Union-Find refutation. -/
def AssadiRaz20DistinctSTUndirHyp (δ : ℝ) : Prop :=
  0 < δ → δ < 1 → ∃ N₀ : ℕ, ∀ (N S : ℕ) (s t : Fin N), N₀ ≤ N → s ≠ t →
    ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin N)) Bool S),
    (∀ (G : UndirGraph (Fin N)) (es : List (Sym2 (Fin N))), es.toFinset = G.edges →
      ∀ (reach : Bool), (reach = true ↔ ∃ r₀, r₀ ≤ N ∧ HasGraphWalk G r₀ s t) →
        1 - (1 / 3 : ℝ) ≤ A.successProb 2 es reach) →
    (N : ℝ) ^ (2 - δ) ≤ (S : ℝ)

private def EdgeWalk {V : Type*} (E : Finset (Sym2 V)) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, EdgeWalk E k u w ∧ s(w, v) ∈ E

private def EdgeConn {V : Type*} (E : Finset (Sym2 V)) (u v : V) : Prop :=
  ∃ k, EdgeWalk E k u v

private theorem edgeWalk_trans {V : Type*} {E : Finset (Sym2 V)} {u w v : V} :
    ∀ k₁ k₂, EdgeWalk E k₁ u w → EdgeWalk E k₂ w v → EdgeWalk E (k₁ + k₂) u v
  | _, 0, h1, h2 => by cases h2; exact h1
  | k₁, k₂ + 1, h1, ⟨x, hwx, hxv⟩ =>
      ⟨x, edgeWalk_trans k₁ k₂ h1 hwx, hxv⟩

private theorem edgeWalk_rev {V : Type*} {E : Finset (Sym2 V)} :
    ∀ k {u v : V}, EdgeWalk E k u v → EdgeWalk E k v u
  | 0, _, _, h => h.symm
  | k + 1, u, v, ⟨w, huw, hwv⟩ => by
      have ih : EdgeWalk E k w u := edgeWalk_rev k huw
      have h1 : EdgeWalk E 1 v w := ⟨v, rfl, Sym2.eq_swap ▸ hwv⟩
      simpa [Nat.add_comm 1 k] using edgeWalk_trans 1 k h1 ih

private theorem edgeWalk_mono {V : Type*} {E₁ E₂ : Finset (Sym2 V)} (hsub : E₁ ⊆ E₂) :
    ∀ k {u v : V}, EdgeWalk E₁ k u v → EdgeWalk E₂ k u v
  | 0, _, _, h => h
  | k + 1, _, _, ⟨w, hw, he⟩ => ⟨w, edgeWalk_mono hsub k hw, hsub he⟩

private theorem edgeConn_refl {V : Type*} (E : Finset (Sym2 V)) (u : V) : EdgeConn E u u :=
  ⟨0, rfl⟩

private theorem edgeConn_symm {V : Type*} {E : Finset (Sym2 V)} {u v : V}
    (h : EdgeConn E u v) : EdgeConn E v u :=
  ⟨h.choose, edgeWalk_rev h.choose h.choose_spec⟩

private theorem edgeConn_trans {V : Type*} {E : Finset (Sym2 V)} {u w v : V}
    (h1 : EdgeConn E u w) (h2 : EdgeConn E w v) : EdgeConn E u v :=
  ⟨h1.choose + h2.choose, edgeWalk_trans h1.choose h2.choose h1.choose_spec h2.choose_spec⟩

private theorem edgeConn_insert_iff {V : Type*} [DecidableEq V] (E : Finset (Sym2 V))
    (u v a b : V) :
    EdgeConn (insert s(u, v) E) a b ↔
      EdgeConn E a b ∨ (EdgeConn E a u ∧ EdgeConn E v b) ∨ (EdgeConn E a v ∧ EdgeConn E u b) := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing a b with
    | zero =>
        cases hk
        exact Or.inl (edgeConn_refl E a)
    | succ k ih =>
        rcases hk with ⟨w, haw, hwb⟩
        have hwa : EdgeConn E a w ∨ (EdgeConn E a u ∧ EdgeConn E v w) ∨
            (EdgeConn E a v ∧ EdgeConn E u w) := ih a w haw
        rcases Finset.mem_insert.mp hwb with heq | hE
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hwu, hbv⟩ | ⟨hwv, hbu⟩
          · rw [hwu] at hwa
            rw [hbv]
            rcases hwa with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inl ⟨h1, edgeConn_refl E v⟩)
            · exact Or.inr (Or.inl ⟨h1, edgeConn_refl E v⟩)
            · exact Or.inl h1
          · rw [hwv] at hwa
            rw [hbu]
            rcases hwa with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inr ⟨h1, edgeConn_refl E u⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨h1, edgeConn_refl E u⟩)
        · have hwb' : EdgeConn E w b := ⟨1, ⟨w, rfl, hE⟩⟩
          rcases hwa with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (edgeConn_trans h1 hwb')
          · exact Or.inr (Or.inl ⟨h1, edgeConn_trans h2 hwb'⟩)
          · exact Or.inr (Or.inr ⟨h1, edgeConn_trans h2 hwb'⟩)
  · have hsub : E ⊆ insert s(u, v) E := Finset.subset_insert _ _
    have huv : EdgeConn (insert s(u, v) E) u v :=
      ⟨1, ⟨u, rfl, Finset.mem_insert_self _ _⟩⟩
    rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1.choose, edgeWalk_mono hsub h1.choose h1.choose_spec⟩
    · exact edgeConn_trans ⟨h1.choose, edgeWalk_mono hsub h1.choose h1.choose_spec⟩
        (edgeConn_trans huv ⟨h2.choose, edgeWalk_mono hsub h2.choose h2.choose_spec⟩)
    · exact edgeConn_trans ⟨h1.choose, edgeWalk_mono hsub h1.choose h1.choose_spec⟩
        (edgeConn_trans (edgeConn_symm huv) ⟨h2.choose, edgeWalk_mono hsub h2.choose h2.choose_spec⟩)

private theorem edgeWalk_iff_graphWalk {V : Type*} (G : UndirGraph V) (k : ℕ) (u v : V) :
    EdgeWalk G.edges k u v ↔ HasGraphWalk G k u v := by
  induction k generalizing u v with
  | zero => simp [EdgeWalk, HasGraphWalk]
  | succ k ih =>
      simp only [EdgeWalk, HasGraphWalk]
      exact exists_congr fun w => and_congr (ih u w) Iff.rfl

private theorem hasGraphWalk_trans {V : Type*} (G : UndirGraph V) {u w v : V} :
    ∀ k₁ k₂, HasGraphWalk G k₁ u w → HasGraphWalk G k₂ w v → HasGraphWalk G (k₁ + k₂) u v
  | _, 0, h1, h2 => by cases h2; exact h1
  | k₁, k₂ + 1, h1, ⟨x, hwx, hxv⟩ => ⟨x, hasGraphWalk_trans G k₁ k₂ h1 hwx, hxv⟩

private theorem hasGraphWalk_split {V : Type*} (G : UndirGraph V) :
    ∀ r (u v : V), HasGraphWalk G r u v →
      ∀ k ≤ r, ∃ w, HasGraphWalk G k u w ∧ HasGraphWalk G (r - k) w v
  | 0, u, v, h, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; cases h
      exact ⟨u, rfl, rfl⟩
  | r + 1, u, v, ⟨x, hux, hxv⟩, k, hk => by
      by_cases hkr : k = r + 1
      · subst hkr
        exact ⟨v, ⟨x, hux, hxv⟩, by rw [Nat.sub_self]; rfl⟩
      · have hle : k ≤ r := by omega
        obtain ⟨w, h1, h2⟩ := hasGraphWalk_split G r u x hux k hle
        have hsub : r + 1 - k = (r - k) + 1 := by omega
        refine ⟨w, h1, ?_⟩
        rw [hsub]
        exact ⟨x, h2, hxv⟩

private theorem edgeConn_iff_bounded_graphWalk {N : ℕ} (G : UndirGraph (Fin N)) (s t : Fin N) :
    EdgeConn G.edges s t ↔ ∃ r₀, r₀ ≤ N ∧ HasGraphWalk G r₀ s t := by
  constructor
  · intro ⟨k, hk⟩
    classical
    have hex : ∃ r, HasGraphWalk G r s t := ⟨k, (edgeWalk_iff_graphWalk G k s t).mp hk⟩
    let r₀ := Nat.find hex
    have hr₀ : HasGraphWalk G r₀ s t := Nat.find_spec hex
    by_cases hle : r₀ ≤ N
    · exact ⟨r₀, hle, hr₀⟩
    · exfalso
      have hgt : N < r₀ := by omega
      let f : Fin (r₀ + 1) → Fin N := fun i =>
        (hasGraphWalk_split G r₀ s t hr₀ i.1 (Nat.lt_succ_iff.mp i.isLt)).choose
      have hf_spec : ∀ i : Fin (r₀ + 1),
          HasGraphWalk G i.1 s (f i) ∧ HasGraphWalk G (r₀ - i.1) (f i) t := fun i =>
        (hasGraphWalk_split G r₀ s t hr₀ i.1 (Nat.lt_succ_iff.mp i.isLt)).choose_spec
      have hcard : Fintype.card (Fin N) < Fintype.card (Fin (r₀ + 1)) := by
        simp only [Fintype.card_fin]
        omega
      obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hij : i.1 < j.1 ∨ j.1 < i.1 := by
        have := Fin.val_ne_of_ne hne
        omega
      rcases hij with hlt | hlt
      · have hwalk := hasGraphWalk_trans G i.1 (r₀ - j.1) (hf_spec i).1
          (heq ▸ (hf_spec j).2)
        have hlt_len : i.1 + (r₀ - j.1) < r₀ := by omega
        exact Nat.find_min hex hlt_len hwalk
      · have hwalk := hasGraphWalk_trans G j.1 (r₀ - i.1) (hf_spec j).1
          (heq.symm ▸ (hf_spec i).2)
        have hlt_len : j.1 + (r₀ - i.1) < r₀ := by omega
        exact Nat.find_min hex hlt_len hwalk
  · rintro ⟨r₀, _, hr₀⟩
    exact ⟨r₀, (edgeWalk_iff_graphWalk G r₀ s t).mpr hr₀⟩

private def ufVecStep {N : ℕ} (hN : 0 < N)
    (rep : Fin N → Fin (2 ^ Nat.clog 2 N)) (u v : Fin N) :
    Fin N → Fin (2 ^ Nat.clog 2 N) :=
  let ru := min (rep u).1 (N - 1)
  let rv := min (rep v).1 (N - 1)
  if ru = rv then rep
  else
    let lo := min ru rv
    let hi := max ru rv
    fun w => if (rep w).1 = hi then
      ⟨lo, lt_of_le_of_lt (le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
        (lt_of_lt_of_le (by omega : N - 1 < N) (Nat.le_pow_clog (by norm_num) N))⟩
    else rep w

private theorem ufVecStep_symm {N : ℕ} (hN : 0 < N)
    (rep : Fin N → Fin (2 ^ Nat.clog 2 N)) (u v : Fin N) :
    ufVecStep hN rep u v = ufVecStep hN rep v u := by
  unfold ufVecStep
  dsimp only
  by_cases h1 : min (rep u).1 (N - 1) = min (rep v).1 (N - 1)
  · have hA : (if min (rep u).1 (N - 1) = min (rep v).1 (N - 1) then rep else
        fun w => if (rep w).1 = max (min (rep u).1 (N - 1)) (min (rep v).1 (N - 1)) then
          ⟨min (min (rep u).1 (N - 1)) (min (rep v).1 (N - 1)),
            lt_of_le_of_lt (le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
              (lt_of_lt_of_le (by omega : N - 1 < N) (Nat.le_pow_clog (by norm_num) N))⟩
        else rep w) = rep := by
      split_ifs
      rfl
    have hB : (if min (rep v).1 (N - 1) = min (rep u).1 (N - 1) then rep else
        fun w => if (rep w).1 = max (min (rep v).1 (N - 1)) (min (rep u).1 (N - 1)) then
          ⟨min (min (rep v).1 (N - 1)) (min (rep u).1 (N - 1)),
            lt_of_le_of_lt (le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
              (lt_of_lt_of_le (by omega : N - 1 < N) (Nat.le_pow_clog (by norm_num) N))⟩
        else rep w) = rep := by
      split_ifs with h
      · rfl
      · exact absurd h1.symm h
    exact hA.trans hB.symm
  · have h2 : min (rep v).1 (N - 1) ≠ min (rep u).1 (N - 1) := Ne.symm h1
    simp only [h1, h2, ↓reduceIte, Nat.min_comm (min (rep u).1 (N - 1)),
      Nat.max_comm (min (rep u).1 (N - 1))]

/-- `1`-pass-stabilizing `N * Nat.clog 2 N`-bit Union-Find spanning-forest streaming algorithm for
undirected `s-t` reachability: Pass 1 merges component labels `rep : Fin N → Fin N`, Pass 2 is an
exact no-op because every edge's endpoints already share a label. -/
def unionFindUndirReachAlgo (N : ℕ) (hN : 0 < N) (s t : Fin N) :
    MultiPassStreamAlgo (Sym2 (Fin N)) Bool (N * Nat.clog 2 N) where
  init := packFinPow2 (Nat.clog 2 N) N fun v =>
    ⟨v.1, lt_of_lt_of_le v.isLt (Nat.le_pow_clog (by norm_num) N)⟩
  step q e :=
    let rep := unpackFinPow2 (Nat.clog 2 N) N q
    Sym2.lift ⟨fun u v => packFinPow2 (Nat.clog 2 N) N (ufVecStep hN rep u v),
      fun u v => congrArg (packFinPow2 (Nat.clog 2 N) N) (ufVecStep_symm hN rep u v)⟩ e
  decode q :=
    let rep := unpackFinPow2 (Nat.clog 2 N) N q
    decide ((rep s).1 = (rep t).1)

private theorem ufRepVal_iff (x y a b : ℕ) :
    ((if a = max x y then min x y else a) = (if b = max x y then min x y else b)) ↔
      a = b ∨ (a = x ∧ y = b) ∨ (a = y ∧ x = b) := by
  rcases le_total x y with hle | hle
  · simp only [Nat.min_eq_left hle, Nat.max_eq_right hle]
    by_cases ha : a = y <;> by_cases hb : b = y <;> simp [ha, hb] <;> omega
  · simp only [Nat.min_eq_right hle, Nat.max_eq_left hle]
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb] <;> omega

private theorem ufVecStep_preserves {N : ℕ} (hN : 0 < N) (E : Finset (Sym2 (Fin N)))
    (rep : Fin N → Fin (2 ^ Nat.clog 2 N))
    (hlt : ∀ w, (rep w).1 < N)
    (hconn : ∀ a b, (rep a).1 = (rep b).1 ↔ EdgeConn E a b)
    (u v : Fin N) :
    let rep' := ufVecStep hN rep u v
    (∀ w, (rep' w).1 < N) ∧
    (∀ a b, (rep' a).1 = (rep' b).1 ↔ EdgeConn (insert s(u, v) E) a b) := by
  dsimp only
  have hmin : ∀ w, min (rep w).1 (N - 1) = (rep w).1 := fun w =>
    Nat.min_eq_left (Nat.le_pred_of_lt (hlt w))
  by_cases huv : (rep u).1 = (rep v).1
  · have heq : ufVecStep hN rep u v = rep := by
      unfold ufVecStep
      dsimp only
      simp only [hmin v, huv, ↓reduceIte]
    rw [heq]
    refine ⟨hlt, fun a b => ?_⟩
    rw [hconn a b, edgeConn_insert_iff]
    have huvC : EdgeConn E u v := (hconn u v).mp huv
    constructor
    · exact Or.inl
    · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h1
      · exact edgeConn_trans h1 (edgeConn_trans huvC h2)
      · exact edgeConn_trans h1 (edgeConn_trans (edgeConn_symm huvC) h2)
  · have heq : ufVecStep hN rep u v = fun w =>
        if (rep w).1 = max (rep u).1 (rep v).1 then
          ⟨min (rep u).1 (rep v).1,
            lt_of_lt_of_le (lt_of_le_of_lt (Nat.min_le_left _ _) (hlt u))
              (Nat.le_pow_clog (by norm_num) N)⟩
        else rep w := by
      unfold ufVecStep
      dsimp only
      simp only [hmin u, hmin v, huv, ↓reduceIte]
    rw [heq]
    refine ⟨fun w => ?_, fun a b => ?_⟩
    · dsimp only
      split_ifs
      · exact lt_of_le_of_lt (Nat.min_le_left _ _) (hlt u)
      · exact hlt w
    · rw [edgeConn_insert_iff, ← hconn a b, ← hconn a u, ← hconn v b, ← hconn a v, ← hconn u b]
      dsimp only
      have hite : ∀ (r : Fin (2 ^ Nat.clog 2 N)) (P : Prop) [Decidable P] (m : ℕ)
          (hm : m < 2 ^ Nat.clog 2 N),
          ((if P then (⟨m, hm⟩ : Fin (2 ^ Nat.clog 2 N)) else r).1) =
            if P then m else r.1 := fun r P _ m hm => by by_cases hP : P <;> simp [hP]
      rw [hite, hite]
      exact ufRepVal_iff (rep u).1 (rep v).1 (rep a).1 (rep b).1

private theorem unionFindUndirReachAlgo_runPass_inv {N : ℕ} (hN : 0 < N) :
    ∀ (es : List (Sym2 (Fin N))) (E : Finset (Sym2 (Fin N))) (q : Fin (2 ^ (N * Nat.clog 2 N))),
      (∀ w, (unpackFinPow2 (Nat.clog 2 N) N q w).1 < N) →
      (∀ a b, (unpackFinPow2 (Nat.clog 2 N) N q a).1 =
        (unpackFinPow2 (Nat.clog 2 N) N q b).1 ↔ EdgeConn E a b) →
      (∀ w, (unpackFinPow2 (Nat.clog 2 N) N
        ((unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).runPass q es) w).1 < N) ∧
      (∀ a b, (unpackFinPow2 (Nat.clog 2 N) N
          ((unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).runPass q es) a).1 =
        (unpackFinPow2 (Nat.clog 2 N) N
          ((unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).runPass q es) b).1 ↔
        EdgeConn (E ∪ es.toFinset) a b)
  | [], E, q, hlt, hconn => by
      simpa [MultiPassStreamAlgo.runPass] using ⟨hlt, hconn⟩
  | e :: es, E, q, hlt, hconn => by
      induction e using Sym2.ind with
      | _ u v =>
          have hstep_def : (unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).step q s(u, v) =
              packFinPow2 (Nat.clog 2 N) N
                (ufVecStep hN (unpackFinPow2 (Nat.clog 2 N) N q) u v) := rfl
          have ⟨hlt', hconn'⟩ := ufVecStep_preserves hN E (unpackFinPow2 (Nat.clog 2 N) N q)
            hlt hconn u v
          have hlt'' : ∀ w, (unpackFinPow2 (Nat.clog 2 N) N
              ((unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).step q s(u, v)) w).1 < N := by
            intro w; rw [hstep_def, unpackFinPow2_packFinPow2]; exact hlt' w
          have hconn'' : ∀ a b,
              (unpackFinPow2 (Nat.clog 2 N) N
                ((unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).step q s(u, v)) a).1 =
              (unpackFinPow2 (Nat.clog 2 N) N
                ((unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).step q s(u, v)) b).1 ↔
              EdgeConn (insert s(u, v) E) a b := by
            intro a b; rw [hstep_def, unpackFinPow2_packFinPow2]; exact hconn' a b
          have ih := unionFindUndirReachAlgo_runPass_inv hN es (insert s(u, v) E) _ hlt'' hconn''
          have hunion : E ∪ (s(u, v) :: es).toFinset = insert s(u, v) E ∪ es.toFinset := by
            ext x; simp [Finset.mem_union, Finset.mem_insert]
          rw [MultiPassStreamAlgo.runPass, List.foldl_cons, hunion]
          exact ih

private theorem unionFindUndirReachAlgo_step_noop {N : ℕ} (hN : 0 < N) (s t : Fin N)
    (G : UndirGraph (Fin N)) (q : Fin (2 ^ (N * Nat.clog 2 N)))
    (hlt : ∀ w, (unpackFinPow2 (Nat.clog 2 N) N q w).1 < N)
    (hconn : ∀ a b, (unpackFinPow2 (Nat.clog 2 N) N q a).1 =
      (unpackFinPow2 (Nat.clog 2 N) N q b).1 ↔ EdgeConn G.edges a b) :
    ∀ (es : List (Sym2 (Fin N))), (∀ e ∈ es, e ∈ G.edges) →
      (unionFindUndirReachAlgo N hN s t).runPass q es = q
  | [], _ => rfl
  | e :: es, hes => by
      have heG : e ∈ G.edges := hes e List.mem_cons_self
      have hstep : (unionFindUndirReachAlgo N hN s t).step q e = q := by
        induction e using Sym2.ind with
        | _ u v =>
            have huv : EdgeConn G.edges u v := ⟨1, ⟨u, rfl, heG⟩⟩
            have heq : (unpackFinPow2 (Nat.clog 2 N) N q u).1 =
                (unpackFinPow2 (Nat.clog 2 N) N q v).1 := (hconn u v).mpr huv
            have hmin : ∀ w, min (unpackFinPow2 (Nat.clog 2 N) N q w).1 (N - 1) =
                (unpackFinPow2 (Nat.clog 2 N) N q w).1 := fun w =>
              Nat.min_eq_left (Nat.le_pred_of_lt (hlt w))
            change packFinPow2 (Nat.clog 2 N) N
              (ufVecStep hN (unpackFinPow2 (Nat.clog 2 N) N q) u v) = q
            have huf : ufVecStep hN (unpackFinPow2 (Nat.clog 2 N) N q) u v =
                unpackFinPow2 (Nat.clog 2 N) N q := by
              unfold ufVecStep
              dsimp only
              simp only [hmin v, heq, ↓reduceIte]
            rw [huf, packFinPow2_unpackFinPow2]
      rw [MultiPassStreamAlgo.runPass, List.foldl_cons, hstep]
      exact unionFindUndirReachAlgo_step_noop hN s t G q hlt hconn es fun e' he' =>
        hes e' (List.mem_cons_of_mem _ he')

/-- Exact `2`-pass (1-pass-stabilizing) correctness of `unionFindUndirReachAlgo`: uses `N * ⌈log₂ N⌉`
bits and decides undirected `s-t` reachability with zero error under arbitrary edge order. -/
theorem unionFindUndirReachAlgo_twoPass_correct {N : ℕ} (hN : 0 < N) (s t : Fin N)
    (G : UndirGraph (Fin N)) (es : List (Sym2 (Fin N))) (hes : es.toFinset = G.edges) :
    (unionFindUndirReachAlgo N hN s t).evalPasses 2 es = true ↔
      ∃ r₀, r₀ ≤ N ∧ HasGraphWalk G r₀ s t := by
  have hinit_lt : ∀ w, (unpackFinPow2 (Nat.clog 2 N) N
      (unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).init w).1 < N := by
    intro w
    dsimp [unionFindUndirReachAlgo]
    rw [unpackFinPow2_packFinPow2]
    exact w.isLt
  have hinit_conn : ∀ a b,
      (unpackFinPow2 (Nat.clog 2 N) N
        (unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).init a).1 =
      (unpackFinPow2 (Nat.clog 2 N) N
        (unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).init b).1 ↔
      EdgeConn (∅ : Finset (Sym2 (Fin N))) a b := by
    intro a b
    dsimp [unionFindUndirReachAlgo]
    rw [unpackFinPow2_packFinPow2]
    constructor
    · intro h; exact ⟨0, Fin.ext h⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero => cases hk; rfl
      | succ _ => rcases hk with ⟨_, _, he⟩; exact absurd he (Finset.notMem_empty _)
  have hpass1_same : ∀ q,
      (unionFindUndirReachAlgo N hN s t).runPass q es =
        (unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).runPass q es := fun _ => rfl
  have hinit_same : (unionFindUndirReachAlgo N hN s t).init =
      (unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).init := rfl
  have ⟨hlt1, hconn1⟩ := unionFindUndirReachAlgo_runPass_inv hN es ∅ _ hinit_lt hinit_conn
  have hunion : (∅ : Finset (Sym2 (Fin N))) ∪ es.toFinset = G.edges := by simp [hes]
  rw [hunion] at hconn1
  have hq1_noop : (unionFindUndirReachAlgo N hN s t).runPass
      ((unionFindUndirReachAlgo N hN s t).runPass
        (unionFindUndirReachAlgo N hN s t).init es) es =
      (unionFindUndirReachAlgo N hN s t).runPass
        (unionFindUndirReachAlgo N hN s t).init es := by
    refine unionFindUndirReachAlgo_step_noop hN s t G _ ?_ ?_ es
      (fun e he => hes ▸ List.mem_toFinset.mpr he)
    · rw [hpass1_same, hinit_same]; exact hlt1
    · rw [hpass1_same, hinit_same]; exact hconn1
  let q1 := (unionFindUndirReachAlgo N hN s t).runPass (unionFindUndirReachAlgo N hN s t).init es
  have hq1_eq : q1 = (unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).runPass
      (unionFindUndirReachAlgo N hN ⟨0, hN⟩ ⟨0, hN⟩).init es := by
    dsimp only [q1]
    rw [hpass1_same, hinit_same]
  unfold MultiPassStreamAlgo.evalPasses
  rw [(unionFindUndirReachAlgo N hN s t).runPassesFrom_succ_right,
    (unionFindUndirReachAlgo N hN s t).runPassesFrom_succ_right]
  change (unionFindUndirReachAlgo N hN s t).decode
      ((unionFindUndirReachAlgo N hN s t).runPass q1 es) = true ↔ _
  rw [show (unionFindUndirReachAlgo N hN s t).runPass q1 es = q1 from hq1_noop, hq1_eq]
  dsimp only [unionFindUndirReachAlgo]
  rw [decide_eq_true_eq]
  exact (hconn1 s t).trans (edgeConn_iff_bounded_graphWalk G s t)

/-- **Constructive `O(N log N)` Union-Find Refutation of `AssadiRaz20DistinctSTUndirHyp δ`:**
Even after requiring `s ≠ t`, undirected graphs still permit a `1`-pass-stabilizing `N * ⌈log₂ N⌉`-bit
Union-Find algorithm contradicting `S ≥ N ^ (2 - δ)` for all `0 < δ < 1`. -/
theorem assadiRaz20_distinct_st_undir_refuted {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ¬ AssadiRaz20DistinctSTUndirHyp δ := by
  intro hLB
  obtain ⟨N₀, hN₀⟩ := hLB hδ0 hδ1
  obtain ⟨m, hm4, hm_lt⟩ := exists_pow2_log_beats_linear (by linarith : 0 < 1 - δ) 1 (max N₀ 2)
  let N : ℕ := 2 ^ m
  have hNpos : 0 < N := Nat.two_pow_pos m
  have hN_pow_lt : ((1 * m + max N₀ 2 : ℕ) : ℝ) < (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hle : (N : ℝ) ^ (1 - δ) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [Real.rpow_one] at hle
    exact lt_of_lt_of_le hm_lt hle
  have hN_gt_max : max N₀ 2 < N := by
    have hlt_R : ((max N₀ 2 : ℕ) : ℝ) < (N : ℝ) := by
      have hm0 : (0 : ℝ) ≤ ((1 * m : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [Nat.cast_add] at hN_pow_lt
      linarith
    exact_mod_cast hlt_R
  have hN2 : 2 ≤ N := by omega
  have hNN₀ : N₀ ≤ N := by omega
  have hclog : Nat.clog 2 N = m := Nat.clog_pow 2 m (by norm_num)
  let S : ℕ := N * Nat.clog 2 N
  let s : Fin N := ⟨0, by omega⟩
  let t : Fin N := ⟨1, by omega⟩
  have hst : s ≠ t := by simp [s, t]
  let A : RandMultiPassStreamAlgo (Sym2 (Fin N)) Bool S :=
    ⟨1, fun _ => 1, fun _ => by norm_num, by simp, fun _ => unionFindUndirReachAlgo N hNpos s t⟩
  have hA : ∀ (G : UndirGraph (Fin N)) (es : List (Sym2 (Fin N))), es.toFinset = G.edges →
      ∀ (reach : Bool), (reach = true ↔ ∃ r₀, r₀ ≤ N ∧ HasGraphWalk G r₀ s t) →
        1 - (1 / 3 : ℝ) ≤ A.successProb 2 es reach := by
    intro G es hes reach hreach
    have hev : (unionFindUndirReachAlgo N hNpos s t).evalPasses 2 es = true ↔ reach = true :=
      (unionFindUndirReachAlgo_twoPass_correct hNpos s t G es hes).trans hreach.symm
    have hbool : (unionFindUndirReachAlgo N hNpos s t).evalPasses 2 es = reach :=
      Bool.eq_iff_iff.mpr hev
    unfold RandMultiPassStreamAlgo.successProb
    simp [A, hbool]
  have hge := hN₀ N S s t hNN₀ hst A hA
  have hS_eq : (S : ℝ) = (N : ℝ) * (m : ℝ) := by
    dsimp [S]; rw [hclog]; push_cast; rfl
  have hexp : (N : ℝ) ^ (2 - δ) = (N : ℝ) * (N : ℝ) ^ (1 - δ) := by
    have h1 : (2 : ℝ) - δ = 1 + (1 - δ) := by ring
    rw [h1, Real.rpow_add (by positivity : (0 : ℝ) < N), Real.rpow_one]
  have hlt_S : (S : ℝ) < (N : ℝ) ^ (2 - δ) := by
    rw [hS_eq, hexp]
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hm_lt' : (m : ℝ) < (N : ℝ) ^ (1 - δ) := by
      have hm_le : (m : ℝ) ≤ ((1 * m + max N₀ 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 1 * m + max N₀ 2)
      exact lt_of_le_of_lt hm_le hm_lt
    exact mul_lt_mul_of_pos_left hm_lt' hNR
  linarith

/-! ## Section 4: Refutations of `AKSY '20`, `Kapralov '21`, and `Assadi–Sundaresan '23` -/

/-- **`AKSY '20` `k = 0` Promise Ambiguity Witness:**
At `k = 0`, `BHHPromise x y true` and `BHHPromise x y false` hold vacuously (`Fin 0`), so no
algorithm can satisfy both success probabilities simultaneously (`4 / 3 ≤ 1`). -/
theorem aksy20_k0_vacuous_ambiguous {n t p S : ℕ} (ht : 0 < t)
    (x : Fin n → Bool) (y : BHHInput n t 0)
    (A : RandMultiPassStreamAlgo (Sym2 (GCCVert n)) Bool S) :
    (BHHPromise x y true ∧ BHHPromise x y false) ∧
    ¬ (∀ (x' : Fin n → Bool) (y' : BHHInput n t 0) (b : Bool),
        BHHPromise x' y' b →
        1 - (1 / 3 : ℝ) ≤ A.successProb p (gccAliceEdges x' ++ gccBobEdges ht y') b) := by
  have hpT : BHHPromise x y true := fun j => Fin.elim0 j
  have hpF : BHHPromise x y false := fun j => Fin.elim0 j
  refine ⟨⟨hpT, hpF⟩, fun h => ?_⟩
  have htProb := h x y true hpT
  have hfProb := h x y false hpF
  exact not_both_two_thirds_multiPass A p (gccAliceEdges x ++ gccBobEdges ht y)
    (by linarith) (by linarith)

private structure AksyState (n : ℕ) where
  cnt : Fin 4
  wbit : Bool
  x0 : Bool
  x1 : Bool
  x2 : Bool
  v0 : Fin (2 ^ Nat.clog 2 n)
  v1 : Fin (2 ^ Nat.clog 2 n)
  v2 : Fin (2 ^ Nat.clog 2 n)

private def boolBit (b : Bool) : ℕ := if b then 1 else 0

private theorem boolBit_le_one (b : Bool) : boolBit b ≤ 1 := by
  cases b <;> decide

private def finToLog {n : ℕ} (u : Fin n) : Fin (2 ^ Nat.clog 2 n) :=
  ⟨u.1, lt_of_lt_of_le u.isLt (Nat.le_pow_clog (by norm_num) n)⟩

private def packAksyState {n : ℕ} (st : AksyState n) : Fin (2 ^ (6 + 3 * Nat.clog 2 n)) :=
  let flags : Fin (2 ^ 6) :=
    ⟨st.cnt.1 + 4 * boolBit st.wbit + 8 * boolBit st.x0 + 16 * boolBit st.x1 + 32 * boolBit st.x2,
      by
        have hc4 : st.cnt.1 < 4 := st.cnt.isLt
        have hw1 : boolBit st.wbit ≤ 1 := boolBit_le_one st.wbit
        have h01 : boolBit st.x0 ≤ 1 := boolBit_le_one st.x0
        have h11 : boolBit st.x1 ≤ 1 := boolBit_le_one st.x1
        have h21 : boolBit st.x2 ≤ 1 := boolBit_le_one st.x2
        omega⟩
  let verts : Fin (2 ^ (3 * Nat.clog 2 n)) :=
    packFinPow2 (Nat.clog 2 n) 3 fun j =>
      match j.1 with
      | 0 => st.v0
      | 1 => st.v1
      | _ => st.v2
  packPairPow2 flags verts

private def unpackAksyState {n : ℕ} (q : Fin (2 ^ (6 + 3 * Nat.clog 2 n))) : AksyState n :=
  let flags := unpackPairPow2Fst q
  let verts := unpackFinPow2 (Nat.clog 2 n) 3 (unpackPairPow2Snd q)
  { cnt := ⟨flags.1 % 4, Nat.mod_lt _ (by decide)⟩
    wbit := decide ((flags.1 / 4) % 2 = 1)
    x0 := decide ((flags.1 / 8) % 2 = 1)
    x1 := decide ((flags.1 / 16) % 2 = 1)
    x2 := decide ((flags.1 / 32) % 2 = 1)
    v0 := verts ⟨0, by decide⟩
    v1 := verts ⟨1, by decide⟩
    v2 := verts ⟨2, by decide⟩ }

private theorem unpackAksyState_pack {n : ℕ} (st : AksyState n) :
    unpackAksyState (packAksyState st) = st := by
  rcases st with ⟨⟨c, hc⟩, wbit, x0, x1, x2, v0, v1, v2⟩
  simp only [unpackAksyState, packAksyState, unpackPairPow2Fst_pack, unpackPairPow2Snd_pack,
    unpackFinPow2_packFinPow2]
  have hbw : (decide (((c + 4 * boolBit wbit + 8 * boolBit x0 + 16 * boolBit x1 + 32 * boolBit x2) /
      4) % 2 = 1)) = wbit := by
    cases wbit <;> cases x0 <;> cases x1 <;> cases x2 <;> simp [boolBit] <;> omega
  have hb0 : (decide (((c + 4 * boolBit wbit + 8 * boolBit x0 + 16 * boolBit x1 + 32 * boolBit x2) /
      8) % 2 = 1)) = x0 := by
    cases wbit <;> cases x0 <;> cases x1 <;> cases x2 <;> simp [boolBit] <;> omega
  have hb1 : (decide (((c + 4 * boolBit wbit + 8 * boolBit x0 + 16 * boolBit x1 + 32 * boolBit x2) /
      16) % 2 = 1)) = x1 := by
    cases wbit <;> cases x0 <;> cases x1 <;> cases x2 <;> simp [boolBit] <;> omega
  have hb2 : (decide (((c + 4 * boolBit wbit + 8 * boolBit x0 + 16 * boolBit x1 + 32 * boolBit x2) /
      32) % 2 = 1)) = x2 := by
    cases wbit <;> cases x0 <;> cases x1 <;> cases x2 <;> simp [boolBit] <;> omega
  have hcnt : (c + 4 * boolBit wbit + 8 * boolBit x0 + 16 * boolBit x1 + 32 * boolBit x2) % 4 = c := by
    cases wbit <;> cases x0 <;> cases x1 <;> cases x2 <;> simp [boolBit] <;> omega
  simp only [hcnt, hbw, hb0, hb1, hb2]

private def aksyBobTrueVert {n : ℕ} (hn : 0 < n) (a b : GCCVert n) : Fin n :=
  if a.2.1 != b.2.1 then (if a.2.1 then a.1 else b.1) else ⟨0, hn⟩

private theorem aksyBobTrueVert_symm {n : ℕ} (hn : 0 < n) (a b : GCCVert n) :
    aksyBobTrueVert hn a b = aksyBobTrueVert hn b a := by
  unfold aksyBobTrueVert
  cases a.2.1 <;> cases b.2.1 <;> rfl

private def aksyStepFn {n : ℕ} (hn : 0 < n) (st : AksyState n) (a b : GCCVert n) : AksyState n :=
  if a.1 = b.1 then
    if st.cnt.1 = 3 then
      let xi := xor a.2.2 b.2.2
      if a.1.1 = st.v0.1 then { st with x0 := xi }
      else if a.1.1 = st.v1.1 then { st with x1 := xi }
      else if a.1.1 = st.v2.1 then { st with x2 := xi }
      else st
    else st
  else
    let u : Fin (2 ^ Nat.clog 2 n) :=
      ⟨(aksyBobTrueVert hn a b).1,
        lt_of_lt_of_le (aksyBobTrueVert hn a b).isLt (Nat.le_pow_clog (by norm_num) n)⟩
    let w' := st.wbit || (a.2.2 != b.2.2)
    if st.cnt.1 = 0 then
      { st with cnt := ⟨1, by decide⟩, wbit := w', v0 := u }
    else if st.cnt.1 = 1 then
      if u.1 = st.v0.1 then { st with wbit := w' }
      else { st with cnt := ⟨2, by decide⟩, wbit := w', v1 := u }
    else if st.cnt.1 = 2 then
      if u.1 = st.v0.1 ∨ u.1 = st.v1.1 then { st with wbit := w' }
      else { st with cnt := ⟨3, by decide⟩, wbit := w', v2 := u }
    else
      { st with wbit := w' }

private theorem aksyStepFn_symm {n : ℕ} (hn : 0 < n) (st : AksyState n) (a b : GCCVert n) :
    aksyStepFn hn st a b = aksyStepFn hn st b a := by
  unfold aksyStepFn
  by_cases hab : a.1 = b.1
  · simp only [hab, ↓reduceIte]
    rw [Bool.xor_comm a.2.2 b.2.2]
  · have hba : b.1 ≠ a.1 := Ne.symm hab
    have hbne : (a.2.2 != b.2.2) = (b.2.2 != a.2.2) := by cases a.2.2 <;> cases b.2.2 <;> rfl
    simp only [hab, hba, ↓reduceIte, aksyBobTrueVert_symm hn a b, hbne]

/-- Deterministic `2`-pass-stabilizing (`6 + 3 * ⌈log₂ n⌉`-bit) streaming algorithm for `k = 1`,
`t = 3` `AKSY '20` `Gap-Cycle-Counting`: Pass 1 extracts the 3 hyperedge vertices `{v₀, v₁, v₂}`
and flip bit `w 0` from Bob's cycle edges (`u.1 ≠ v.1`), Pass 2+ records `x(v₀), x(v₁), x(v₂)`
from Alice's edges (`u.1 = v.1`), and `decode` outputs `x(v₀) ⊕ x(v₁) ⊕ x(v₂) ⊕ w 0`. -/
def aksyK1T3Algo (n : ℕ) (hn : 0 < n) :
    MultiPassStreamAlgo (Sym2 (GCCVert n)) Bool (6 + 3 * Nat.clog 2 n) where
  init := packAksyState
    { cnt := ⟨0, by decide⟩, wbit := false, x0 := false, x1 := false, x2 := false,
      v0 := ⟨0, Nat.two_pow_pos _⟩, v1 := ⟨0, Nat.two_pow_pos _⟩, v2 := ⟨0, Nat.two_pow_pos _⟩ }
  step q e :=
    Sym2.lift ⟨fun a b => packAksyState (aksyStepFn hn (unpackAksyState q) a b),
      fun a b => congrArg packAksyState (aksyStepFn_symm hn (unpackAksyState q) a b)⟩ e
  decode q :=
    let st := unpackAksyState q
    xor (xor st.x0 (xor st.x1 st.x2)) st.wbit

private def aksyStepSym {n : ℕ} (hn : 0 < n) (st : AksyState n) (e : Sym2 (GCCVert n)) :
    AksyState n :=
  Sym2.lift ⟨aksyStepFn hn st, aksyStepFn_symm hn st⟩ e

private theorem aksyStep_pack {n : ℕ} (hn : 0 < n) (st : AksyState n)
    (e : Sym2 (GCCVert n)) :
    (aksyK1T3Algo n hn).step (packAksyState st) e =
      packAksyState (aksyStepSym hn st e) := by
  induction e using Sym2.ind with
  | _ a b =>
      change packAksyState (aksyStepFn hn (unpackAksyState (packAksyState st)) a b) =
        packAksyState (aksyStepFn hn st a b)
      rw [unpackAksyState_pack]

private theorem aksy_runPass_pack {n : ℕ} (hn : 0 < n) :
    ∀ (es : List (Sym2 (GCCVert n))) (st : AksyState n),
      (aksyK1T3Algo n hn).runPass (packAksyState st) es =
        packAksyState (es.foldl (aksyStepSym hn) st)
  | [], _ => rfl
  | e :: es, st => by
      rw [MultiPassStreamAlgo.runPass, List.foldl_cons, aksyStep_pack]
      exact aksy_runPass_pack hn es (aksyStepSym hn st e)

private theorem aksy_alice_fold_cnt0 {n : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    (st : AksyState n) (hcnt : st.cnt.1 = 0) :
    (gccAliceEdges x).foldl (aksyStepSym hn) st = st := by
  have hgen : ∀ (L : List (Fin n)) (s : AksyState n), s.cnt.1 = 0 →
      (L.flatMap fun i =>
        [s((i, false, false), gccAliceStep x i false),
         s((i, false, true), gccAliceStep x i true)]).foldl (aksyStepSym hn) s = s := by
    intro L
    induction L with
    | nil => intro s _; rfl
    | cons i L ih =>
        intro s hs
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hs1 : aksyStepSym hn s s((i, false, false), gccAliceStep x i false) = s := by
          simp [aksyStepSym, aksyStepFn, gccAliceStep, hs]
        have hs2 : aksyStepSym hn s s((i, false, true), gccAliceStep x i true) = s := by
          simp [aksyStepSym, aksyStepFn, gccAliceStep, hs]
        rw [hs1, hs2]
        exact ih s hs
  exact hgen (List.finRange n) st hcnt

private theorem aksy_bob_step_spec {n : ℕ} (hn : 0 < n) (st : AksyState n)
    (u v : Fin n) (tr flip : Bool) (hne : u ≠ v) :
    aksyStepSym hn st s((u, true, tr), (v, false, xor tr flip)) =
      let uv : Fin (2 ^ Nat.clog 2 n) :=
        ⟨u.1, lt_of_lt_of_le u.isLt (Nat.le_pow_clog (by norm_num) n)⟩
      let w' := st.wbit || flip
      if st.cnt.1 = 0 then
        { st with cnt := ⟨1, by decide⟩, wbit := w', v0 := uv }
      else if st.cnt.1 = 1 then
        if uv.1 = st.v0.1 then { st with wbit := w' }
        else { st with cnt := ⟨2, by decide⟩, wbit := w', v1 := uv }
      else if st.cnt.1 = 2 then
        if uv.1 = st.v0.1 ∨ uv.1 = st.v1.1 then { st with wbit := w' }
        else { st with cnt := ⟨3, by decide⟩, wbit := w', v2 := uv }
      else
        { st with wbit := w' } := by
  dsimp only [aksyStepSym]
  rw [Sym2.lift_mk]
  unfold aksyStepFn aksyBobTrueVert
  have hneq : ((u, true, tr) : GCCVert n).1 ≠ ((v, false, xor tr flip) : GCCVert n).1 := hne
  have hxor : (tr != xor tr flip) = flip := by cases tr <;> cases flip <;> rfl
  simp only [hneq, ↓reduceIte, Bool.bne_false, hxor]

private theorem aksy_bob_step_cnt3 {n : ℕ} (hn : 0 < n) (st : AksyState n)
    (u v : Fin n) (tr flip : Bool) (hne : u ≠ v) (hc3 : st.cnt.1 = 3)
    (hw : (st.wbit || flip) = st.wbit) :
    aksyStepSym hn st s((u, true, tr), (v, false, xor tr flip)) = st := by
  rw [aksy_bob_step_spec hn st u v tr flip hne]
  rcases st with ⟨cnt, wbit, x0, x1, x2, v0, v1, v2⟩
  dsimp only at hc3 hw ⊢
  simp [hc3, hw]

private theorem aksy_bob_pass1 {n : ℕ} (hn : 0 < n) (y : BHHInput n 3 1) (st : AksyState n)
    (hc0 : st.cnt.1 = 0) (hw0 : st.wbit = false) :
    (gccBobEdges (by omega : 0 < 3) y).foldl (aksyStepSym hn) st =
      { st with
        cnt := ⟨3, by decide⟩
        wbit := y.w 0
        v0 := finToLog (y.M.vert 0 0)
        v1 := finToLog (y.M.vert 0 1)
        v2 := finToLog (y.M.vert 0 2) } := by
  have hv01 : y.M.vert 0 0 ≠ y.M.vert 0 1 := fun h => by
    have := y.M.inj (a₁ := (0, 0)) (a₂ := (0, 1)) h
    simp at this
  have hv02 : y.M.vert 0 0 ≠ y.M.vert 0 2 := fun h => by
    have := y.M.inj (a₁ := (0, 0)) (a₂ := (0, 2)) h
    simp at this
  have hv12 : y.M.vert 0 1 ≠ y.M.vert 0 2 := fun h => by
    have := y.M.inj (a₁ := (0, 1)) (a₂ := (0, 2)) h
    simp at this
  have hv01' : (y.M.vert 0 1).1 ≠ (y.M.vert 0 0).1 := fun h => hv01 (Fin.ext h.symm)
  have hv02' : (y.M.vert 0 2).1 ≠ (y.M.vert 0 0).1 := fun h => hv02 (Fin.ext h.symm)
  have hv12' : (y.M.vert 0 2).1 ≠ (y.M.vert 0 1).1 := fun h => hv12 (Fin.ext h.symm)
  have h1 : List.finRange 1 = [0] := by decide
  have h3 : List.finRange 3 = [0, 1, 2] := by decide
  unfold gccBobEdges
  rw [h1, h3]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  have hb00 : gccBobStep (by omega : 0 < 3) y 0 0 false =
      (y.M.vert 0 1, false, xor false false) := rfl
  have hb01 : gccBobStep (by omega : 0 < 3) y 0 0 true =
      (y.M.vert 0 1, false, xor true false) := rfl
  have hb10 : gccBobStep (by omega : 0 < 3) y 0 1 false =
      (y.M.vert 0 2, false, xor false false) := rfl
  have hb11 : gccBobStep (by omega : 0 < 3) y 0 1 true =
      (y.M.vert 0 2, false, xor true false) := rfl
  have hb20 : gccBobStep (by omega : 0 < 3) y 0 2 false =
      (y.M.vert 0 0, false, xor false (y.w 0)) := rfl
  have hb21 : gccBobStep (by omega : 0 < 3) y 0 2 true =
      (y.M.vert 0 0, false, xor true (y.w 0)) := rfl
  rw [hb00, aksy_bob_step_spec hn _ _ _ false false hv01]
  simp [hc0, hw0]
  rw [hb01, aksy_bob_step_spec hn _ _ _ true false hv01]
  simp
  rw [hb10, aksy_bob_step_spec hn _ _ _ false false hv12]
  simp [hv01']
  rw [hb11, aksy_bob_step_spec hn _ _ _ true false hv12]
  simp
  rw [hb20, aksy_bob_step_spec hn _ _ _ false (y.w 0) hv02.symm]
  simp [hv02', hv12']
  rw [hb21, aksy_bob_step_cnt3 hn _ _ _ true (y.w 0) hv02.symm rfl (by simp)]
  rfl

private theorem aksy_bob_fold_cnt3 {n : ℕ} (hn : 0 < n) (y : BHHInput n 3 1) (st : AksyState n)
    (hc3 : st.cnt.1 = 3) (hw : st.wbit = y.w 0) :
    (gccBobEdges (by omega : 0 < 3) y).foldl (aksyStepSym hn) st = st := by
  have hv01 : y.M.vert 0 0 ≠ y.M.vert 0 1 := fun h => by
    have := y.M.inj (a₁ := (0, 0)) (a₂ := (0, 1)) h
    simp at this
  have hv02 : y.M.vert 0 0 ≠ y.M.vert 0 2 := fun h => by
    have := y.M.inj (a₁ := (0, 0)) (a₂ := (0, 2)) h
    simp at this
  have hv12 : y.M.vert 0 1 ≠ y.M.vert 0 2 := fun h => by
    have := y.M.inj (a₁ := (0, 1)) (a₂ := (0, 2)) h
    simp at this
  have h1 : List.finRange 1 = [0] := by decide
  have h3 : List.finRange 3 = [0, 1, 2] := by decide
  unfold gccBobEdges
  rw [h1, h3]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  have hb00 : gccBobStep (by omega : 0 < 3) y 0 0 false =
      (y.M.vert 0 1, false, xor false false) := rfl
  have hb01 : gccBobStep (by omega : 0 < 3) y 0 0 true =
      (y.M.vert 0 1, false, xor true false) := rfl
  have hb10 : gccBobStep (by omega : 0 < 3) y 0 1 false =
      (y.M.vert 0 2, false, xor false false) := rfl
  have hb11 : gccBobStep (by omega : 0 < 3) y 0 1 true =
      (y.M.vert 0 2, false, xor true false) := rfl
  have hb20 : gccBobStep (by omega : 0 < 3) y 0 2 false =
      (y.M.vert 0 0, false, xor false (y.w 0)) := rfl
  have hb21 : gccBobStep (by omega : 0 < 3) y 0 2 true =
      (y.M.vert 0 0, false, xor true (y.w 0)) := rfl
  rw [hb00, aksy_bob_step_cnt3 hn st _ _ false false hv01 hc3 (by simp)]
  rw [hb01, aksy_bob_step_cnt3 hn st _ _ true false hv01 hc3 (by simp)]
  rw [hb10, aksy_bob_step_cnt3 hn st _ _ false false hv12 hc3 (by simp)]
  rw [hb11, aksy_bob_step_cnt3 hn st _ _ true false hv12 hc3 (by simp)]
  rw [hb20, aksy_bob_step_cnt3 hn st _ _ false (y.w 0) hv02.symm hc3 (by simp [hw])]
  rw [hb21, aksy_bob_step_cnt3 hn st _ _ true (y.w 0) hv02.symm hc3 (by simp [hw])]

private theorem aksy_alice_fold_cnt3 {n : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    (v0 v1 v2 : Fin n) (hv01 : v0 ≠ v1) (hv02 : v0 ≠ v2) (hv12 : v1 ≠ v2)
    (st : AksyState n) (hc3 : st.cnt.1 = 3)
    (hs0 : st.v0.1 = v0.1) (hs1 : st.v1.1 = v1.1) (hs2 : st.v2.1 = v2.1) :
    (gccAliceEdges x).foldl (aksyStepSym hn) st =
      { st with x0 := x v0, x1 := x v1, x2 := x v2 } := by
  have hgen : ∀ (L : List (Fin n)) (s : AksyState n), s.cnt.1 = 3 →
      s.v0.1 = v0.1 → s.v1.1 = v1.1 → s.v2.1 = v2.1 →
      (L.flatMap fun i =>
        [s((i, false, false), gccAliceStep x i false),
         s((i, false, true), gccAliceStep x i true)]).foldl (aksyStepSym hn) s =
        { s with
          x0 := if v0 ∈ L then x v0 else s.x0
          x1 := if v1 ∈ L then x v1 else s.x1
          x2 := if v2 ∈ L then x v2 else s.x2 } := by
    intro L
    induction L with
    | nil =>
        intro s _ _ _ _
        simp
    | cons i L ih =>
        intro s hsc h0 h1 h2
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hstep_i : ∀ (tr : Bool) (s' : AksyState n), s'.cnt.1 = 3 →
            s'.v0.1 = v0.1 → s'.v1.1 = v1.1 → s'.v2.1 = v2.1 →
            aksyStepSym hn s' s((i, false, tr), gccAliceStep x i tr) =
              if i = v0 then { s' with x0 := x v0 }
              else if i = v1 then { s' with x1 := x v1 }
              else if i = v2 then { s' with x2 := x v2 }
              else s' := by
          intro tr s' hsc' h0' h1' h2'
          dsimp only [aksyStepSym]
          rw [Sym2.lift_mk]
          unfold aksyStepFn gccAliceStep
          have hxor : xor tr (xor tr (x i)) = x i := by cases tr <;> cases x i <;> rfl
          simp only [↓reduceIte, hsc', hxor, h0', h1', h2']
          by_cases hi0 : i = v0
          · subst hi0; simp
          · have hi0' : i.1 ≠ v0.1 := fun h => hi0 (Fin.ext h)
            by_cases hi1 : i = v1
            · subst hi1; simp [hi0, hi0']
            · have hi1' : i.1 ≠ v1.1 := fun h => hi1 (Fin.ext h)
              by_cases hi2 : i = v2
              · subst hi2; simp [hi0, hi0', hi1, hi1']
              · have hi2' : i.1 ≠ v2.1 := fun h => hi2 (Fin.ext h)
                simp [hi0, hi0', hi1, hi1', hi2, hi2']
        rw [hstep_i false s hsc h0 h1 h2]
        by_cases hi0 : i = v0
        · subst hi0
          simp only [↓reduceIte, List.mem_cons, true_or]
          rw [hstep_i true { s with x0 := x i } hsc h0 h1 h2]
          simp only [↓reduceIte]
          rw [ih { s with x0 := x i } hsc h0 h1 h2]
          have hv10 : v1 ≠ i := hv01.symm
          have hv20 : v2 ≠ i := hv02.symm
          simp [hv10, hv20]
        · by_cases hi1 : i = v1
          · subst hi1
            simp only [hi0, ↓reduceIte, List.mem_cons, true_or]
            rw [hstep_i true { s with x1 := x i } hsc h0 h1 h2]
            simp only [hi0, ↓reduceIte]
            rw [ih { s with x1 := x i } hsc h0 h1 h2]
            have hv01' : v0 ≠ i := hv01
            have hv21 : v2 ≠ i := hv12.symm
            simp [hv01', hv21]
          · by_cases hi2 : i = v2
            · subst hi2
              simp only [hi0, hi1, ↓reduceIte, List.mem_cons, true_or]
              rw [hstep_i true { s with x2 := x i } hsc h0 h1 h2]
              simp only [hi0, hi1, ↓reduceIte]
              rw [ih { s with x2 := x i } hsc h0 h1 h2]
              simp [hv02, hv12]
            · simp only [hi0, hi1, hi2, ↓reduceIte, List.mem_cons]
              rw [hstep_i true s hsc h0 h1 h2]
              simp only [hi0, hi1, hi2, ↓reduceIte]
              rw [ih s hsc h0 h1 h2]
              have hv0i : v0 ≠ i := Ne.symm hi0
              have hv1i : v1 ≠ i := Ne.symm hi1
              have hv2i : v2 ≠ i := Ne.symm hi2
              simp [hv0i, hv1i, hv2i]
  have hfull := hgen (List.finRange n) st hc3 hs0 hs1 hs2
  simpa [gccAliceEdges, List.mem_finRange] using hfull

/-- Exact `4`-pass correctness of `aksyK1T3Algo` on `k = 1, t = 3` `Gap-Cycle-Counting` using
only `6 + 3 * ⌈log₂ n⌉` bits of space (`O(log n)`). -/
theorem aksyK1T3Algo_fourPass_correct {n : ℕ} (hn : 0 < n)
    (x : Fin n → Bool) (y : BHHInput n 3 1) (b : Bool) (hb : BHHPromise x y b) :
    (aksyK1T3Algo n hn).evalPasses 4 (gccAliceEdges x ++ gccBobEdges (by omega : 0 < 3) y) = b := by
  let st0 : AksyState n :=
    { cnt := ⟨0, by decide⟩, wbit := false, x0 := false, x1 := false, x2 := false,
      v0 := ⟨0, Nat.two_pow_pos _⟩, v1 := ⟨0, Nat.two_pow_pos _⟩, v2 := ⟨0, Nat.two_pow_pos _⟩ }
  let v0 := y.M.vert 0 0
  let v1 := y.M.vert 0 1
  let v2 := y.M.vert 0 2
  have hv01 : v0 ≠ v1 := fun h => by
    have := y.M.inj (a₁ := (0, 0)) (a₂ := (0, 1)) h
    simp at this
  have hv02 : v0 ≠ v2 := fun h => by
    have := y.M.inj (a₁ := (0, 0)) (a₂ := (0, 2)) h
    simp at this
  have hv12 : v1 ≠ v2 := fun h => by
    have := y.M.inj (a₁ := (0, 1)) (a₂ := (0, 2)) h
    simp at this
  let st1 : AksyState n :=
    { st0 with
      cnt := ⟨3, by decide⟩
      wbit := y.w 0
      v0 := finToLog v0
      v1 := finToLog v1
      v2 := finToLog v2 }
  let st2 : AksyState n := { st1 with x0 := x v0, x1 := x v1, x2 := x v2 }
  have hp1 : (aksyK1T3Algo n hn).runPass (packAksyState st0)
      (gccAliceEdges x ++ gccBobEdges (by omega : 0 < 3) y) = packAksyState st1 := by
    rw [aksy_runPass_pack, List.foldl_append, aksy_alice_fold_cnt0 hn x st0 rfl,
      aksy_bob_pass1 hn y st0 rfl rfl]
  have hp2 : (aksyK1T3Algo n hn).runPass (packAksyState st1)
      (gccAliceEdges x ++ gccBobEdges (by omega : 0 < 3) y) = packAksyState st2 := by
    rw [aksy_runPass_pack, List.foldl_append,
      aksy_alice_fold_cnt3 hn x v0 v1 v2 hv01 hv02 hv12 st1 rfl rfl rfl rfl,
      aksy_bob_fold_cnt3 hn y st2 rfl rfl]
  have hp3 : (aksyK1T3Algo n hn).runPass (packAksyState st2)
      (gccAliceEdges x ++ gccBobEdges (by omega : 0 < 3) y) = packAksyState st2 := by
    rw [aksy_runPass_pack, List.foldl_append,
      aksy_alice_fold_cnt3 hn x v0 v1 v2 hv01 hv02 hv12 st2 rfl rfl rfl rfl]
    have heq : { st2 with x0 := x v0, x1 := x v1, x2 := x v2 } = st2 := rfl
    rw [heq, aksy_bob_fold_cnt3 hn y st2 rfl rfl]
  unfold MultiPassStreamAlgo.evalPasses
  change (aksyK1T3Algo n hn).decode
    ((aksyK1T3Algo n hn).runPassesFrom
      (gccAliceEdges x ++ gccBobEdges (by omega : 0 < 3) y) 4 (packAksyState st0)) = b
  rw [(aksyK1T3Algo n hn).runPassesFrom_succ_right,
    (aksyK1T3Algo n hn).runPassesFrom_succ_right,
    (aksyK1T3Algo n hn).runPassesFrom_succ_right,
    (aksyK1T3Algo n hn).runPassesFrom_succ_right]
  dsimp only [MultiPassStreamAlgo.runPassesFrom]
  rw [hp1, hp2, hp3, hp3]
  dsimp only [aksyK1T3Algo]
  rw [unpackAksyState_pack]
  have hpar := hb 0
  have hpar_exp : y.M.parity x 0 = xor (x v0) (xor (x v1) (x v2)) := by
    unfold Hypermatching.parity foldXor
    have h3 : List.finRange 3 = [0, 1, 2] := by decide
    rw [h3]
    simp only [List.foldl_cons, List.foldl_nil, Bool.false_xor, Bool.xor_assoc]
    rfl
  rw [hpar_exp] at hpar
  dsimp only [st2, st1]
  rw [hpar]
  cases y.w 0 <;> cases b <;> decide

/-- **Direct Constructive Refutation of `AKSY20MultiPassCycleCountingHypothesis c d` for ALL `c, d`:**
At `t = 3, p = 4, k = 1`, `aksyK1T3Algo` solves every `BHHPromise x y b` instance in `4` passes and
`6 + 3 * ⌈log₂ n⌉` bits (`O(log n)`), beating `n ^ (1 - 3^(-c / 4)) / 4 ^ d` for sufficiently large
power-of-`2` `n = 2 ^ m ≥ 384`. -/
theorem aksy20_refuted_all (c d : ℝ) : ¬ AKSY20MultiPassCycleCountingHypothesis c d := by
  intro hLB
  rcases hLB with ⟨hc, hd, hall⟩
  have hdiv_pos : 0 < c / (4 : ℝ) := by positivity
  have h3gt : (1 : ℝ) < (3 : ℝ) ^ (c / (4 : ℝ)) := Real.one_lt_rpow (by norm_num) hdiv_pos
  have hγ_pos : 0 < 1 - 1 / (3 : ℝ) ^ (c / (4 : ℝ)) := by
    have hinv : 1 / (3 : ℝ) ^ (c / (4 : ℝ)) < 1 := (div_lt_one (by positivity)).mpr h3gt
    linarith
  have hγ_le1 : 1 - 1 / (3 : ℝ) ^ (c / (4 : ℝ)) ≤ 1 := by
    have : 0 ≤ 1 / (3 : ℝ) ^ (c / (4 : ℝ)) := by positivity
    linarith
  let D : ℕ := Nat.ceil ((4 : ℝ) ^ d) + 1
  have hD_pos : (0 : ℝ) < D := by positivity
  have h4d_le : (4 : ℝ) ^ d ≤ (D : ℝ) := by
    have h1 : (4 : ℝ) ^ d ≤ Nat.ceil ((4 : ℝ) ^ d) := Nat.le_ceil _
    have h2 : (Nat.ceil ((4 : ℝ) ^ d) : ℝ) ≤ D := by exact_mod_cast Nat.le_succ _
    exact le_trans h1 h2
  obtain ⟨m, hm4, hm_lt⟩ :=
    exists_pow2_log_beats_linear hγ_pos (3 * D) (6 * D + 384)
  let n : ℕ := 2 ^ m
  have hn0 : 0 < n := Nat.two_pow_pos m
  have hclog : Nat.clog 2 n = m := Nat.clog_pow 2 m (by norm_num)
  have hn384 : 384 ≤ n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hle : (n : ℝ) ^ (1 - 1 / (3 : ℝ) ^ (c / (4 : ℝ))) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hγ_le1
    rw [Real.rpow_one] at hle
    have h384_lt : (384 : ℝ) ≤ ((3 * D * m + (6 * D + 384) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 384 ≤ 3 * D * m + (6 * D + 384))
    have hltR : (384 : ℝ) < n := lt_of_le_of_lt h384_lt (lt_of_lt_of_le hm_lt hle)
    have hltN : 384 < n := by exact_mod_cast hltR
    omega
  let S : ℕ := 6 + 3 * Nat.clog 2 n
  let A : RandMultiPassStreamAlgo (Sym2 (GCCVert n)) Bool S :=
    ⟨1, fun _ => 1, fun _ => by norm_num, by simp, fun _ => aksyK1T3Algo n hn0⟩
  have hA : ∀ (x : Fin n → Bool) (y : BHHInput n 3 1) (b : Bool),
      BHHPromise x y b →
      1 - (1 / 3 : ℝ) ≤ A.successProb 4 (gccAliceEdges x ++ gccBobEdges (by omega) y) b := by
    intro x y b hb
    have hev := aksyK1T3Algo_fourPass_correct hn0 x y b hb
    unfold RandMultiPassStreamAlgo.successProb
    simp [A, hev]
  have hge := hall 4 3 1 n S (by decide) (by decide) (by omega) A hA
  have hmul : (S : ℝ) * (4 : ℝ) ^ d ≤ ((3 * D * m + (6 * D + 384) : ℕ) : ℝ) := by
    have hS_eq : (S : ℝ) = ((3 * m + 6 : ℕ) : ℝ) := by
      dsimp [S]; rw [hclog]; push_cast; ring
    rw [hS_eq]
    calc ((3 * m + 6 : ℕ) : ℝ) * (4 : ℝ) ^ d
        ≤ ((3 * m + 6 : ℕ) : ℝ) * D :=
          mul_le_mul_of_nonneg_left h4d_le (Nat.cast_nonneg _)
      _ ≤ ((3 * D * m + (6 * D + 384) : ℕ) : ℝ) := by push_cast; nlinarith
  have hpow4d : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
  have hlt_S : (S : ℝ) < (n : ℝ) ^ (1 - 1 / (3 : ℝ) ^ (c / (4 : ℝ))) / (4 : ℝ) ^ d := by
    rw [lt_div_iff₀ hpow4d]
    exact lt_of_le_of_lt hmul hm_lt
  simpa using not_le_of_gt hlt_S hge

/-- **Untouched `Kapralov21EdgeArrivalLBHypothesis` Vacuity Above `1 - 1 / (1 + ln 2)`:**
When `1 - 1 / (1 + Real.log 2) < ε`, the required acceptance interval `[(1 / (1 + ln 2) + ε) * 1, 1]`
on a single-edge matching `G₁` (`maxMatchingSize G₁ = 1`) is empty, forcing `0 ≥ 2/3`. Hence
`Kapralov21EdgeArrivalLBHypothesis ε c ↔ 0 < c`. -/
theorem kapralov21_vacuous_above_threshold {ε : ℝ} (hε : 1 - 1 / (1 + Real.log 2) < ε)
    (c : ℝ) :
    Kapralov21EdgeArrivalLBHypothesis ε c ↔ 0 < c := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfrac_lt1 : 1 / (1 + Real.log 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hε0 : 0 < ε := by linarith
  constructor
  · intro h; exact (h hε0).1
  · intro hc _
    refine ⟨hc, fun n S hn A hA => ?_⟩
    exfalso
    let u0 : Fin (2 * n) := ⟨0, by omega⟩
    let u1 : Fin (2 * n) := ⟨1, by omega⟩
    have huv : u0 ≠ u1 := by simp [u0, u1]
    let G₁ : UndirGraph (Fin (2 * n)) :=
      ⟨{s(u0, u1)}, fun e he => by
        rw [Finset.mem_singleton] at he
        subst he
        simpa [Sym2.mk_isDiag_iff] using huv⟩
    have hm_le : maxMatchingSize G₁ ≤ 1 := by
      refine Finset.sup_le fun M hM => ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hM
      calc M.card ≤ G₁.edges.card := Finset.card_le_card hM.1
        _ = 1 := by simp [G₁]
    have hm_ge : 1 ≤ maxMatchingSize G₁ := by
      have hsub : ({s(u0, u1)} : Finset (Sym2 (Fin (2 * n)))) ⊆ G₁.edges := Subset.rfl
      have hM : IsMatching ({s(u0, u1)} : Finset (Sym2 (Fin (2 * n)))) := by
        refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
        · rw [Finset.mem_singleton] at he; subst he; simpa [Sym2.mk_isDiag_iff] using huv
        · rw [Finset.mem_singleton] at he₁ he₂; subst he₁; subst he₂; exact absurd rfl hne
      calc 1 = ({s(u0, u1)} : Finset (Sym2 (Fin (2 * n)))).card := by simp
        _ ≤ maxMatchingSize G₁ := card_le_maxMatchingSize G₁ _ hsub hM
    have hm1 : (maxMatchingSize G₁ : ℝ) = 1 := by
      exact_mod_cast (le_antisymm hm_le hm_ge)
    have hprob := hA G₁ G₁.edges.toList (by simp)
    have hempty : ∀ r, ¬ ((1 / (1 + Real.log 2) + ε) * (maxMatchingSize G₁ : ℝ) ≤
        ((A.algo r).eval G₁.edges.toList : ℝ) ∧
        ((A.algo r).eval G₁.edges.toList : ℝ) ≤ maxMatchingSize G₁) := by
      intro r ⟨hl, hr⟩
      rw [hm1, mul_one] at hl
      rw [hm1] at hr
      linarith
    have hsum0 : (∑ r, if ((1 / (1 + Real.log 2) + ε) * (maxMatchingSize G₁ : ℝ) ≤
        ((A.algo r).eval G₁.edges.toList : ℝ) ∧
        ((A.algo r).eval G₁.edges.toList : ℝ) ≤ maxMatchingSize G₁)
        then A.μ r else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => ite_eq_right_iff.mpr fun h => absurd h (hempty r)
    linarith

/-- Exact `(offDiagPairs N).length`-bit (`C(N, 2)`) off-diagonal edge-bitmap streaming algorithm
for exact maximum matching size on `Fin N` (`496` bits when `N = 32`). -/
noncomputable def edgeBitmapMatchingAlgo (N : ℕ) :
    OnePassStreamAlgo (Sym2 (Fin N)) ℕ (offDiagPairs N).length where
  init := packBoolVec (offDiagPairs N).length fun _ => false
  step q e := edgeBitmapStep N q e
  decode q := maxMatchingSize (decodeEdgeBitmapGraph N q)

/-- **Constructive Refutation of `Kapralov21EdgeArrivalLBHypothesis ε c` at `n = 16` (`2 ≤ c`):**
Uses the `(offDiagPairs 32).length = 496`-bit exact edge bitmap on `32` vertices (`2 * 16`) to return
`maxMatchingSize G` exactly with probability `1`, while
`(16 : ℝ) ^ (1 + c / log (log 16)) > 16 ^ (5 / 2) = 1024 > 496`. -/
theorem kapralov21_refuted_at_n16 {ε c : ℝ} (hε0 : 0 < ε)
    (hε_le : ε ≤ 1 - 1 / (1 + Real.log 2)) (hc : 2 ≤ c) :
    ¬ Kapralov21EdgeArrivalLBHypothesis ε c := by
  intro hLB
  have hall := (hLB hε0).2
  let S : ℕ := (offDiagPairs 32).length
  let A : RandOnePassStreamAlgo (Sym2 (Fin (2 * 16))) ℕ S :=
    ⟨1, fun _ => 1, fun _ => by norm_num, by simp, fun _ => edgeBitmapMatchingAlgo 32⟩
  have hA : ∀ (G : UndirGraph (Fin (2 * 16))) (es : List (Sym2 (Fin (2 * 16)))),
      es.toFinset = G.edges →
      (∑ r, if ((1 / (1 + Real.log 2) + ε) * (maxMatchingSize G : ℝ) ≤
          ((A.algo r).eval es : ℝ) ∧ ((A.algo r).eval es : ℝ) ≤ maxMatchingSize G)
        then A.μ r else 0) ≥ 2 / 3 := by
    intro G es hes
    have heval : (edgeBitmapMatchingAlgo 32).eval es = maxMatchingSize G := by
      let G' : UndirGraph (Fin 32) := G
      have hes' : es.toFinset = G'.edges := hes
      have hdec := decodeEdgeBitmapGraph_eq G' es hes'
      unfold OnePassStreamAlgo.eval OnePassStreamAlgo.runFrom edgeBitmapMatchingAlgo
      dsimp only
      rw [show (List.foldl (fun q e => edgeBitmapStep 32 q e)
          (packBoolVec (offDiagPairs 32).length fun _ => false) es) =
          es.foldl (edgeBitmapStep 32) (packBoolVec (offDiagPairs 32).length fun _ => false) from rfl,
        hdec]
    have hlow : (1 / (1 + Real.log 2) + ε) * (maxMatchingSize G : ℝ) ≤ (maxMatchingSize G : ℝ) := by
      have hfac : 1 / (1 + Real.log 2) + ε ≤ 1 := by linarith
      simpa [one_mul] using mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg (maxMatchingSize G))
    have hcond : (1 / (1 + Real.log 2) + ε) * (maxMatchingSize G : ℝ) ≤
          (((edgeBitmapMatchingAlgo 32).eval es : ℕ) : ℝ) ∧
        (((edgeBitmapMatchingAlgo 32).eval es : ℕ) : ℝ) ≤ maxMatchingSize G := by
      rw [heval]
      exact ⟨hlow, le_refl _⟩
    simp only [A, hcond, and_self, ↓reduceIte, Fin.sum_univ_one]
    norm_num
  have hge := hall 16 S (le_refl 16) A hA
  have hS_eq : (S : ℝ) = (496 : ℝ) := by
    exact_mod_cast offDiagPairs_length 32
  have hlog16_eq : Real.log ((16 : ℕ) : ℝ) = 4 * Real.log 2 := by
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    ring
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog16_gt1 : (1 : ℝ) < Real.log ((16 : ℕ) : ℝ) := by rw [hlog16_eq]; linarith
  have hloglog_pos : 0 < Real.log (Real.log ((16 : ℕ) : ℝ)) := Real.log_pos hlog16_gt1
  have hexp_cube : (Real.exp ((4 : ℝ) / 3)) ^ 3 = (Real.exp 1) ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have hlt_cube : (Real.log ((16 : ℕ) : ℝ)) ^ 3 < (Real.exp ((4 : ℝ) / 3)) ^ 3 := by
    have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h16lt : Real.log ((16 : ℕ) : ℝ) < (2.8 : ℝ) := by rw [hlog16_eq]; linarith
    have hc1 : (Real.log ((16 : ℕ) : ℝ)) ^ 3 < (22 : ℝ) :=
      lt_trans (pow_lt_pow_left₀ h16lt (by linarith) (by decide)) (by norm_num)
    have hc2 : (53 : ℝ) < (Real.exp 1) ^ 4 :=
      lt_trans (by norm_num) (pow_lt_pow_left₀ he1 (by norm_num) (by decide))
    rw [hexp_cube]
    linarith
  have hlt_exp : Real.log ((16 : ℕ) : ℝ) < Real.exp ((4 : ℝ) / 3) :=
    lt_of_pow_lt_pow_left₀ 3 (Real.exp_pos _).le hlt_cube
  have hloglog_lt : Real.log (Real.log ((16 : ℕ) : ℝ)) < (4 : ℝ) / 3 :=
    (Real.log_lt_iff_lt_exp (by linarith)).mpr hlt_exp
  have hexp_gt : (5 : ℝ) / 2 < 1 + c / Real.log (Real.log ((16 : ℕ) : ℝ)) := by
    have hc_div : (3 : ℝ) / 2 < c / Real.log (Real.log ((16 : ℕ) : ℝ)) := by
      rw [lt_div_iff₀ hloglog_pos]
      nlinarith
    linarith
  have h1024 : (1024 : ℝ) = ((16 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num [show (2 : ℝ) * (5 / 2) = (5 : ℝ) by norm_num]
  have hpow_ge : (1024 : ℝ) ≤ ((16 : ℕ) : ℝ) ^ (1 + c / Real.log (Real.log ((16 : ℕ) : ℝ))) := by
    rw [h1024]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_gt.le
  linarith

/-- **Trivial `c₀ ≤ 0` Refutation of `AssadiSundaresan23HiddenPermLBHypothesis β c₀`:**
When `c₀ ≤ 0` and `0 < β < 1`, the hypothesis's own positivity assertion `0 < c₀` fails immediately. -/
theorem assadiSundaresan23_nonpos_c0_refuted {β c₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : c₀ ≤ 0) :
    ¬ AssadiSundaresan23HiddenPermLBHypothesis β c₀ := fun h => by
  linarith [(h hβ0 hβ1).1]

/-- **`Assadi–Sundaresan '23` vs. `ALT '21` (`doi:10.1137/1.9781611976496.18`) Divergence Boundary:**
Without an `α`-parameterized `RS(α n, n^β)` decomposition and `log(1 / (α * β))` denominator, as
`β → 1⁻` the unmodified pass bound `c₀ · log(1 / ε) / log(1 / β)` diverges above ANY fixed
`O_ε(1)`-pass semi-streaming algorithm (`P_ub` passes in `C * n * (log n)^k` bits), refuting
`AssadiSundaresan23HiddenPermLBHypothesis β c₀` at an explicit `β ∈ (0, 1)`. -/
theorem assadiSundaresan23_alt21_divergence_witness {c₀ ε : ℝ} (hc0 : 0 < c₀)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (P_ub : ℕ) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      (P_ub : ℝ) < c₀ * (Real.log (1 / ε) / Real.log (1 / β)) ∧
      (∀ (C k : ℕ), 1 ≤ P_ub →
        (∀ n₀ : ℕ, ∃ (n S : ℕ) (A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
          n₀ ≤ n ∧ (S : ℝ) ≤ (C : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ k ∧
          (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
            es.toFinset = G.edges →
            (∑ r, if ((1 - ε) * (maxMatchingSize G : ℝ) ≤
                ((A.algo r).evalPasses P_ub es : ℝ) ∧
                ((A.algo r).evalPasses P_ub es : ℝ) ≤ maxMatchingSize G)
              then A.μ r else 0) ≥ 2 / 3)) →
        ¬ AssadiSundaresan23HiddenPermLBHypothesis β c₀) := by
  have hlogε : 0 < Real.log (1 / ε) := Real.log_pos (by
    rw [lt_div_iff₀ hε0]
    linarith)
  let L : ℝ := c₀ * Real.log (1 / ε) / ((P_ub : ℝ) + 1)
  have hL : 0 < L := by positivity
  let β : ℝ := Real.exp (-L)
  have hβ0 : 0 < β := Real.exp_pos (-L)
  have hβ1 : β < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlogβ : Real.log (1 / β) = L := by
    rw [one_div, show β⁻¹ = Real.exp L by simp [β, Real.exp_neg], Real.log_exp]
  have hval : c₀ * (Real.log (1 / ε) / Real.log (1 / β)) = (P_ub : ℝ) + 1 := by
    rw [hlogβ]
    dsimp only [L]
    field_simp
  refine ⟨β, hβ0, hβ1, by linarith, fun C k hP halt hAS23 => ?_⟩
  obtain ⟨_, hmain⟩ := hAS23 hβ0 hβ1
  obtain ⟨n₀, hn₀⟩ := hmain ε hε0 hε4 C k
  obtain ⟨n, S, A, hnn₀, hS, hA⟩ := halt n₀
  have hge := hn₀ n P_ub S hnn₀ hP hS A hA
  linarith

/-- Uniform denominator bound for the repaired `α`-bounded `AS '23` formula: whenever `0 < α ≤ 1/2`
and `0 < β < 1`, `Real.log 2 < Real.log (1 / (α * β))`, preventing `β → 1⁻` divergence. -/
theorem assadiSundaresan23_repaired_alpha_bounded {α β : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.log 2 < Real.log (1 / (α * β)) := by
  have hprod_pos : 0 < α * β := mul_pos hα0 hβ0
  have hprod_lt : α * β < 1 / 2 := by nlinarith
  have h2_lt : (2 : ℝ) < 1 / (α * β) := by
    rw [lt_div_iff₀ hprod_pos]
    nlinarith
  exact Real.log_lt_log (by norm_num) h2_lt

end PNP.StreamingHypothesisRefutationCore
