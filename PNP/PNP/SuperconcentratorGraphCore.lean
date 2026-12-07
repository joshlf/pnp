/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSIWGraphPebblingHardDAGCore
import Mathlib.Data.Nat.Choose.Sum

/-!
# Linear-Size Fan-in-2 Superconcentrators and Pebbling Bottlenecks

This module proves the unconditional existence of linear-size, fan-in-2 `n`-superconcentrators for
every `n : Nat` (following Valiant, *J. Comput. System Sci.* 13(3):278–285, 1976, and Pippenger,
*SIAM J. Comput.* 6(2):298–304, 1977) and establishes the superconcentrator black-pebbling
bottleneck lemma used by the Paul–Tarjan–Celoni (1976/1977) `Ω(n / log n)` lower bound:

1. **Bipartite Concentrator Existence (`Section 1`):**
   - Pure natural-number binomial counting (`choose_mul_self_pow_le`:
     `Nat.choose N k * k ^ k ≤ (3 * N) ^ k`) and exact `Finset` cardinality bounds over functions
     `Fin n → Fin 12 → Fin m` (`m = (3 * n + 3) / 4`, `n ≥ 4`), yielding an unconditional
     degree-`≤ 12` bipartite concentrator `BipConcentrator n m` expanding every subset of size
     `≤ n / 2` (`|N(X)| ≥ |X|`).
2. **Fan-in-2 Input–Output DAGs and the Superconcentrator Cut Property (`Section 2`):**
   - `IODAG n`: a topologically ordered DAG with fan-in `≤ 2`, duplicate-free predecessor lists,
     `n` designated source inputs, and `n` designated outputs.
   - `ReachAvoiding`, `Separates`, and `IsSuperconcentratorCut`: for every `A, B ⊆ Fin n` and
     every vertex cut `S` separating `A` from `B`, `min A.card B.card ≤ S.card`.
   - `completeBipIODAG n`: fan-in-2 binarized `K_{n,n}` of size `n + n * n`, serving both as the
     small-`n` base case of the recursive superconcentrator and as the base graph `Ξ⁽⁰⁾` of the
     Paul–Tarjan–Celoni construction.
3. **Recursive Linear-Size Fan-in-2 Superconcentrators (`Section 3`):**
   - `valiantSC n : IODAG n` combines a `BipConcentrator n m` (`m = (3 * n + 3) / 4`), a recursive
     `valiantSC m`, direct bypass edges `inp j → out j`, and fan-in-2 merge combs.
   - Proves `(valiantSC n).size ≤ 512 * n` (`valiantSC_size_le`) and
     `IsSuperconcentratorCut (valiantSC n)` (`valiantSC_isSuperconcentrator`) for all `n : Nat`.
4. **Black Pebbling Traces, Subgraph Embeddings, and Bottleneck Lemma (`Section 4`):**
   - `PebSeq`: `Finset`-valued black pebbling traces on an `IdxDAG`, with canonical projection from
     `BlackPebTrace G s` (`blackPebTrace_toPebSeq`, peak `≤ s + 1`, step growth `≤ +1`).
   - `SubDAG H G`: edge-preserving injective embeddings of an `IODAG n` into an ambient `IdxDAG`.
   - `superconcentrator_pebbling_bottleneck`: in any `n`-superconcentrator embedded in `G`, during
     any interval `[t₁, t₂]`, if the number of pebbled outputs exceeds the number of pebbles on
     the superconcentrator at time `t₁`, then at least `n - peb(t₁)` inputs are newly placed
     during `[t₁, t₂)`.

## References

- Leslie G. Valiant (1976), *Graph-theoretic properties in computational complexity*, J. Comput.
  System Sci. 13(3), 278–285 (`doi:10.1016/S0022-0000(76)80040-2`).
- Nicholas Pippenger (1977), *Superconcentrators*, SIAM J. Comput. 6(2), 298–304.
- Wolfgang J. Paul, Robert Endre Tarjan, and James R. Celoni (1977), *Space bounds for a game on
  graphs*, Math. Systems Theory 10(1), 239–251 (`doi:10.1007/bf01683275`).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP

namespace SuperconcentratorGraphCore

open PNP.BSIWGraphPebblingHardDAGCore
open PNP.GalesiThapenGameUpperBoundsAndSearch

/-! ## Section 1: Elementary Counting and Bipartite Concentrator Existence -/

/-- For every `j ≥ 1`, `2 ^ (j - 1) ≤ j !`. -/
theorem two_pow_pred_le_factorial : ∀ j : Nat, 1 ≤ j → 2 ^ (j - 1) ≤ Nat.factorial j
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | j + 2, _ => by
      have ih := two_pow_pred_le_factorial (j + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih
      change 2 ^ (j + 1) ≤ Nat.factorial (j + 2)
      rw [Nat.pow_succ, Nat.factorial_succ]
      have h1 : 2 ^ j * 2 = 2 * 2 ^ j := Nat.mul_comm _ _
      rw [h1]
      exact Nat.mul_le_mul (by omega) ih

/-- Absorption identity for binomial coefficients:
`Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k`. -/
theorem choose_succ_mul_succ : ∀ n k : Nat,
    Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k
  | 0, 0 => by simp
  | 0, k + 1 => by
      have h0 : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  | n + 1, 0 => by simp [Nat.choose_one_right]
  | n + 1, k + 1 => by
      have h1 := choose_succ_mul_succ n (k + 1)
      have h2 := choose_succ_mul_succ n k
      rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.add_mul]
      have h3 : Nat.choose (n + 1) (k + 1) * (k + 2) =
          Nat.choose (n + 1) (k + 1) * (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
      rw [h3, h2, h1, Nat.choose_succ_succ n k]
      ring

/-- Falling-factorial bound: `Nat.choose k j * j ! ≤ k ^ j`. -/
theorem choose_mul_factorial_le_pow : ∀ k j : Nat, Nat.choose k j * Nat.factorial j ≤ k ^ j
  | k, 0 => by simp
  | 0, j + 1 => by simp
  | k + 1, j + 1 => by
      have ih := choose_mul_factorial_le_pow k j
      have hstep := choose_succ_mul_succ k j
      calc Nat.choose (k + 1) (j + 1) * Nat.factorial (j + 1)
          = (Nat.choose (k + 1) (j + 1) * (j + 1)) * Nat.factorial j := by
              rw [Nat.factorial_succ]; ring
        _ = (k + 1) * (Nat.choose k j * Nat.factorial j) := by rw [hstep]; ring
        _ ≤ (k + 1) * k ^ j := Nat.mul_le_mul_left _ ih
        _ ≤ (k + 1) * (k + 1) ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) j)
        _ = (k + 1) ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Scaled binomial bound: `Nat.choose k j * 2 ^ (j - 1) ≤ k ^ j` for all `j ≥ 1`. -/
theorem choose_mul_two_pow_pred_le (k j : Nat) (hj : 1 ≤ j) :
    Nat.choose k j * 2 ^ (j - 1) ≤ k ^ j := by
  calc Nat.choose k j * 2 ^ (j - 1)
      ≤ Nat.choose k j * Nat.factorial j :=
        Nat.mul_le_mul_left _ (two_pow_pred_le_factorial j hj)
    _ ≤ k ^ j := choose_mul_factorial_le_pow k j

/-- Geometric sum bound: `∑ i ∈ Finset.range k, 2 ^ (k - i) ≤ 2 * 2 ^ k`. -/
theorem sum_two_pow_sub_le (k : Nat) :
    ∑ i ∈ Finset.range k, 2 ^ (k - i) ≤ 2 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ']
      have hsplit : ∀ i ∈ Finset.range k, 2 ^ (k + 1 - (i + 1)) = 2 ^ (k - i) := by
        intro i _
        congr 1
        omega
      rw [Finset.sum_congr rfl hsplit, Nat.sub_zero, Nat.pow_succ]
      omega

/-- Elementary growth inequality: `(k + 1) ^ k ≤ 3 * k ^ k` for all `k : Nat`. -/
theorem succ_pow_le_three_mul_pow (k : Nat) : (k + 1) ^ k ≤ 3 * k ^ k := by
  have hmul : (k + 1) ^ k * 2 ^ k ≤ (3 * k ^ k) * 2 ^ k := by
    rw [add_comm k 1, add_pow]
    rw [Finset.sum_mul]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_pow, Nat.sub_zero, one_mul, mul_one]
    have hrest :
        ∑ j ∈ Finset.range k,
          (k ^ (k - (j + 1)) * Nat.choose k (j + 1)) * 2 ^ k ≤
        2 * k ^ k * 2 ^ k := by
      have hterm : ∀ j ∈ Finset.range k,
          (k ^ (k - (j + 1)) * Nat.choose k (j + 1)) * 2 ^ k ≤
          k ^ k * 2 ^ (k - j) := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hpow2 : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
          rw [← pow_add]; congr 1; omega
        have hpowk : k ^ (k - (j + 1)) * k ^ (j + 1) = k ^ k := by
          rw [← pow_add]; congr 1; omega
        have hch := choose_mul_two_pow_pred_le k (j + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hch
        calc k ^ (k - (j + 1)) * Nat.choose k (j + 1) * 2 ^ k
            = k ^ (k - (j + 1)) * (Nat.choose k (j + 1) * 2 ^ j) * 2 ^ (k - j) := by
              rw [hpow2]; ring
          _ ≤ k ^ (k - (j + 1)) * k ^ (j + 1) * 2 ^ (k - j) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch)
          _ = k ^ k * 2 ^ (k - j) := by rw [hpowk]
      calc ∑ j ∈ Finset.range k,
            (k ^ (k - (j + 1)) * Nat.choose k (j + 1)) * 2 ^ k
          ≤ ∑ j ∈ Finset.range k, k ^ k * 2 ^ (k - j) := Finset.sum_le_sum hterm
        _ = k ^ k * ∑ j ∈ Finset.range k, 2 ^ (k - j) := by rw [← Finset.mul_sum]
        _ ≤ k ^ k * (2 * 2 ^ k) := Nat.mul_le_mul_left _ (sum_two_pow_sub_le k)
        _ = 2 * k ^ k * 2 ^ k := by ring
    simp only [Nat.cast_id]
    have hfin : 2 * k ^ k * 2 ^ k + k ^ k * 1 * 2 ^ k = 3 * k ^ k * 2 ^ k := by ring
    omega
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- Stirling-free lower bound on factorial: `k ^ k ≤ 3 ^ k * k !`. -/
theorem pow_self_le_three_pow_mul_factorial : ∀ k : Nat, k ^ k ≤ 3 ^ k * Nat.factorial k
  | 0 => by simp
  | k + 1 => by
      have ih := pow_self_le_three_pow_mul_factorial k
      have hstep := succ_pow_le_three_mul_pow k
      calc (k + 1) ^ (k + 1)
          = (k + 1) * (k + 1) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ (k + 1) * (3 * k ^ k) := Nat.mul_le_mul_left _ hstep
        _ ≤ (k + 1) * (3 * (3 ^ k * Nat.factorial k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (k + 1) * Nat.factorial (k + 1) := by
            rw [Nat.pow_succ, Nat.factorial_succ]; ring

/-- Pure natural-number binomial upper bound: `Nat.choose N k * k ^ k ≤ (3 * N) ^ k`. -/
theorem choose_mul_self_pow_le (N k : Nat) : Nat.choose N k * k ^ k ≤ (3 * N) ^ k := by
  have h1 := choose_mul_factorial_le_pow N k
  have h2 := pow_self_le_three_pow_mul_factorial k
  have hmul : (Nat.choose N k * k ^ k) * Nat.factorial k ≤ (3 * N) ^ k * Nat.factorial k := by
    calc (Nat.choose N k * k ^ k) * Nat.factorial k
        = (Nat.choose N k * Nat.factorial k) * k ^ k := by ring
      _ ≤ N ^ k * (3 ^ k * Nat.factorial k) := Nat.mul_le_mul h1 h2
      _ = (3 * N) ^ k * Nat.factorial k := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos k)

/-- Geometric series bound for base `3`: for `K ≥ 1`, `∑ k ∈ Finset.Icc 2 K, 3 ^ (K - k) < 3 ^ K`. -/
theorem sum_three_pow_sub_lt (K : Nat) :
    ∑ k ∈ Finset.Icc 2 K, 3 ^ (K - k) < 3 ^ K := by
  have h2 : 2 * ∑ k ∈ Finset.Icc 2 K, 3 ^ (K - k) < 3 ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
        by_cases hK : K < 1
        · have hK0 : K = 0 := by omega
          subst hK0
          simp
        · have hsplit : Finset.Icc 2 (K + 1) = insert (K + 1) (Finset.Icc 2 K) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnotmem : K + 1 ∉ Finset.Icc 2 K := by simp
          rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero]
          have hshift : ∑ k ∈ Finset.Icc 2 K, 3 ^ (K + 1 - k) =
              3 * ∑ k ∈ Finset.Icc 2 K, 3 ^ (K - k) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
            have hsub : K + 1 - k = (K - k) + 1 := by omega
            rw [hsub, pow_succ, mul_comm]
          rw [hshift, pow_succ]
          omega
  omega

/-- Per-size counting ratio for `d = 12` random bipartite graphs from `n` to `m = (3*n + 3) / 4`:
for every `2 ≤ k ≤ n / 2`, the union-bound bad fraction is at most `1 / 3 ^ k`. -/
theorem bip_concentrator_ratio (n k : Nat) (_hn : 4 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n / 2) :
    let m := (3 * n + 3) / 4
    Nat.choose n k * Nat.choose m (k - 1) * (k - 1) ^ (12 * k) * 3 ^ k ≤ m ^ (12 * k) := by
  dsimp only
  set m := (3 * n + 3) / 4
  set j := k - 1
  have hj1 : 1 ≤ j := by omega
  have hjk : j + 1 = k := by omega
  have h3n : 3 * n ≤ 4 * m := by omega
  have h3k : 3 * k ≤ 2 * m := by omega
  have hkm : k ≤ m := by omega
  have hbase : 27 * n * m * k ^ 10 ≤ m ^ 12 := by
    have hmul : (27 * n * m * k ^ 10) * 3 ^ 11 ≤ m ^ 12 * 3 ^ 11 := by
      have h1 : (27 * n * m * k ^ 10) * 3 ^ 11 = 27 * (3 * n) * m * (3 * k) ^ 10 := by
        rw [mul_pow]; ring
      have h2 : 27 * (3 * n) * m * (3 * k) ^ 10 ≤ 27 * (4 * m) * m * (2 * m) ^ 10 := by
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left h3k 10)
        exact Nat.mul_le_mul_right m (Nat.mul_le_mul_left 27 h3n)
      have h3 : 27 * (4 * m) * m * (2 * m) ^ 10 = 110592 * m ^ 12 := by
        rw [mul_pow]; ring
      have h4 : m ^ 12 * 3 ^ 11 = 177147 * m ^ 12 := by ring
      calc (27 * n * m * k ^ 10) * 3 ^ 11
          = 27 * (3 * n) * m * (3 * k) ^ 10 := h1
        _ ≤ 27 * (4 * m) * m * (2 * m) ^ 10 := h2
        _ = 110592 * m ^ 12 := h3
        _ ≤ 177147 * m ^ 12 := Nat.mul_le_mul_right _ (by omega)
        _ = m ^ 12 * 3 ^ 11 := h4.symm
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hpow : (27 * n * m * k ^ 10) ^ k ≤ m ^ (12 * k) := by
    calc (27 * n * m * k ^ 10) ^ k
        ≤ (m ^ 12) ^ k := Nat.pow_le_pow_left hbase k
      _ = m ^ (12 * k) := by rw [← pow_mul]
  have hpos : 0 < k ^ k * j ^ j := by positivity
  have hbig :
      (Nat.choose n k * Nat.choose m j * j ^ (12 * k) * 3 ^ k) * (k ^ k * j ^ j) ≤
      m ^ (12 * k) * (k ^ k * j ^ j) := by
    have hch1 := choose_mul_self_pow_le n k
    have hch2 := choose_mul_self_pow_le m j
    have hjpow : j ^ (12 * k) = j ^ j * j ^ (k + 10 * k + 1) := by
      rw [← pow_add]; congr 1; omega
    have hjle : j ^ (k + 10 * k + 1) ≤ k ^ (k + 10 * k + 1) :=
      Nat.pow_le_pow_left (by omega) _
    have hkpow : k ^ (k + 10 * k + 1) = k ^ k * (k ^ 10) ^ k * k := by
      rw [← pow_mul, ← pow_add, pow_succ]
    have hmstep : (3 * m) ^ j * k ≤ (3 * m) ^ k := by
      calc (3 * m) ^ j * k ≤ (3 * m) ^ j * (3 * m) := Nat.mul_le_mul_left _ (by omega)
        _ = (3 * m) ^ k := by rw [← pow_succ, hjk]
    calc (Nat.choose n k * Nat.choose m j * j ^ (12 * k) * 3 ^ k) * (k ^ k * j ^ j)
        = (Nat.choose n k * k ^ k) * (Nat.choose m j * j ^ j) * j ^ (12 * k) * 3 ^ k := by ring
      _ ≤ (3 * n) ^ k * (3 * m) ^ j * j ^ (12 * k) * 3 ^ k := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hch1 hch2))
      _ = (3 * n) ^ k * (3 * m) ^ j * (j ^ j * j ^ (k + 10 * k + 1)) * 3 ^ k := by rw [hjpow]
      _ ≤ (3 * n) ^ k * (3 * m) ^ j * (j ^ j * k ^ (k + 10 * k + 1)) * 3 ^ k := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hjle))
      _ = (3 * n) ^ k * ((3 * m) ^ j * k) * (k ^ 10) ^ k * 3 ^ k * (k ^ k * j ^ j) := by
          rw [hkpow]; ring
      _ ≤ (3 * n) ^ k * (3 * m) ^ k * (k ^ 10) ^ k * 3 ^ k * (k ^ k * j ^ j) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ hmstep)))
      _ = (27 * n * m * k ^ 10) ^ k * (k ^ k * j ^ j) := by
          have h27 : (3 * n) ^ k * (3 * m) ^ k * (k ^ 10) ^ k * 3 ^ k =
              (27 * n * m * k ^ 10) ^ k := by
            rw [← mul_pow, ← mul_pow, ← mul_pow]
            congr 1
            ring
          rw [h27]
      _ ≤ m ^ (12 * k) * (k ^ k * j ^ j) := Nat.mul_le_mul_right _ hpow
  exact Nat.le_of_mul_le_mul_right hbig hpos

/-- Neighbor set of `X ⊆ Fin n` under a degree-`≤ 12` bipartite adjacency map
`adj : Fin n → Fin 12 → Fin m`. -/
def bipNbrs {n m : Nat} (adj : Fin n → Fin 12 → Fin m) (X : Finset (Fin n)) : Finset (Fin m) :=
  X.biUnion (fun x => Finset.univ.image (adj x))

/-- An `(n, m)`-bipartite concentrator of left-degree `≤ 12`: every left subset of cardinality
at most `n / 2` has at least as many right neighbors. -/
structure BipConcentrator (n m : Nat) where
  -- Twelve right neighbors (possibly with multiplicity) for each left vertex.
  adj : Fin n → Fin 12 → Fin m
  -- Hall expansion up to `n / 2`.
  expand : ∀ X : Finset (Fin n), X.card ≤ n / 2 → X.card ≤ (bipNbrs adj X).card

/-- Exact cardinality bound on functions `Fin n → Fin 12 → Fin m` mapping `X` into `Y`. -/
private theorem card_maps_into_le {n m : Nat} (X : Finset (Fin n)) (Y : Finset (Fin m)) :
    (Finset.univ.filter (fun f : Fin n → Fin 12 → Fin m =>
      ∀ x ∈ X, ∀ r : Fin 12, f x r ∈ Y)).card ≤
    Y.card ^ (12 * X.card) * m ^ (12 * (n - X.card)) := by
  classical
  let T := ∀ x : Fin n, Fin 12 → {y : Fin m // x ∈ X → y ∈ Y}
  let φ : T → (Fin n → Fin 12 → Fin m) := fun g x r => (g x r).val
  have hsub :
      Finset.univ.filter (fun f : Fin n → Fin 12 → Fin m =>
        ∀ x ∈ X, ∀ r : Fin 12, f x r ∈ Y) ⊆ Finset.univ.image φ := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun x r => ⟨f x r, fun hx => hf x hx r⟩, rfl⟩
  have hcard : Fintype.card T = Y.card ^ (12 * X.card) * m ^ (12 * (n - X.card)) := by
    dsimp only [T]
    rw [Fintype.card_pi]
    have hpt : ∀ x : Fin n,
        Fintype.card (Fin 12 → {y : Fin m // x ∈ X → y ∈ Y}) =
        (if x ∈ X then Y.card ^ 12 else m ^ 12) := by
      intro x
      rw [Fintype.card_fun, Fintype.card_fin]
      by_cases hx : x ∈ X
      · simp only [hx, ↓reduceIte, forall_true_left]
        rw [Fintype.card_coe]
      · simp only [hx, ↓reduceIte, IsEmpty.forall_iff, Fintype.card_subtype_true, Fintype.card_fin]
    simp_rw [hpt]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun x : Fin n => x ∈ X)).card = X.card := by
      convert rfl
      ext x
      simp
    have h2 : (Finset.univ.filter (fun x : Fin n => x ∉ X)).card = n - X.card := by
      have hcompl : Finset.univ.filter (fun x : Fin n => x ∉ X) = Finset.univ \ X := by
        ext x; simp
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ,
        Fintype.card_fin]
    rw [h1, h2, ← pow_mul, ← pow_mul]
  calc (Finset.univ.filter (fun f : Fin n → Fin 12 → Fin m =>
        ∀ x ∈ X, ∀ r : Fin 12, f x r ∈ Y)).card
      ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card T := Finset.card_univ
    _ = Y.card ^ (12 * X.card) * m ^ (12 * (n - X.card)) := hcard

/-- **Unconditional existence of degree-`≤ 12` bipartite concentrators** for every `n ≥ 4`,
shrinking `n` left vertices to `m = (3 * n + 3) / 4` right vertices while expanding all subsets
of size `≤ n / 2`. -/
theorem exists_bipConcentrator (n : Nat) (hn : 4 ≤ n) :
    Nonempty (BipConcentrator n ((3 * n + 3) / 4)) := by
  classical
  set m := (3 * n + 3) / 4
  have hm3 : 3 ≤ m := by omega
  let F := Fin n → Fin 12 → Fin m
  let badAt (k : Nat) : Finset F :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun X =>
      ((Finset.univ : Finset (Fin m)).powersetCard (k - 1)).biUnion fun Y =>
        Finset.univ.filter fun f : F => ∀ x ∈ X, ∀ r : Fin 12, f x r ∈ Y
  let bad : Finset F := (Finset.Icc 2 (n / 2)).biUnion badAt
  have hbadAt : ∀ k ∈ Finset.Icc 2 (n / 2), (badAt k).card * 3 ^ k ≤ m ^ (12 * n) := by
    intro k hk
    obtain ⟨hk2, hkn⟩ := Finset.mem_Icc.mp hk
    have hcard_le : (badAt k).card ≤
        Nat.choose n k * Nat.choose m (k - 1) * ((k - 1) ^ (12 * k) * m ^ (12 * (n - k))) := by
      unfold badAt
      refine le_trans Finset.card_biUnion_le ?_
      have hX : ∀ X ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (((Finset.univ : Finset (Fin m)).powersetCard (k - 1)).biUnion fun Y =>
            Finset.univ.filter fun f : F => ∀ x ∈ X, ∀ r : Fin 12, f x r ∈ Y).card ≤
          Nat.choose m (k - 1) * ((k - 1) ^ (12 * k) * m ^ (12 * (n - k))) := by
        intro X hXmem
        have hXc : X.card = k := (Finset.mem_powersetCard.mp hXmem).2
        refine le_trans Finset.card_biUnion_le ?_
        have hY : ∀ Y ∈ (Finset.univ : Finset (Fin m)).powersetCard (k - 1),
            (Finset.univ.filter fun f : F => ∀ x ∈ X, ∀ r : Fin 12, f x r ∈ Y).card ≤
            (k - 1) ^ (12 * k) * m ^ (12 * (n - k)) := by
          intro Y hYmem
          have hYc : Y.card = k - 1 := (Finset.mem_powersetCard.mp hYmem).2
          simpa [hXc, hYc] using card_maps_into_le X Y
        refine le_trans (Finset.sum_le_sum hY) ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      refine le_trans (Finset.sum_le_sum hX) ?_
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_assoc]
    have hrat := bip_concentrator_ratio n k hn hk2 hkn
    have hsplit : m ^ (12 * k) * m ^ (12 * (n - k)) = m ^ (12 * n) := by
      rw [← pow_add]; congr 1; omega
    calc (badAt k).card * 3 ^ k
        ≤ (Nat.choose n k * Nat.choose m (k - 1) *
            ((k - 1) ^ (12 * k) * m ^ (12 * (n - k)))) * 3 ^ k :=
          Nat.mul_le_mul_right _ hcard_le
      _ = (Nat.choose n k * Nat.choose m (k - 1) * (k - 1) ^ (12 * k) * 3 ^ k) *
            m ^ (12 * (n - k)) := by ring
      _ ≤ m ^ (12 * k) * m ^ (12 * (n - k)) := Nat.mul_le_mul_right _ hrat
      _ = m ^ (12 * n) := hsplit
  have hbad_lt : bad.card < Fintype.card F := by
    have hFcard : Fintype.card F = m ^ (12 * n) := by
      dsimp only [F]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, ← pow_mul]
    rw [hFcard]
    set K := n / 2
    have hscaled : bad.card * 3 ^ K < m ^ (12 * n) * 3 ^ K := by
      have h1 : bad.card ≤ ∑ k ∈ Finset.Icc 2 K, (badAt k).card := Finset.card_biUnion_le
      have h2 : (∑ k ∈ Finset.Icc 2 K, (badAt k).card) * 3 ^ K ≤
          m ^ (12 * n) * ∑ k ∈ Finset.Icc 2 K, 3 ^ (K - k) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
        have hpow3 : 3 ^ K = 3 ^ k * 3 ^ (K - k) := by rw [← pow_add]; congr 1; omega
        rw [hpow3, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (hbadAt k hk)
      have h3 : m ^ (12 * n) * ∑ k ∈ Finset.Icc 2 K, 3 ^ (K - k) < m ^ (12 * n) * 3 ^ K :=
        Nat.mul_lt_mul_of_pos_left (sum_three_pow_sub_lt K) (by positivity)
      exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right _ h1) h2) h3
    exact Nat.lt_of_mul_lt_mul_right hscaled
  have hex : ∃ f : F, f ∉ bad := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ ⊆ bad := fun f _ => hall f
    have := Finset.card_le_card huniv
    rw [Finset.card_univ] at this
    omega
  obtain ⟨f, hf⟩ := hex
  refine ⟨⟨f, fun X hX => ?_⟩⟩
  by_cases hX0 : X.card = 0
  · omega
  by_cases hX1 : X.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hX1
    have hmem : f x ⟨0, by omega⟩ ∈ bipNbrs f {x} := by
      simp only [bipNbrs, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨x, rfl, ⟨0, by omega⟩, rfl⟩
    have hpos : 0 < (bipNbrs f {x}).card := Finset.card_pos.mpr ⟨_, hmem⟩
    simp only [Finset.card_singleton]
    omega
  · by_contra hlt
    push Not at hlt
    have hk2 : 2 ≤ X.card := by omega
    have hkm : X.card - 1 ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨Y, hsubY, hYcard⟩ := Finset.exists_superset_card_eq
      (s := bipNbrs f X) (n := X.card - 1) (by omega) hkm
    apply hf
    simp only [bad, badAt, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_univ]
    refine ⟨X.card, ⟨hk2, hX⟩, X, rfl, Y, hYcard, fun x hx r => hsubY ?_⟩
    simp only [bipNbrs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨x, hx, r, rfl⟩

/-- Canonical choice of a degree-`≤ 12` bipartite concentrator for `n ≥ 4`. -/
noncomputable def canonicalBipConcentrator (n : Nat) (hn : 4 ≤ n) :
    BipConcentrator n ((3 * n + 3) / 4) :=
  Classical.choice (exists_bipConcentrator n hn)

/-! ## Section 2: Fan-in-2 Input–Output DAGs and the Superconcentrator Cut Property -/

/-- A fan-in-2 topologically ordered DAG with `n` designated source inputs and `n` designated
outputs, and duplicate-free predecessor lists of length `≤ 2`. -/
structure IODAG (n : Nat) where
  -- Total number of vertices (`0, …, size - 1`).
  size : Nat
  -- Predecessor list of each vertex.
  preds : Nat → List Nat
  -- Topological ordering: every predecessor of an in-range vertex is strictly smaller.
  pred_lt : ∀ v, v < size → ∀ u ∈ preds v, u < v
  -- Bounded fan-in `≤ 2`.
  fanin_le : ∀ v, (preds v).length ≤ 2
  -- Distinct predecessors at every vertex.
  preds_nodup : ∀ v, (preds v).Nodup
  -- Input vertex indices.
  inp : Fin n → Nat
  -- Input indices lie in range.
  inp_lt : ∀ i, inp i < size
  -- Input indices are pairwise distinct.
  inp_inj : Function.Injective inp
  -- Every input is a source (no predecessors).
  inp_source : ∀ i, preds (inp i) = []
  -- Output vertex indices.
  out : Fin n → Nat
  -- Output indices lie in range.
  out_lt : ∀ i, out i < size
  -- Output indices are pairwise distinct.
  out_inj : Function.Injective out

/-- View an `IODAG n` as an `IdxDAG`. -/
def IODAG.toIdxDAG {n : Nat} (G : IODAG n) : IdxDAG where
  size := G.size
  preds := G.preds
  pred_lt := G.pred_lt

/-- Directed reachability from `u` to `v` in `G : IdxDAG` avoiding every vertex in `S`. -/
inductive ReachAvoiding (G : IdxDAG) (S : Finset Nat) : Nat → Nat → Prop where
  -- Zero-edge path staying at `u ∉ S`.
  | refl {u : Nat} (hu : u < G.size) (hS : u ∉ S) : ReachAvoiding G S u u
  -- Extend a path from `u` to `v` along an edge `(v, w)` with `w ∉ S`.
  | step {u v w : Nat} (huv : ReachAvoiding G S u v) (hw : w < G.size)
      (hvw : v ∈ G.preds w) (hS : w ∉ S) : ReachAvoiding G S u w

/-- Transitivity of `ReachAvoiding`. -/
theorem ReachAvoiding.trans {G : IdxDAG} {S : Finset Nat} {u v w : Nat}
    (h1 : ReachAvoiding G S u v) (h2 : ReachAvoiding G S v w) : ReachAvoiding G S u w := by
  induction h2 with
  | refl _ _ => exact h1
  | step _ hw hxy hS ih => exact ReachAvoiding.step ih hw hxy hS

/-- Endpoint bounds for `ReachAvoiding`. -/
theorem ReachAvoiding.lt_size {G : IdxDAG} {S : Finset Nat} {u v : Nat}
    (h : ReachAvoiding G S u v) : u < G.size ∧ v < G.size := by
  induction h with
  | refl hu _ => exact ⟨hu, hu⟩
  | step _ hw _ _ ih => exact ⟨ih.1, hw⟩

/-- Neither endpoint of an `S`-avoiding path lies in `S`. -/
theorem ReachAvoiding.not_mem {G : IdxDAG} {S : Finset Nat} {u v : Nat}
    (h : ReachAvoiding G S u v) : u ∉ S ∧ v ∉ S := by
  induction h with
  | refl _ hS => exact ⟨hS, hS⟩
  | step _ _ _ hS ih => exact ⟨ih.1, hS⟩

/-- Shrinking the avoided set preserves `ReachAvoiding`. -/
theorem ReachAvoiding.anti_cut {G : IdxDAG} {S S' : Finset Nat} {u v : Nat}
    (h : ReachAvoiding G S u v) (hsub : S' ⊆ S) : ReachAvoiding G S' u v := by
  induction h with
  | refl hu hS => exact ReachAvoiding.refl hu (fun hx => hS (hsub hx))
  | step _ hw hxy hS ih => exact ReachAvoiding.step ih hw hxy (fun hx => hS (hsub hx))

/-- `Separates G A B S`: every directed path in `G` from `A` to `B` hits at least one vertex
of `S`. -/
def Separates (G : IdxDAG) (A B S : Finset Nat) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ ReachAvoiding G S a b

/-- **Superconcentrator cut property (`IsSuperconcentratorCut G`).** For every subset `A` of
inputs and `B` of outputs, every vertex cut `S` separating `A` from `B` has cardinality at least
`min A.card B.card`. (Equivalently, by Menger's theorem, there exist `min |A| |B|` vertex-disjoint
directed paths from `A` to `B`.) -/
def IsSuperconcentratorCut {n : Nat} (G : IODAG n) : Prop :=
  ∀ (A B : Finset (Fin n)) (S : Finset Nat),
    Separates G.toIdxDAG (A.image G.inp) (B.image G.out) S →
      min A.card B.card ≤ S.card

/-- Helper: if `S` hits a family of pairwise disjoint vertex sets indexed by `I`, then
`I.card ≤ (S ∩ I.biUnion f).card`. -/
theorem card_inter_biUnion_ge_of_disjoint {α : Type} [DecidableEq α]
    (I : Finset α) (f : α → Finset Nat) (S : Finset Nat)
    (hdisj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (f a) (f b))
    (hhit : ∀ a ∈ I, (S ∩ f a).Nonempty) :
    I.card ≤ (S ∩ I.biUnion f).card := by
  classical
  have h1 : S ∩ I.biUnion f = I.biUnion (fun a => S ∩ f a) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hxS, a, ha, hxf⟩; exact ⟨a, ha, hxS, hxf⟩
    · rintro ⟨a, ha, hxS, hxf⟩; exact ⟨hxS, a, ha, hxf⟩
  rw [h1, Finset.card_biUnion]
  · calc I.card = ∑ _a ∈ I, 1 := by simp
      _ ≤ ∑ a ∈ I, (S ∩ f a).card :=
          Finset.sum_le_sum fun a ha => Finset.card_pos.mpr (hhit a ha)
  · intro a ha b hb hab
    exact (hdisj a ha b hb hab).mono Finset.inter_subset_right Finset.inter_subset_right

/-- Helper: predecessor list of the `t`-th node (`0 ≤ t < len`) in a fan-in-2 merge comb placed
at `[base, base + len)` over a list `ls` of vertices `< base`. When `t < ls.length`, node `t`
merges `ls[t]` with `base + t - 1` (for `t > 0`); when `t ≥ ls.length`, node `t` passes through
`base + t - 1`. -/
def combPreds (base : Nat) (ls : List Nat) (t : Nat) : List Nat :=
  if h : t < ls.length then
    if t = 0 then [ls[0]]
    else [base + t - 1, ls[t]]
  else
    if t = 0 then []
    else [base + t - 1]

/-- Every vertex in a merge comb has at most `2` predecessors. -/
theorem combPreds_length_le (base : Nat) (ls : List Nat) (t : Nat) :
    (combPreds base ls t).length ≤ 2 := by
  unfold combPreds
  split <;> split <;> simp

/-- Every vertex in a merge comb has duplicate-free predecessors when `ls` elements lie `< base`. -/
theorem combPreds_nodup (base : Nat) (ls : List Nat) (t : Nat)
    (hlt : ∀ u ∈ ls, u < base) : (combPreds base ls t).Nodup := by
  unfold combPreds
  split
  · rename_i h
    split
    · exact List.nodup_singleton _
    · rename_i ht0
      rw [List.nodup_cons]
      refine ⟨?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton]
      have := hlt ls[t] (List.getElem_mem h)
      omega
  · split <;> simp

/-- Every predecessor produced by `combPreds` is strictly smaller than `base + t`. -/
theorem combPreds_lt (base : Nat) (ls : List Nat) (t : Nat)
    (hlt : ∀ u ∈ ls, u < base) : ∀ u ∈ combPreds base ls t, u < base + t := by
  intro u hu
  unfold combPreds at hu
  split at hu
  · rename_i h
    split at hu
    · rename_i ht0
      subst ht0
      simp only [List.mem_singleton] at hu
      subst hu
      have := hlt ls[0] (List.getElem_mem h)
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · omega
      · have := hlt ls[t] (List.getElem_mem h)
        omega
  · split at hu
    · simp at hu
    · simp only [List.mem_singleton] at hu
      omega

/-- Reachability along a merge comb: if the comb `[base, base + len)` avoids `S` and `u = ls[t]`
avoids `S` (`t < ls.length`, `t < len`), then `base + len - 1` is reachable from `u` avoiding `S`
in any `IdxDAG` whose predecessors on `[base, base + len)` match `combPreds base ls`. -/
theorem comb_reachAvoiding {G : IdxDAG} {S : Finset Nat} {base len : Nat} {ls : List Nat}
    (hlen : base + len ≤ G.size)
    (hpreds : ∀ t, t < len → G.preds (base + t) = combPreds base ls t)
    (havoid : ∀ t, t < len → base + t ∉ S)
    {t : Nat} (htls : t < ls.length) (htlen : t < len)
    (hult : ls[t] < G.size) (huS : ls[t] ∉ S) :
    ∀ k, t ≤ k → k < len → ReachAvoiding G S ls[t] (base + k) := by
  intro k htk hklen
  induction k with
  | zero =>
      have ht0 : t = 0 := by omega
      subst ht0
      refine ReachAvoiding.step (ReachAvoiding.refl hult huS) (by omega) ?_ (havoid 0 hklen)
      rw [hpreds 0 hklen]
      simp [combPreds, htls]
  | succ k ih =>
      by_cases htk' : t = k + 1
      · subst htk'
        refine ReachAvoiding.step (ReachAvoiding.refl hult huS) (by omega) ?_ (havoid (k + 1) hklen)
        rw [hpreds (k + 1) hklen]
        simp [combPreds, htls]
      · have hprev := ih (by omega) (by omega)
        refine ReachAvoiding.step hprev (by omega) ?_ (havoid (k + 1) hklen)
        rw [hpreds (k + 1) hklen]
        unfold combPreds
        by_cases hkl : k + 1 < ls.length
        · simp [hkl]
        · simp [hkl]

/-- **Binarized complete bipartite DAG `completeBipIODAG n`.**
Vertices `0, …, n - 1` are the `n` inputs; for each `j < n`, the block
`[n + j * n, n + (j + 1) * n)` is a private fan-in-2 merge comb over all `n` inputs whose root
`n + j * n + n - 1` is output `j`. Total size is `n + n * n`. -/
def completeBipIODAG (n : Nat) : IODAG n where
  size := n + n * n
  preds := fun v =>
    if v < n then []
    else if v < n + n * n then
      let j := (v - n) / n
      let t := (v - n) % n
      combPreds (n + j * n) (List.range n) t
    else []
  pred_lt := by
    intro v hv u hu
    by_cases h1 : v < n
    · simp [h1] at hu
    · simp only [h1, ↓reduceIte, hv] at hu
      have hn0 : 0 < n := by
        rcases n with _ | n'
        · omega
        · omega
      have hdiv : n + (v - n) / n * n + (v - n) % n = v := by
        have := Nat.div_add_mod (v - n) n
        rw [Nat.mul_comm] at this
        omega
      have hlt := combPreds_lt (n + (v - n) / n * n) (List.range n) ((v - n) % n)
        (fun x hx => by
          have hx' : x < n := List.mem_range.mp hx
          omega) u hu
      omega
  fanin_le := by
    intro v
    split
    · simp
    · split
      · exact combPreds_length_le _ _ _
      · simp
  preds_nodup := by
    intro v
    split
    · simp
    · split
      · exact combPreds_nodup _ _ _ (fun x hx => by
          have hx' : x < n := List.mem_range.mp hx
          omega)
      · simp
  inp := fun i => i.val
  inp_lt := fun i => by omega
  inp_inj := fun _ _ h => Fin.ext h
  inp_source := fun i => by simp [i.isLt]
  out := fun j => n + j.val * n + (n - 1)
  out_lt := fun j => by
    have hj : j.val + 1 ≤ n := j.isLt
    have hmul : (j.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hj
    have h1 : (j.val + 1) * n = j.val * n + n := by ring
    omega
  out_inj := by
    intro j₁ j₂ h
    dsimp only at h
    ext
    have hmul : j₁.val * n = j₂.val * n := by omega
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro h0; exact absurd j₁.isLt (by omega))
    exact Nat.eq_of_mul_eq_mul_right hn0 hmul

/-- Private merge comb vertex set for output `j` of `completeBipIODAG n`. -/
def completeBipComb (n : Nat) (j : Fin n) : Finset Nat :=
  (Finset.range n).image (fun t => n + j.val * n + t)

/-- Distinct outputs of `completeBipIODAG n` have disjoint private merge combs. -/
theorem completeBipComb_disjoint (n : Nat) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    Disjoint (completeBipComb n j₁) (completeBipComb n j₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [completeBipComb, Finset.mem_image, Finset.mem_range] at hv1 hv2
  obtain ⟨t₁, ht₁, rfl⟩ := hv1
  obtain ⟨t₂, ht₂, heq⟩ := hv2
  apply hne
  ext
  have h1 : (j₁.val * n + t₁) / n = j₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht₁, Nat.add_zero]
  have h2 : (j₂.val * n + t₂) / n = j₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht₂, Nat.add_zero]
  have heq' : j₁.val * n + t₁ = j₂.val * n + t₂ := by omega
  rw [← h1, ← h2, heq']

/-- Every vertex of `completeBipComb n j` lies strictly above the inputs `< n`. -/
theorem completeBipComb_ge (n : Nat) (j : Fin n) {v : Nat} (hv : v ∈ completeBipComb n j) :
    n ≤ v := by
  simp only [completeBipComb, Finset.mem_image, Finset.mem_range] at hv
  obtain ⟨t, _, rfl⟩ := hv
  omega

/-- Output `j` of `completeBipIODAG n` lies inside its private comb `completeBipComb n j`. -/
theorem completeBip_out_mem_comb (n : Nat) (j : Fin n) :
    (completeBipIODAG n).out j ∈ completeBipComb n j := by
  simp only [completeBipIODAG, completeBipComb, Finset.mem_image, Finset.mem_range]
  exact ⟨n - 1, by have := j.isLt; omega, rfl⟩

/-- In `completeBipIODAG n`, if input `i` and the private comb `completeBipComb n j` both avoid
`S`, then output `j` is reachable from input `i` avoiding `S`. -/
theorem completeBip_reachAvoiding (n : Nat) (S : Finset Nat) (i j : Fin n)
    (hi : (completeBipIODAG n).inp i ∉ S)
    (hj : Disjoint S (completeBipComb n j)) :
    ReachAvoiding (completeBipIODAG n).toIdxDAG S
      ((completeBipIODAG n).inp i) ((completeBipIODAG n).out j) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro h0; exact absurd i.isLt (by omega))
  have hbase_le : n + j.val * n + n ≤ (completeBipIODAG n).toIdxDAG.size := by
    change n + j.val * n + n ≤ n + n * n
    have hj1 : j.val + 1 ≤ n := j.isLt
    have hmul : (j.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hj1
    have h1 : (j.val + 1) * n = j.val * n + n := by ring
    omega
  have hpreds : ∀ t, t < n →
      (completeBipIODAG n).toIdxDAG.preds (n + j.val * n + t) =
      combPreds (n + j.val * n) (List.range n) t := by
    intro t ht
    change (completeBipIODAG n).preds (n + j.val * n + t) = _
    unfold completeBipIODAG
    dsimp only
    have hge : ¬ (n + j.val * n + t < n) := by omega
    have hbase_raw : n + j.val * n + n ≤ n + n * n := hbase_le
    have hlt : n + j.val * n + t < n + n * n := by omega
    simp only [hge, ↓reduceIte, hlt]
    have hsub : n + j.val * n + t - n = j.val * n + t := by omega
    rw [hsub]
    have hdiv : (j.val * n + t) / n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt ht, Nat.add_zero]
    have hmod : (j.val * n + t) % n = t := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    rw [hdiv, hmod]
  have havoid : ∀ t, t < n → n + j.val * n + t ∉ S := by
    intro t ht hmem
    refine Finset.disjoint_left.mp hj hmem ?_
    simp only [completeBipComb, Finset.mem_image, Finset.mem_range]
    exact ⟨t, ht, rfl⟩
  have hreach := comb_reachAvoiding (G := (completeBipIODAG n).toIdxDAG) (S := S)
    (base := n + j.val * n) (len := n) (ls := List.range n) hbase_le hpreds havoid
    (t := i.val) (by simp [i.isLt]) i.isLt
    (by simp only [List.getElem_range]; exact (completeBipIODAG n).inp_lt i)
    (by simp only [List.getElem_range]; exact hi)
    (n - 1) (by have := i.isLt; omega) (by omega)
  simpa only [List.getElem_range, completeBipIODAG] using hreach

/-- `completeBipIODAG n` satisfies the `n`-superconcentrator cut property for every `n : Nat`. -/
theorem completeBipIODAG_isSuperconcentrator (n : Nat) :
    IsSuperconcentratorCut (completeBipIODAG n) := by
  classical
  intro A B S hsep
  let S_in := S ∩ A.image (completeBipIODAG n).inp
  let S_out := S ∩ B.biUnion (completeBipComb n)
  have hdisj_io : Disjoint S_in S_out := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S_in, S_out, Finset.mem_inter, Finset.mem_image, Finset.mem_biUnion] at hv1 hv2
    obtain ⟨_, a, _, rfl⟩ := hv1
    obtain ⟨_, b, _, hvb⟩ := hv2
    have hlt : ((completeBipIODAG n).inp a) < n := a.isLt
    have hge := completeBipComb_ge n b hvb
    omega
  by_contra hlt
  push Not at hlt
  have hsum_le : S_in.card + S_out.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hdisj_io]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hSin_lt : S_in.card < A.card := by
    have : min A.card B.card ≤ A.card := Nat.min_le_left _ _
    omega
  have hSout_lt : S_out.card < B.card := by
    have : min A.card B.card ≤ B.card := Nat.min_le_right _ _
    omega
  have hexA : ∃ a ∈ A, (completeBipIODAG n).inp a ∉ S := by
    by_contra hall
    push Not at hall
    have hsub : A.image (completeBipIODAG n).inp ⊆ S_in := by
      intro v hv
      simp only [Finset.mem_image] at hv
      obtain ⟨a, ha, rfl⟩ := hv
      exact Finset.mem_inter.mpr ⟨hall a ha, Finset.mem_image_of_mem _ ha⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (completeBipIODAG n).inp_inj] at hcard
    omega
  have hexB : ∃ b ∈ B, Disjoint S (completeBipComb n b) := by
    by_contra hall
    push Not at hall
    have hhit : ∀ b ∈ B, (S ∩ completeBipComb n b).Nonempty := by
      intro b hb
      have hnd := hall b hb
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨v, hvS, hvC⟩ := hnd
      exact ⟨v, Finset.mem_inter.mpr ⟨hvS, hvC⟩⟩
    have hge : B.card ≤ S_out.card := card_inter_biUnion_ge_of_disjoint B (completeBipComb n) S
      (fun b₁ _ b₂ _ hne => completeBipComb_disjoint n hne) hhit
    omega
  obtain ⟨a, ha, haS⟩ := hexA
  obtain ⟨b, hb, hbS⟩ := hexB
  exact hsep _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
    (completeBip_reachAvoiding n S a b haS hbS)

/-! ## Section 3: Valiant–Pippenger Recursive Linear-Size Fan-in-2 Superconcentrators -/

/-- Neighbor list of right vertex `r : Fin m` in a bipartite concentrator `H : BipConcentrator n m`,
as a duplicate-free list of left indices `< n`. -/
def rightNbrList {n m : Nat} (H : BipConcentrator n m) (r : Fin m) : List Nat :=
  ((List.finRange n).filter (fun j => (List.finRange 12).any (fun d => H.adj j d == r))).map
    Fin.val

/-- Every element of `rightNbrList H r` is strictly smaller than `n`. -/
theorem rightNbrList_lt {n m : Nat} (H : BipConcentrator n m) (r : Fin m) :
    ∀ u ∈ rightNbrList H r, u < n := by
  intro u hu
  simp only [rightNbrList, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hu
  obtain ⟨j, _, rfl⟩ := hu
  exact j.isLt

/-- Membership characterization for `rightNbrList H r`. -/
theorem mem_rightNbrList {n m : Nat} (H : BipConcentrator n m) (r : Fin m) (j : Fin n) :
    j.val ∈ rightNbrList H r ↔ ∃ d : Fin 12, H.adj j d = r := by
  simp only [rightNbrList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨j', ⟨d, hd⟩, heq⟩
    have : j' = j := Fin.ext heq
    subst this
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨j, ⟨d, hd⟩, rfl⟩

/-- `rightNbrList H r` is duplicate-free. -/
theorem rightNbrList_nodup {n m : Nat} (H : BipConcentrator n m) (r : Fin m) :
    (rightNbrList H r).Nodup := by
  unfold rightNbrList
  exact ((List.nodup_finRange n).filter _).map Fin.val_injective

/-- Total size of all right-neighbor lists of `H : BipConcentrator n m` is at most `12 * n`. -/
theorem sum_rightNbrList_length_le {n m : Nat} (H : BipConcentrator n m) :
    ∑ r : Fin m, (rightNbrList H r).length ≤ 12 * n := by
  classical
  let E : Finset (Fin n × Fin m) :=
    Finset.univ.image (fun p : Fin n × Fin 12 => (p.1, H.adj p.1 p.2))
  have hEcard : E.card ≤ 12 * n := by
    calc E.card ≤ (Finset.univ : Finset (Fin n × Fin 12)).card := Finset.card_image_le
      _ = n * 12 := by simp [Fintype.card_prod]
      _ = 12 * n := Nat.mul_comm _ _
  have hsum : ∑ r : Fin m, (rightNbrList H r).length = E.card := by
    have hpt : ∀ r : Fin m,
        (rightNbrList H r).length = (E.filter (fun p => p.2 = r)).card := by
      intro r
      rw [← List.toFinset_card_of_nodup (rightNbrList_nodup H r)]
      refine Finset.card_bij (fun u _ => (⟨u, ?_⟩, r)) ?_ ?_ ?_
      · exact rightNbrList_lt H r u (List.mem_toFinset.mp (by assumption))
      · intro u hu
        have hu' := List.mem_toFinset.mp hu
        have hult := rightNbrList_lt H r u hu'
        obtain ⟨d, hd⟩ := (mem_rightNbrList H r ⟨u, hult⟩).mp hu'
        simp only [Finset.mem_filter, E, Finset.mem_image, Finset.mem_univ, true_and,
          Prod.mk.injEq, and_true]
        exact ⟨(⟨u, hult⟩, d), rfl, hd⟩
      · intro u₁ _ u₂ _ h
        exact congrArg (fun p => p.1.val) h
      · intro p hp
        simp only [Finset.mem_filter, E, Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨⟨⟨j, d⟩, rfl⟩, hr⟩ := hp
        subst hr
        refine ⟨j.val, List.mem_toFinset.mpr ((mem_rightNbrList H (H.adj j d) j).mpr ⟨d, rfl⟩), ?_⟩
        ext <;> rfl
    simp_rw [hpt]
    rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
      (t := (Finset.univ : Finset (Fin m))) (fun _ _ => Finset.mem_univ _)]
  omega

/-- Prefix offset for the input merge combs of `H : BipConcentrator n m`: right vertex `r` owns
the interval `[inCombOff H r, inCombOff H (r + 1))` of length `(rightNbrList H r).length`. -/
def inCombOff {n m : Nat} (H : BipConcentrator n m) (r : Nat) : Nat :=
  n + ∑ s ∈ Finset.range r, (if h : s < m then (rightNbrList H ⟨s, h⟩).length else 0)

/-- Step identity for `inCombOff`. -/
theorem inCombOff_succ {n m : Nat} (H : BipConcentrator n m) (r : Fin m) :
    inCombOff H (r.val + 1) = inCombOff H r.val + (rightNbrList H r).length := by
  unfold inCombOff
  rw [Finset.sum_range_succ]
  simp only [r.isLt, ↓reduceDIte]
  rw [Nat.add_assoc]

/-- Monotonicity of `inCombOff`. -/
theorem inCombOff_mono {n m : Nat} (H : BipConcentrator n m) {a b : Nat} (hab : a ≤ b) :
    inCombOff H a ≤ inCombOff H b := by
  unfold inCombOff
  have hsub : Finset.range a ⊆ Finset.range b := Finset.range_mono hab
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub) n

/-- Upper bound on the end of all input merge combs: `inCombOff H m ≤ n + 12 * n`. -/
theorem inCombOff_end_le {n m : Nat} (H : BipConcentrator n m) :
    inCombOff H m ≤ n + 12 * n := by
  unfold inCombOff
  have hsum : (∑ s ∈ Finset.range m,
      if h : s < m then (rightNbrList H ⟨s, h⟩).length else 0) =
      ∑ r : Fin m, (rightNbrList H r).length := by
    rw [← Fin.sum_univ_eq_sum_range (fun s =>
      if h : s < m then (rightNbrList H ⟨s, h⟩).length else 0)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [r.isLt]
  rw [hsum]
  exact Nat.add_le_add_left (sum_rightNbrList_length_le H) n

/-- Locate the unique right index `r < m` whose input merge comb interval contains `v`
(when `n ≤ v < inCombOff H m`). -/
def findInCombIdx {n m : Nat} (H : BipConcentrator n m) (v : Nat) : Option (Fin m) :=
  (List.finRange m).find? (fun r => decide (inCombOff H r.val ≤ v ∧ v < inCombOff H (r.val + 1)))

/-- Specification of `findInCombIdx`: `v` lies in `[inCombOff H r, inCombOff H (r + 1))` iff
`findInCombIdx H v = some r`. -/
theorem findInCombIdx_eq_some_iff {n m : Nat} (H : BipConcentrator n m) (v : Nat) (r : Fin m) :
    findInCombIdx H v = some r ↔ inCombOff H r.val ≤ v ∧ v < inCombOff H (r.val + 1) := by
  constructor
  · intro h
    have hpred := List.find?_some h
    simpa using hpred
  · rintro ⟨hle, hlt⟩
    have hex : ∃ r' ∈ List.finRange m,
        decide (inCombOff H r'.val ≤ v ∧ v < inCombOff H (r'.val + 1)) = true :=
      ⟨r, List.mem_finRange r, by simp [hle, hlt]⟩
    obtain ⟨r', hr'eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hr' := List.find?_some hr'eq
    simp only [decide_eq_true_eq] at hr'
    have heq : r' = r := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt' | hgt'
      · have := inCombOff_mono H (show r'.val + 1 ≤ r.val by omega)
        omega
      · have := inCombOff_mono H (show r.val + 1 ≤ r'.val by omega)
        omega
    subst heq
    exact hr'eq

/-- Direct induction locating the unique interval `[inCombOff H s, inCombOff H (s + 1))`
containing `v` for `inCombOff H 0 ≤ v < inCombOff H k`. -/
theorem exists_inCombIdx_aux {n m : Nat} (H : BipConcentrator n m) :
    ∀ k, k ≤ m → ∀ v, inCombOff H 0 ≤ v → v < inCombOff H k →
      ∃ r : Fin m, inCombOff H r.val ≤ v ∧ v < inCombOff H (r.val + 1)
  | 0, _, _, hlo, hhi => by omega
  | k + 1, hk, v, hlo, hhi => by
      by_cases hv : v < inCombOff H k
      · exact exists_inCombIdx_aux H k (by omega) v hlo hv
      · exact ⟨⟨k, by omega⟩, by dsimp only; omega, by dsimp only; exact hhi⟩

/-- Existence of a matching comb index for every `v` with `n ≤ v < inCombOff H m`. -/
theorem exists_inCombIdx {n m : Nat} (H : BipConcentrator n m) {v : Nat}
    (hlo : n ≤ v) (hhi : v < inCombOff H m) :
    ∃ r : Fin m, inCombOff H r.val ≤ v ∧ v < inCombOff H (r.val + 1) :=
  exists_inCombIdx_aux H m le_rfl v (by simpa [inCombOff] using hlo) hhi

/-- Deduplicated leaf list for output `j` in the Valiant recursive step: bypass input `j.val`
followed by the shifted outputs `recBase + Grec.out (H.adj j d)` for `d : Fin 12`. -/
def outLeafList {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m) (recBase : Nat)
    (j : Fin n) : List Nat :=
  (j.val :: (List.finRange 12).map (fun d => recBase + Grec.out (H.adj j d))).dedup

/-- Length of `outLeafList` is at most `13`. -/
theorem outLeafList_length_le {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m)
    (recBase : Nat) (j : Fin n) : (outLeafList H Grec recBase j).length ≤ 13 := by
  unfold outLeafList
  refine le_trans (List.Sublist.length_le (List.dedup_sublist _)) ?_
  simp

/-- Every vertex in `outLeafList` lies strictly below `recBase + Grec.size`. -/
theorem outLeafList_lt {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m)
    (recBase : Nat) (hn : n ≤ recBase) (j : Fin n) :
    ∀ u ∈ outLeafList H Grec recBase j, u < recBase + Grec.size := by
  intro u hu
  rw [outLeafList, List.mem_dedup] at hu
  simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hu
  rcases hu with rfl | ⟨d, rfl⟩
  · have := j.isLt; omega
  · have := Grec.out_lt (H.adj j d); omega

/-- Reverse lookup of whether `v` equals `Grec.inp r` for some `r : Fin m`. -/
def findRecInp {m : Nat} (Grec : IODAG m) (v : Nat) : Option (Fin m) :=
  (List.finRange m).find? (fun r => decide (Grec.inp r = v))

/-- Specification of `findRecInp`. -/
theorem findRecInp_eq_some_iff {m : Nat} (Grec : IODAG m) (v : Nat) (r : Fin m) :
    findRecInp Grec v = some r ↔ Grec.inp r = v := by
  constructor
  · intro h
    have := List.find?_some h
    simpa using this
  · intro heq
    have hex : ∃ r' ∈ List.finRange m, decide (Grec.inp r' = v) = true :=
      ⟨r, List.mem_finRange r, by simp [heq]⟩
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hpred := List.find?_some hr'
    simp only [decide_eq_true_eq] at hpred
    have : r' = r := Grec.inp_inj (hpred.trans heq.symm)
    subst this
    exact hr'

/-- Predecessor function for the Valiant–Pippenger recursive step `valiantStep H Grec`. -/
def valiantStepPreds {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m) (v : Nat) : List Nat :=
  if v < n then []
  else if v < inCombOff H m then
    match findInCombIdx H v with
    | none => []
    | some r => combPreds (inCombOff H r.val) (rightNbrList H r) (v - inCombOff H r.val)
  else if v < inCombOff H m + Grec.size then
    match findRecInp Grec (v - inCombOff H m) with
    | some r =>
        if (rightNbrList H r).length = 0 then []
        else [inCombOff H (r.val + 1) - 1]
    | none => (Grec.preds (v - inCombOff H m)).map (fun u => inCombOff H m + u)
  else if v < inCombOff H m + Grec.size + 13 * n then
    if hj : (v - (inCombOff H m + Grec.size)) / 13 < n then
      combPreds (inCombOff H m + Grec.size + 13 * ((v - (inCombOff H m + Grec.size)) / 13))
        (outLeafList H Grec (inCombOff H m) ⟨(v - (inCombOff H m + Grec.size)) / 13, hj⟩)
        ((v - (inCombOff H m + Grec.size)) % 13)
    else []
  else []

/-- **Valiant–Pippenger recursive step (`valiantStep H Grec`).**
Given a bipartite concentrator `H : BipConcentrator n m` and a smaller `m`-superconcentrator
`Grec : IODAG m`, builds an `IODAG n` of size `inCombOff H m + Grec.size + 13 * n` with
vertex layout:
- `[0, n)`: inputs `I`,
- `[n, recBase)`: input merge combs `T_in(r)` (`recBase = inCombOff H m`),
- `[recBase, outBase)`: shifted `Grec` (`outBase = recBase + Grec.size`), where each `Grec.inp r`
  receives the root of `T_in(r)` as its single predecessor when `rightNbrList H r` is nonempty,
- `[outBase, outBase + 13 * n)`: output merge combs `T_O(j)` of fixed stride `13`, merging the
  bypass input `j` and all outputs `Grec.out (H.adj j d)` (`d < 12`) to `out j = outBase + 13*j + 12`.
-/
def valiantStep {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m) : IODAG n where
  size := inCombOff H m + Grec.size + 13 * n
  preds := valiantStepPreds H Grec
  pred_lt := by
    intro v hv u hu
    unfold valiantStepPreds at hu
    have hn_le_rec : n ≤ inCombOff H m := by dsimp only [inCombOff]; omega
    by_cases h1 : v < n
    · simp [h1] at hu
    by_cases h2 : v < inCombOff H m
    · simp only [h1, h2, ↓reduceIte] at hu
      cases hf : findInCombIdx H v with
      | none => simp [hf] at hu
      | some r =>
          rw [hf] at hu
          obtain ⟨hlo, hhi⟩ := (findInCombIdx_eq_some_iff H v r).mp hf
          have hrge : n ≤ inCombOff H r.val := by dsimp only [inCombOff]; omega
          have hlt := combPreds_lt (inCombOff H r.val) (rightNbrList H r) (v - inCombOff H r.val)
            (fun x hx => lt_of_lt_of_le (rightNbrList_lt H r x hx) hrge) u hu
          omega
    by_cases h3 : v < inCombOff H m + Grec.size
    · simp only [h1, h2, h3, ↓reduceIte] at hu
      cases hf : findRecInp Grec (v - inCombOff H m) with
      | some r =>
          rw [hf] at hu
          by_cases hlen0 : (rightNbrList H r).length = 0
          · simp [hlen0] at hu
          · simp only [hlen0, ↓reduceIte, List.mem_singleton] at hu
            subst hu
            have hmono := inCombOff_mono H (show r.val + 1 ≤ m by exact r.isLt)
            have hpos : 0 < inCombOff H (r.val + 1) := by rw [inCombOff_succ]; omega
            omega
      | none =>
          rw [hf] at hu
          simp only [List.mem_map] at hu
          obtain ⟨u', hu', rfl⟩ := hu
          have := Grec.pred_lt (v - inCombOff H m) (by omega) u' hu'
          omega
    · simp only [h1, h2, h3, hv, ↓reduceIte] at hu
      by_cases hj : (v - (inCombOff H m + Grec.size)) / 13 < n
      · simp only [hj, ↓reduceDIte] at hu
        have hlt := combPreds_lt
          (inCombOff H m + Grec.size + 13 * ((v - (inCombOff H m + Grec.size)) / 13))
          (outLeafList H Grec (inCombOff H m) ⟨(v - (inCombOff H m + Grec.size)) / 13, hj⟩)
          ((v - (inCombOff H m + Grec.size)) % 13)
          (fun x hx => by
            have hx' := outLeafList_lt H Grec (inCombOff H m) hn_le_rec ⟨_, hj⟩ x hx
            omega) u hu
        have hdiv : 13 * ((v - (inCombOff H m + Grec.size)) / 13) +
            (v - (inCombOff H m + Grec.size)) % 13 = v - (inCombOff H m + Grec.size) :=
          Nat.div_add_mod (v - (inCombOff H m + Grec.size)) 13
        omega
      · simp [hj] at hu
  fanin_le := by
    intro v
    unfold valiantStepPreds
    by_cases h1 : v < n
    · simp [h1]
    by_cases h2 : v < inCombOff H m
    · simp only [h1, h2, ↓reduceIte]
      cases findInCombIdx H v with
      | none => simp
      | some r => exact combPreds_length_le _ _ _
    by_cases h3 : v < inCombOff H m + Grec.size
    · simp only [h1, h2, h3, ↓reduceIte]
      cases findRecInp Grec (v - inCombOff H m) with
      | some r =>
          by_cases hlen0 : (rightNbrList H r).length = 0 <;> simp [hlen0]
      | none => simp [Grec.fanin_le]
    by_cases h4 : v < inCombOff H m + Grec.size + 13 * n
    · simp only [h1, h2, h3, h4, ↓reduceIte]
      by_cases hj : (v - (inCombOff H m + Grec.size)) / 13 < n
      · simp only [hj, ↓reduceDIte]; exact combPreds_length_le _ _ _
      · simp [hj]
    · simp [h1, h2, h3, h4]
  preds_nodup := by
    intro v
    unfold valiantStepPreds
    have hn_le_rec : n ≤ inCombOff H m := by dsimp only [inCombOff]; omega
    by_cases h1 : v < n
    · simp [h1]
    by_cases h2 : v < inCombOff H m
    · simp only [h1, h2, ↓reduceIte]
      cases findInCombIdx H v with
      | none => simp
      | some r =>
          have hrge : n ≤ inCombOff H r.val := by dsimp only [inCombOff]; omega
          exact combPreds_nodup _ _ _ (fun x hx =>
            lt_of_lt_of_le (rightNbrList_lt H r x hx) hrge)
    by_cases h3 : v < inCombOff H m + Grec.size
    · simp only [h1, h2, h3, ↓reduceIte]
      cases findRecInp Grec (v - inCombOff H m) with
      | some r =>
          by_cases hlen0 : (rightNbrList H r).length = 0 <;> simp [hlen0]
      | none => exact (Grec.preds_nodup _).map (fun _ _ h => by omega)
    by_cases h4 : v < inCombOff H m + Grec.size + 13 * n
    · simp only [h1, h2, h3, h4, ↓reduceIte]
      by_cases hj : (v - (inCombOff H m + Grec.size)) / 13 < n
      · simp only [hj, ↓reduceDIte]
        exact combPreds_nodup _ _ _ (fun x hx => by
          have hx' := outLeafList_lt H Grec (inCombOff H m) hn_le_rec ⟨_, hj⟩ x hx
          omega)
      · simp [hj]
    · simp [h1, h2, h3, h4]
  inp := fun i => i.val
  inp_lt := fun i => by
    have : n ≤ inCombOff H m := by dsimp only [inCombOff]; omega
    omega
  inp_inj := fun _ _ h => Fin.ext h
  inp_source := fun i => by
    simp [valiantStepPreds, i.isLt]
  out := fun j => inCombOff H m + Grec.size + 13 * j.val + 12
  out_lt := fun j => by have := j.isLt; omega
  out_inj := fun j₁ j₂ h => by dsimp only at h; ext; omega

/-- Size of `valiantStep H Grec` is at most `26 * n + Grec.size`. -/
theorem valiantStep_size_le {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m) :
    (valiantStep H Grec).size ≤ 26 * n + Grec.size := by
  change inCombOff H m + Grec.size + 13 * n ≤ 26 * n + Grec.size
  have := inCombOff_end_le H
  omega

/-- Private input merge comb vertex set `T_in(r)` for right vertex `r : Fin m` in `valiantStep`. -/
def valiantInComb {n m : Nat} (H : BipConcentrator n m) (r : Fin m) : Finset Nat :=
  (Finset.range (rightNbrList H r).length).image (fun t => inCombOff H r.val + t)

/-- Private output merge comb vertex set `T_O(j)` for output `j : Fin n` in `valiantStep`. -/
def valiantOutComb {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m) (j : Fin n) :
    Finset Nat :=
  (Finset.range 13).image (fun t => inCombOff H m + Grec.size + 13 * j.val + t)

/-- Vertex set of the embedded recursive `Grec` inside `valiantStep H Grec`. -/
def valiantRecVerts {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m) : Finset Nat :=
  (Finset.range Grec.size).image (fun w => inCombOff H m + w)

/-- Distinct right vertices have disjoint input merge combs `valiantInComb`. -/
theorem valiantInComb_disjoint {n m : Nat} (H : BipConcentrator n m) {r₁ r₂ : Fin m}
    (hne : r₁ ≠ r₂) : Disjoint (valiantInComb H r₁) (valiantInComb H r₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [valiantInComb, Finset.mem_image, Finset.mem_range] at hv1 hv2
  obtain ⟨t₁, ht₁, rfl⟩ := hv1
  obtain ⟨t₂, ht₂, heq⟩ := hv2
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have h1 := inCombOff_succ H r₁
    have h2 := inCombOff_mono H (show r₁.val + 1 ≤ r₂.val by omega)
    omega
  · have h1 := inCombOff_succ H r₂
    have h2 := inCombOff_mono H (show r₂.val + 1 ≤ r₁.val by omega)
    omega

/-- Distinct outputs have disjoint output merge combs `valiantOutComb`. -/
theorem valiantOutComb_disjoint {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    Disjoint (valiantOutComb H Grec j₁) (valiantOutComb H Grec j₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [valiantOutComb, Finset.mem_image, Finset.mem_range] at hv1 hv2
  obtain ⟨t₁, ht₁, rfl⟩ := hv1
  obtain ⟨t₂, ht₂, heq⟩ := hv2
  apply hne
  ext
  omega

/-- Reachability through an output merge comb `valiantOutComb` from any vertex in `outLeafList`. -/
private theorem valiantStep_outComb_reach {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m)
    (S : Finset Nat) (j : Fin n) {u : Nat}
    (hu : u ∈ outLeafList H Grec (inCombOff H m) j)
    (huS : u ∉ S) (hcomb : Disjoint S (valiantOutComb H Grec j)) :
    ReachAvoiding (valiantStep H Grec).toIdxDAG S u ((valiantStep H Grec).out j) := by
  set recBase := inCombOff H m
  set outBase := recBase + Grec.size
  have hn_le_rec : n ≤ recBase := by dsimp only [recBase, inCombOff]; omega
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hu
  have ht13 : t < 13 := lt_of_lt_of_le ht (outLeafList_length_le H Grec recBase j)
  have hpreds : ∀ k, k < 13 →
      (valiantStep H Grec).toIdxDAG.preds (outBase + 13 * j.val + k) =
      combPreds (outBase + 13 * j.val) (outLeafList H Grec recBase j) k := by
    intro k hk
    change valiantStepPreds H Grec (outBase + 13 * j.val + k) = _
    unfold valiantStepPreds
    have h1 : ¬ (outBase + 13 * j.val + k < n) := by omega
    have h2 : ¬ (outBase + 13 * j.val + k < inCombOff H m) := by omega
    have h3 : ¬ (outBase + 13 * j.val + k < inCombOff H m + Grec.size) := by omega
    have h4 : outBase + 13 * j.val + k < inCombOff H m + Grec.size + 13 * n := by
      have := j.isLt; omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    have hsub : outBase + 13 * j.val + k - (inCombOff H m + Grec.size) = 13 * j.val + k := by omega
    rw [hsub]
    have hdiv : (13 * j.val + k) / 13 = j.val := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod : (13 * j.val + k) % 13 = k := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    simp only [hdiv, hmod, j.isLt, ↓reduceDIte]
    rfl
  have havoid : ∀ k, k < 13 → outBase + 13 * j.val + k ∉ S := by
    intro k hk hmem
    refine Finset.disjoint_left.mp hcomb hmem ?_
    simp only [valiantOutComb, Finset.mem_image, Finset.mem_range]
    exact ⟨k, hk, rfl⟩
  have hult : u < (valiantStep H Grec).toIdxDAG.size := by
    have := outLeafList_lt H Grec recBase hn_le_rec j u hu
    change u < outBase + 13 * n
    omega
  have hreach := comb_reachAvoiding (G := (valiantStep H Grec).toIdxDAG) (S := S)
    (base := outBase + 13 * j.val) (len := 13) (ls := outLeafList H Grec recBase j)
    (by change outBase + 13 * j.val + 13 ≤ outBase + 13 * n; have := j.isLt; omega)
    hpreds havoid ht ht13 (by rw [hget]; exact hult) (by rw [hget]; exact huS) 12 (by omega)
    (by omega)
  rw [hget] at hreach
  exact hreach

/-- Reachability through an input merge comb `valiantInComb H r` from a left neighbor `j` to the
shifted recursive input `inCombOff H m + Grec.inp r`. -/
private theorem valiantStep_inComb_reach {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m)
    (S : Finset Nat) (j : Fin n) (r : Fin m) (d : Fin 12) (hadj : H.adj j d = r)
    (hjS : j.val ∉ S) (hcomb : Disjoint S (valiantInComb H r))
    (hrS : inCombOff H m + Grec.inp r ∉ S) :
    ReachAvoiding (valiantStep H Grec).toIdxDAG S j.val (inCombOff H m + Grec.inp r) := by
  set recBase := inCombOff H m
  set outBase := recBase + Grec.size
  have hmem : j.val ∈ rightNbrList H r := (mem_rightNbrList H r j).mpr ⟨d, hadj⟩
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hmem
  have hlen_pos : 0 < (rightNbrList H r).length := by omega
  have hsucc := inCombOff_succ H r
  have hmono := inCombOff_mono H (show r.val + 1 ≤ m by exact r.isLt)
  have hpreds : ∀ k, k < (rightNbrList H r).length →
      (valiantStep H Grec).toIdxDAG.preds (inCombOff H r.val + k) =
      combPreds (inCombOff H r.val) (rightNbrList H r) k := by
    intro k hk
    change valiantStepPreds H Grec (inCombOff H r.val + k) = _
    unfold valiantStepPreds
    have hrge : n ≤ inCombOff H r.val := by dsimp only [inCombOff]; omega
    have h1 : ¬ (inCombOff H r.val + k < n) := by omega
    have h2 : inCombOff H r.val + k < inCombOff H m := by omega
    simp only [h1, h2, ↓reduceIte]
    have hfind : findInCombIdx H (inCombOff H r.val + k) = some r :=
      (findInCombIdx_eq_some_iff H _ r).mpr ⟨by omega, by omega⟩
    rw [hfind]
    simp only [Nat.add_sub_cancel_left]
  have havoid : ∀ k, k < (rightNbrList H r).length → inCombOff H r.val + k ∉ S := by
    intro k hk hmem'
    refine Finset.disjoint_left.mp hcomb hmem' ?_
    simp only [valiantInComb, Finset.mem_image, Finset.mem_range]
    exact ⟨k, hk, rfl⟩
  have hcomb_reach := comb_reachAvoiding (G := (valiantStep H Grec).toIdxDAG) (S := S)
    (base := inCombOff H r.val) (len := (rightNbrList H r).length) (ls := rightNbrList H r)
    (by change inCombOff H r.val + (rightNbrList H r).length ≤ outBase + 13 * n; omega)
    hpreds havoid ht ht
    (by rw [hget]; change j.val < outBase + 13 * n
        have : n ≤ recBase := by dsimp only [recBase, inCombOff]; omega
        have := j.isLt; omega)
    (by rw [hget]; exact hjS)
    ((rightNbrList H r).length - 1) (by omega) (by omega)
  rw [hget] at hcomb_reach
  have hstep_pred : inCombOff H r.val + ((rightNbrList H r).length - 1) ∈
      (valiantStep H Grec).toIdxDAG.preds (recBase + Grec.inp r) := by
    change _ ∈ valiantStepPreds H Grec (recBase + Grec.inp r)
    unfold valiantStepPreds
    have hn_le : n ≤ recBase := by dsimp only [recBase, inCombOff]; omega
    have h1 : ¬ (recBase + Grec.inp r < n) := by omega
    have h2 : ¬ (recBase + Grec.inp r < inCombOff H m) := by omega
    have h3 : recBase + Grec.inp r < inCombOff H m + Grec.size := by have := Grec.inp_lt r; omega
    simp only [h1, h2, h3, ↓reduceIte]
    have hsub : recBase + Grec.inp r - inCombOff H m = Grec.inp r := by omega
    rw [hsub]
    have hfind : findRecInp Grec (Grec.inp r) = some r :=
      (findRecInp_eq_some_iff Grec _ r).mpr rfl
    rw [hfind]
    have hne0 : (rightNbrList H r).length ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, List.mem_singleton]
    omega
  exact ReachAvoiding.step hcomb_reach
    (by change recBase + Grec.inp r < outBase + 13 * n; have := Grec.inp_lt r; omega)
    hstep_pred hrS

/-- Lifting a `ReachAvoiding` path inside `Grec` into `valiantStep H Grec`. -/
private theorem valiantStep_lift_rec_reach {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m)
    (S : Finset Nat) {u v : Nat}
    (h : ReachAvoiding Grec.toIdxDAG
      ((Finset.range Grec.size).filter (fun w => inCombOff H m + w ∈ S)) u v) :
    ReachAvoiding (valiantStep H Grec).toIdxDAG S (inCombOff H m + u) (inCombOff H m + v) := by
  set recBase := inCombOff H m
  set outBase := recBase + Grec.size
  have hn_le : n ≤ recBase := by dsimp only [recBase, inCombOff]; omega
  induction h with
  | refl hu hS =>
      have hu' : u < Grec.size := hu
      refine ReachAvoiding.refl (by change recBase + u < outBase + 13 * n; omega) ?_
      intro hmem
      exact hS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu', hmem⟩)
  | @step b c _ hw hxy hS ih =>
      have hw' : c < Grec.size := hw
      refine ReachAvoiding.step ih (by change recBase + c < outBase + 13 * n; omega) ?_ ?_
      · change recBase + b ∈ valiantStepPreds H Grec (recBase + c)
        unfold valiantStepPreds
        have h1 : ¬ (recBase + c < n) := by omega
        have h2 : ¬ (recBase + c < inCombOff H m) := by omega
        have h3 : recBase + c < inCombOff H m + Grec.size := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        have hsub : recBase + c - inCombOff H m = c := by omega
        rw [hsub]
        cases hf : findRecInp Grec c with
        | some r =>
            have hrc := (findRecInp_eq_some_iff Grec c r).mp hf
            have hsrc := Grec.inp_source r
            rw [hrc] at hsrc
            change b ∈ Grec.preds c at hxy
            rw [hsrc] at hxy
            cases hxy
        | none =>
            exact List.mem_map.mpr ⟨b, hxy, rfl⟩
      · intro hmem
        exact hS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw', hmem⟩)

/-- **Valiant–Pippenger superconcentrator preservation.** If `Grec : IODAG m` is an
`m`-superconcentrator and `H : BipConcentrator n m` expands subsets of size `≤ n / 2`, then
`valiantStep H Grec` is an `n`-superconcentrator. -/
theorem valiantStep_isSuperconcentrator {n m : Nat} (H : BipConcentrator n m) (Grec : IODAG m)
    (hrec : IsSuperconcentratorCut Grec) : IsSuperconcentratorCut (valiantStep H Grec) := by
  classical
  intro A B S hsep
  set recBase := inCombOff H m
  set outBase := recBase + Grec.size
  have hn_le : n ≤ recBase := by dsimp only [recBase, inCombOff]; omega
  -- Split `A` and `B` into matched indices `M = A ∩ B` and disjoint remainders `A' = A \ B`,
  -- `B' = B \ A`.
  let M : Finset (Fin n) := A ∩ B
  let A' : Finset (Fin n) := A \ B
  let B' : Finset (Fin n) := B \ A
  -- Partition `S` into five pairwise disjoint subsets.
  let fM (j : Fin n) : Finset Nat := insert j.val (valiantOutComb H Grec j)
  let S_M : Finset Nat := S ∩ M.biUnion fM
  let S_A : Finset Nat := S ∩ A'.image Fin.val
  let S_B : Finset Nat := S ∩ B'.biUnion (valiantOutComb H Grec)
  let S_in : Finset Nat := S ∩ Finset.Ico n recBase
  let S_rec : Finset Nat := S ∩ valiantRecVerts H Grec
  -- Helper bounds on membership in each region.
  have hOut_ge : ∀ (j : Fin n) v, v ∈ valiantOutComb H Grec j → outBase ≤ v := by
    intro j v hv
    simp only [valiantOutComb, Finset.mem_image, Finset.mem_range] at hv
    obtain ⟨t, _, rfl⟩ := hv; omega
  have hRec_bounds : ∀ v, v ∈ valiantRecVerts H Grec → recBase ≤ v ∧ v < outBase := by
    intro v hv
    simp only [valiantRecVerts, Finset.mem_image, Finset.mem_range] at hv
    obtain ⟨w, hw, rfl⟩ := hv; omega
  have hM_out_disj : ∀ j₁ ∈ M, ∀ j₂ ∈ B', Disjoint (valiantOutComb H Grec j₁)
      (valiantOutComb H Grec j₂) := by
    intro j₁ hj₁ j₂ hj₂
    apply valiantOutComb_disjoint H Grec
    intro heq; subst heq
    exact (Finset.mem_sdiff.mp hj₂).2 (Finset.mem_inter.mp hj₁).1
  -- Mutual disjointness of the five pieces of `S`.
  have hd_MA : Disjoint S_M S_A := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S_M, S_A, fM, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_image] at hv1 hv2
    obtain ⟨_, j₁, hj₁, rfl | hvc⟩ := hv1
    · obtain ⟨_, j₂, hj₂, heq⟩ := hv2
      have : j₁ = j₂ := Fin.ext heq.symm
      subst this
      exact (Finset.mem_sdiff.mp hj₂).2 (Finset.mem_inter.mp hj₁).2
    · obtain ⟨_, j₂, _, rfl⟩ := hv2
      have := hOut_ge j₁ _ hvc
      have := j₂.isLt; omega
  have hd_MB : Disjoint S_M S_B := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S_M, S_B, fM, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_insert] at hv1 hv2
    obtain ⟨_, j₁, hj₁, rfl | hvc1⟩ := hv1
    · obtain ⟨_, j₂, _, hvc2⟩ := hv2
      have := hOut_ge j₂ _ hvc2; have := j₁.isLt; omega
    · obtain ⟨_, j₂, hj₂, hvc2⟩ := hv2
      exact Finset.disjoint_left.mp (hM_out_disj j₁ hj₁ j₂ hj₂) hvc1 hvc2
  have hd_AB : Disjoint S_A S_B := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S_A, S_B, Finset.mem_inter, Finset.mem_image, Finset.mem_biUnion] at hv1 hv2
    obtain ⟨_, j₁, _, rfl⟩ := hv1
    obtain ⟨_, j₂, _, hvc⟩ := hv2
    have := hOut_ge j₂ _ hvc; have := j₁.isLt; omega
  have hd_in_MAB : Disjoint S_in (S_M ∪ S_A ∪ S_B) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S_in, Finset.mem_inter, Finset.mem_Ico] at hv1
    simp only [Finset.mem_union, S_M, S_A, S_B, fM, Finset.mem_inter, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_image] at hv2
    rcases hv2 with (⟨_, j, _, rfl | hvc⟩ | ⟨_, j, _, rfl⟩) | ⟨_, j, _, hvc⟩
    · have := j.isLt; omega
    · have := hOut_ge j _ hvc; omega
    · have := j.isLt; omega
    · have := hOut_ge j _ hvc; omega
  have hd_rec_rest : Disjoint S_rec (S_M ∪ S_A ∪ S_B ∪ S_in) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have ⟨hr1, hr2⟩ := hRec_bounds v (Finset.mem_inter.mp hv1).2
    simp only [Finset.mem_union, S_M, S_A, S_B, S_in, fM, Finset.mem_inter, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_image, Finset.mem_Ico] at hv2
    rcases hv2 with ((⟨_, j, _, rfl | hvc⟩ | ⟨_, j, _, rfl⟩) | ⟨_, j, _, hvc⟩) | ⟨_, hlo, hhi⟩
    · have := j.isLt; omega
    · have := hOut_ge j _ hvc; omega
    · have := j.isLt; omega
    · have := hOut_ge j _ hvc; omega
    · omega
  have hfive_le : S_M.card + S_A.card + S_B.card + S_in.card + S_rec.card ≤ S.card := by
    have hsub : S_M ∪ S_A ∪ S_B ∪ S_in ∪ S_rec ⊆ S := by
      intro v hv
      simp only [Finset.mem_union, S_M, S_A, S_B, S_in, S_rec, Finset.mem_inter] at hv
      rcases hv with (((h | h) | h) | h) | h <;> exact h.1
    have hcard_u : (S_M ∪ S_A ∪ S_B ∪ S_in ∪ S_rec).card =
        S_M.card + S_A.card + S_B.card + S_in.card + S_rec.card := by
      rw [Finset.card_union_of_disjoint hd_rec_rest.symm,
        Finset.card_union_of_disjoint hd_in_MAB.symm,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_MB, hd_AB⟩),
        Finset.card_union_of_disjoint hd_MA]
    rw [← hcard_u]
    exact Finset.card_le_card hsub
  -- Piece 1: `M.card ≤ S_M.card` via direct bypass edges `j → out j`.
  have hSM_ge : M.card ≤ S_M.card := by
    apply card_inter_biUnion_ge_of_disjoint M fM S
    · intro j₁ _ j₂ _ hne
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [fM, Finset.mem_insert] at hv1 hv2
      rcases hv1 with rfl | hc1 <;> rcases hv2 with h2 | hc2
      · exact hne (Fin.ext h2)
      · have := hOut_ge j₂ _ hc2; have := j₁.isLt; omega
      · subst h2; have := hOut_ge j₁ _ hc1; have := j₂.isLt; omega
      · exact Finset.disjoint_left.mp (valiantOutComb_disjoint H Grec hne) hc1 hc2
    · intro j hj
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hjS : j.val ∉ S := fun hmem => by
        have : j.val ∈ S ∩ fM j := Finset.mem_inter.mpr ⟨hmem, Finset.mem_insert_self _ _⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      have hcomb : Disjoint S (valiantOutComb H Grec j) := by
        rw [Finset.disjoint_left]
        intro v hvS hvC
        have : v ∈ S ∩ fM j := Finset.mem_inter.mpr ⟨hvS, Finset.mem_insert_of_mem hvC⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      have hleaf : j.val ∈ outLeafList H Grec recBase j := by
        rw [outLeafList, List.mem_dedup]; exact List.mem_cons_self
      have hreach := valiantStep_outComb_reach H Grec S j hleaf hjS hcomb
      exact hsep _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hj).1)
        _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hj).2) hreach
  -- Piece 2: Surviving inputs `A'' ⊆ A'`.
  let A'' : Finset (Fin n) := A'.filter (fun j => j.val ∉ S)
  have hA''_card : A'.card ≤ A''.card + S_A.card := by
    have hsplit : A'.card = A''.card + (A'.filter (fun j => j.val ∈ S)).card := by
      have h := Finset.card_filter_add_card_filter_not (s := A') (p := fun j : Fin n => j.val ∉ S)
      have h' : (A'.filter (fun j : Fin n => ¬ j.val ∉ S)) = A'.filter (fun j => j.val ∈ S) := by
        ext j; simp
      rw [h'] at h
      exact h.symm
    have hsub : (A'.filter (fun j => j.val ∈ S)).image Fin.val ⊆ S_A := by
      intro v hv
      simp only [Finset.mem_image, Finset.mem_filter] at hv
      obtain ⟨j, ⟨hjA, hjS⟩, rfl⟩ := hv
      exact Finset.mem_inter.mpr ⟨hjS, Finset.mem_image_of_mem _ hjA⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hle
    omega
  -- Piece 3: Surviving outputs `B'' ⊆ B'`.
  let B'' : Finset (Fin n) := B'.filter (fun j => Disjoint S (valiantOutComb H Grec j))
  have hB''_card : B'.card ≤ B''.card + S_B.card := by
    let Bbad := B'.filter (fun j => ¬ Disjoint S (valiantOutComb H Grec j))
    have hsplit : B'.card = B''.card + Bbad.card :=
      (Finset.card_filter_add_card_filter_not (s := B')
        (p := fun j : Fin n => Disjoint S (valiantOutComb H Grec j))).symm
    have hbad_le : Bbad.card ≤ S_B.card := by
      have h1 : Bbad.card ≤ (S ∩ Bbad.biUnion (valiantOutComb H Grec)).card := by
        apply card_inter_biUnion_ge_of_disjoint Bbad (valiantOutComb H Grec) S
        · intro j₁ _ j₂ _ hne; exact valiantOutComb_disjoint H Grec hne
        · intro j hj
          have hnd := (Finset.mem_filter.mp hj).2
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨v, hvS, hvC⟩ := hnd
          exact ⟨v, Finset.mem_inter.mpr ⟨hvS, hvC⟩⟩
      refine le_trans h1 (Finset.card_le_card ?_)
      exact Finset.inter_subset_inter_left (Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.filter_subset _ _))
    omega
  -- Piece 4: Surviving right neighbors `Arec ⊆ bipNbrs H.adj A''` and `Brec = bipNbrs H.adj B''`.
  let NA := bipNbrs H.adj A''
  let NB := bipNbrs H.adj B''
  let Arec : Finset (Fin m) := NA.filter (fun r => Disjoint S (valiantInComb H r))
  have hArec_card : NA.card ≤ Arec.card + S_in.card := by
    let NAbad := NA.filter (fun r => ¬ Disjoint S (valiantInComb H r))
    have hsplit : NA.card = Arec.card + NAbad.card :=
      (Finset.card_filter_add_card_filter_not (s := NA)
        (p := fun r : Fin m => Disjoint S (valiantInComb H r))).symm
    have hbad_le : NAbad.card ≤ S_in.card := by
      have h1 : NAbad.card ≤ (S ∩ NAbad.biUnion (valiantInComb H)).card := by
        apply card_inter_biUnion_ge_of_disjoint NAbad (valiantInComb H) S
        · intro r₁ _ r₂ _ hne; exact valiantInComb_disjoint H hne
        · intro r hr
          have hnd := (Finset.mem_filter.mp hr).2
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨v, hvS, hvC⟩ := hnd
          exact ⟨v, Finset.mem_inter.mpr ⟨hvS, hvC⟩⟩
      refine le_trans h1 (Finset.card_le_card ?_)
      apply Finset.inter_subset_inter_left
      intro v hv
      simp only [Finset.mem_biUnion, valiantInComb, Finset.mem_image, Finset.mem_range] at hv
      obtain ⟨r, _, t, ht, rfl⟩ := hv
      simp only [Finset.mem_Ico]
      have hlo : n ≤ inCombOff H r.val := by dsimp only [inCombOff]; omega
      have hsucc := inCombOff_succ H r
      have hmono := inCombOff_mono H (show r.val + 1 ≤ m by exact r.isLt)
      omega
    omega
  -- Piece 5: `S_rec` induces a cut separating `Arec` from `NB` in `Grec`.
  let S_rec_pre : Finset Nat := (Finset.range Grec.size).filter (fun w => recBase + w ∈ S)
  have hSrec_eq : S_rec_pre.card = S_rec.card := by
    refine Finset.card_bij (fun w _ => recBase + w) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hwlt, hwS⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_inter.mpr ⟨hwS, ?_⟩
      simp only [valiantRecVerts, Finset.mem_image, Finset.mem_range]
      exact ⟨w, Finset.mem_range.mp hwlt, rfl⟩
    · intro w₁ _ w₂ _ h; omega
    · intro v hv
      obtain ⟨hvS, hvR⟩ := Finset.mem_inter.mp hv
      simp only [valiantRecVerts, Finset.mem_image, Finset.mem_range] at hvR
      obtain ⟨w, hw, rfl⟩ := hvR
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, hvS⟩, rfl⟩
  have hsep_rec : Separates Grec.toIdxDAG (Arec.image Grec.inp) (NB.image Grec.out) S_rec_pre := by
    intro a ha b hb hreach
    simp only [Finset.mem_image] at ha hb
    obtain ⟨r₁, hr₁, rfl⟩ := ha
    obtain ⟨r₂, hr₂, rfl⟩ := hb
    obtain ⟨hr₁NA, hr₁comb⟩ := Finset.mem_filter.mp hr₁
    simp only [NA, bipNbrs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hr₁NA
    obtain ⟨j₁, hj₁, d₁, hd₁⟩ := hr₁NA
    obtain ⟨hj₁A', hj₁S⟩ := Finset.mem_filter.mp hj₁
    simp only [NB, bipNbrs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hr₂
    obtain ⟨j₂, hj₂, d₂, hd₂⟩ := hr₂
    obtain ⟨hj₂B', hj₂comb⟩ := Finset.mem_filter.mp hj₂
    have hmid := valiantStep_lift_rec_reach H Grec S hreach
    have hr₁S : recBase + Grec.inp r₁ ∉ S := hmid.not_mem.1
    have hr₂S : recBase + Grec.out r₂ ∉ S := hmid.not_mem.2
    have hleft := valiantStep_inComb_reach H Grec S j₁ r₁ d₁ hd₁ hj₁S hr₁comb hr₁S
    have hleaf2 : recBase + Grec.out r₂ ∈ outLeafList H Grec recBase j₂ := by
      rw [outLeafList, List.mem_dedup]
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d₂, List.mem_finRange d₂, ?_⟩)
      rw [hd₂]
    have hright := valiantStep_outComb_reach H Grec S j₂ hleaf2 hr₂S hj₂comb
    exact hsep _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hj₁A').1)
      _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hj₂B').1)
      ((hleft.trans hmid).trans hright)
  have hSrec_ge : min Arec.card NB.card ≤ S_rec.card := by
    rw [← hSrec_eq]
    exact hrec Arec NB S_rec_pre hsep_rec
  -- Combine expansion of `H` on `A''` and `B''` (after trimming if needed to size `≤ n / 2`).
  have hA_split : A.card = M.card + A'.card := by
    have h : A'.card + M.card = A.card := Finset.card_sdiff_add_card_inter A B
    omega
  have hB_split : B.card = M.card + B'.card := by
    have h : B'.card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h
    change B'.card + M.card = B.card at h
    omega
  have hdisj_AB' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hsum_AB' : A'.card + B'.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj_AB']
    calc (A' ∪ B').card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  -- Let `k_rem = min A'.card B'.card`; then `2 * k_rem ≤ A'.card + B'.card ≤ n`, so `k_rem ≤ n / 2`.
  set k_rem := min A'.card B'.card
  have hkrem_le : k_rem ≤ n / 2 := by omega
  have hNA_ge : min A''.card k_rem ≤ NA.card := by
    by_cases hle : A''.card ≤ n / 2
    · exact le_trans (Nat.min_le_left _ _) (H.expand A'' hle)
    · obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq (show k_rem ≤ A''.card by omega)
      calc min A''.card k_rem ≤ k_rem := Nat.min_le_right _ _
        _ = X.card := hXcard.symm
        _ ≤ (bipNbrs H.adj X).card := H.expand X (by omega)
        _ ≤ NA.card := Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hXsub)
  have hNB_ge : min B''.card k_rem ≤ NB.card := by
    by_cases hle : B''.card ≤ n / 2
    · exact le_trans (Nat.min_le_left _ _) (H.expand B'' hle)
    · obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq (show k_rem ≤ B''.card by omega)
      calc min B''.card k_rem ≤ k_rem := Nat.min_le_right _ _
        _ = X.card := hXcard.symm
        _ ≤ (bipNbrs H.adj X).card := H.expand X (by omega)
        _ ≤ NB.card := Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hXsub)
  -- Final arithmetic: `min A.card B.card = M.card + k_rem ≤ S.card`.
  omega

/-- **Recursive Valiant–Pippenger linear-size fan-in-2 `n`-superconcentrator (`valiantSC n`).**
For `n < 4` uses `completeBipIODAG n`; for `n ≥ 4` applies `valiantStep` with
`canonicalBipConcentrator n` and recursive `valiantSC ((3 * n + 3) / 4)`. -/
noncomputable def valiantSC (n : Nat) : IODAG n :=
  if h : 4 ≤ n then
    valiantStep (canonicalBipConcentrator n h) (valiantSC ((3 * n + 3) / 4))
  else
    completeBipIODAG n
termination_by n
decreasing_by omega

/-- **Linear vertex bound for `valiantSC n`.** For every `n : Nat`,
`(valiantSC n).size ≤ 512 * n`. -/
theorem valiantSC_size_le : ∀ n : Nat, (valiantSC n).size ≤ 512 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      unfold valiantSC
      by_cases h : 4 ≤ n
      · simp only [h, ↓reduceDIte]
        have hstep := valiantStep_size_le (canonicalBipConcentrator n h)
          (valiantSC ((3 * n + 3) / 4))
        have hrec := ih ((3 * n + 3) / 4) (by omega)
        omega
      · simp only [h, ↓reduceDIte]
        change n + n * n ≤ 512 * n
        have : n ≤ 3 := by omega
        nlinarith

/-- **Unconditional linear-size fan-in-2 superconcentrators.** For every `n : Nat`, `valiantSC n`
satisfies `IsSuperconcentratorCut`. -/
theorem valiantSC_isSuperconcentrator : ∀ n : Nat, IsSuperconcentratorCut (valiantSC n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      unfold valiantSC
      by_cases h : 4 ≤ n
      · simp only [h, ↓reduceDIte]
        exact valiantStep_isSuperconcentrator (canonicalBipConcentrator n h)
          (valiantSC ((3 * n + 3) / 4)) (ih ((3 * n + 3) / 4) (by omega))
      · simp only [h, ↓reduceDIte]
        exact completeBipIODAG_isSuperconcentrator n

/-! ## Section 4: Black Pebbling Traces, Subgraph Embeddings, and Bottleneck Lemma -/

/-- A `Finset`-valued black pebbling trace on an ambient `IdxDAG`: each step either deletes
pebbles or places at most one vertex `v` whose predecessors are all currently pebbled. -/
structure PebSeq (G : IdxDAG) where
  -- Number of time steps (`configs` is indexed by `0, …, len`).
  len : Nat
  -- Pebble configuration at each time `t ≤ len`.
  cfg : Nat → Finset Nat
  -- Valid transitions: either subset (deletion) or placing one vertex `v` with all preds present.
  step_valid : ∀ t, t < len →
    (cfg (t + 1) ⊆ cfg t) ∨
    ∃ v, v < G.size ∧ cfg (t + 1) ⊆ insert v (cfg t) ∧ ∀ u ∈ G.preds v, u ∈ cfg t

/-- Every single step of a `PebSeq` increases the pebble count on any vertex set `V` by at most `1`. -/
theorem PebSeq.card_inter_step_le {G : IdxDAG} (P : PebSeq G) (V : Finset Nat) {t : Nat}
    (ht : t < P.len) :
    (P.cfg (t + 1) ∩ V).card ≤ (P.cfg t ∩ V).card + 1 := by
  rcases P.step_valid t ht with hdel | ⟨v, _, hsub, _⟩
  · have := Finset.card_le_card (Finset.inter_subset_inter_right (u := V) hdel)
    omega
  · have h1 : P.cfg (t + 1) ∩ V ⊆ insert v (P.cfg t ∩ V) := by
      intro x hx
      obtain ⟨hx1, hxV⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_insert.mp (hsub hx1) with rfl | hxt
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxt, hxV⟩)
    exact le_trans (Finset.card_le_card h1) (Finset.card_insert_le _ _)

/-- If a vertex `v` is absent at step `t` and present at step `t + 1`, then all of its
predecessors in `G` were present at step `t`. -/
theorem PebSeq.preds_mem_of_newly_placed {G : IdxDAG} (P : PebSeq G) {t v : Nat}
    (ht : t < P.len) (hnot : v ∉ P.cfg t) (hmem : v ∈ P.cfg (t + 1)) :
    ∀ u ∈ G.preds v, u ∈ P.cfg t := by
  rcases P.step_valid t ht with hdel | ⟨w, _, hsub, hpars⟩
  · exact absurd (hdel hmem) hnot
  · rcases Finset.mem_insert.mp (hsub hmem) with rfl | hwt
    · exact hpars
    · exact absurd hwt hnot

/-- Project a published `BlackPebTrace G s` (on a `PebDAG`) to a `PebSeq (pebToIdxDAG G)`. -/
def blackPebTrace_toPebSeq {G : PebDAG} {s : Nat} (tr : BlackPebTrace G s) :
    PebSeq (pebToIdxDAG G) where
  len := tr.configs.length - 1
  cfg := fun t =>
    if h : t < tr.configs.length then
      (tr.configs[t]'h).toFinset.image Fin.val
    else ∅
  step_valid := by
    intro t ht
    have ht1 : t + 1 < tr.configs.length := by
      have hne : 0 < tr.configs.length := List.length_pos_of_ne_nil tr.nonempty
      omega
    have ht0 : t < tr.configs.length := by omega
    simp only [ht0, ht1, ↓reduceDIte]
    cases hst : tr.steps_valid t ht1 with
    | del hsub =>
        left
        intro x hx
        simp only [Finset.mem_image, List.mem_toFinset] at hx ⊢
        obtain ⟨u, hu, rfl⟩ := hx
        exact ⟨u, hsub u hu, rfl⟩
    | place v hlen hsub hpars =>
        right
        refine ⟨v.val, v.isLt, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_image, List.mem_toFinset] at hx
          obtain ⟨u, hu, rfl⟩ := hx
          rcases hsub u hu with rfl | hu'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu', rfl⟩)
        · intro u hu
          change u ∈ pebPreds G v.val at hu
          unfold pebPreds at hu
          simp only [v.isLt, ↓reduceDIte] at hu
          cases hp : G.parents v with
          | none => rw [hp] at hu; cases hu
          | some uw =>
              rcases uw with ⟨u₁, u₂⟩
              rw [hp] at hu
              obtain ⟨h1, h2⟩ := hpars u₁ u₂ hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_image.mpr ⟨u₁, List.mem_toFinset.mpr h1, rfl⟩
              · exact Finset.mem_image.mpr ⟨u₂, List.mem_toFinset.mpr h2, rfl⟩

/-- Initial configuration of `blackPebTrace_toPebSeq` is empty. -/
theorem blackPebTrace_toPebSeq_init {G : PebDAG} {s : Nat} (tr : BlackPebTrace G s) :
    (blackPebTrace_toPebSeq tr).cfg 0 = ∅ := by
  have hne : 0 < tr.configs.length := List.length_pos_of_ne_nil tr.nonempty
  simp only [blackPebTrace_toPebSeq, hne, ↓reduceDIte]
  have hhead : tr.configs[0]'hne = [] := by
    rw [← List.head_eq_getElem_zero tr.nonempty]
    exact tr.init_nil
  simp [hhead]

/-- Final configuration of `blackPebTrace_toPebSeq` contains `G.sink.val`. -/
theorem blackPebTrace_toPebSeq_sink {G : PebDAG} {s : Nat} (tr : BlackPebTrace G s) :
    G.sink.val ∈ (blackPebTrace_toPebSeq tr).cfg (blackPebTrace_toPebSeq tr).len := by
  have hne : 0 < tr.configs.length := List.length_pos_of_ne_nil tr.nonempty
  have hlast_lt : tr.configs.length - 1 < tr.configs.length := by omega
  simp only [blackPebTrace_toPebSeq, hlast_lt, ↓reduceDIte, Finset.mem_image, List.mem_toFinset]
  refine ⟨G.sink, ?_, rfl⟩
  have hlast : tr.configs[tr.configs.length - 1]'hlast_lt = tr.configs.getLast tr.nonempty := by
    rw [List.getLast_eq_getElem]
  rw [hlast]
  exact tr.sink_final

/-- Every configuration in `blackPebTrace_toPebSeq tr` has cardinality at most `s + 1`. -/
theorem blackPebTrace_toPebSeq_card_le {G : PebDAG} {s : Nat} (tr : BlackPebTrace G s) (t : Nat) :
    ((blackPebTrace_toPebSeq tr).cfg t).card ≤ s + 1 := by
  induction t with
  | zero =>
      rw [blackPebTrace_toPebSeq_init]
      simp
  | succ t ih =>
      by_cases hlt : t + 1 < tr.configs.length
      · have ht0 : t < tr.configs.length := by omega
        simp only [blackPebTrace_toPebSeq, hlt, ↓reduceDIte]
        cases hst : tr.steps_valid t hlt with
        | del hsub =>
            have hsub' : ((tr.configs[t + 1]'hlt).toFinset.image Fin.val) ⊆
                (blackPebTrace_toPebSeq tr).cfg t := by
              simp only [blackPebTrace_toPebSeq, ht0, ↓reduceDIte]
              intro x hx
              simp only [Finset.mem_image, List.mem_toFinset] at hx ⊢
              obtain ⟨u, hu, rfl⟩ := hx
              exact ⟨u, hsub u hu, rfl⟩
            exact le_trans (Finset.card_le_card hsub') ih
        | place v hlen hsub _ =>
            have hsub' : ((tr.configs[t + 1]'hlt).toFinset.image Fin.val) ⊆
                insert v.val ((tr.configs[t]'ht0).toFinset.image Fin.val) := by
              intro x hx
              simp only [Finset.mem_image, List.mem_toFinset] at hx
              obtain ⟨u, hu, rfl⟩ := hx
              rcases hsub u hu with rfl | hu'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu', rfl⟩)
            calc ((tr.configs[t + 1]'hlt).toFinset.image Fin.val).card
                ≤ (insert v.val ((tr.configs[t]'ht0).toFinset.image Fin.val)).card :=
                  Finset.card_le_card hsub'
              _ ≤ ((tr.configs[t]'ht0).toFinset.image Fin.val).card + 1 := Finset.card_insert_le _ _
              _ ≤ (tr.configs[t]'ht0).toFinset.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
              _ ≤ (tr.configs[t]'ht0).length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
              _ ≤ s + 1 := Nat.add_le_add_right hlen 1
      · simp [blackPebTrace_toPebSeq, hlt]

/-- `PebbledIn P t₁ t₂ v`: vertex `v` carries a pebble at some step `t ∈ [t₁, t₂]`. -/
def PebbledIn {G : IdxDAG} (P : PebSeq G) (t₁ t₂ v : Nat) : Prop :=
  ∃ t, t₁ ≤ t ∧ t ≤ t₂ ∧ v ∈ P.cfg t

/-- `NewlyPlacedIn P t₁ t₂ v`: vertex `v` is placed at some step `t → t + 1` with
`t₁ ≤ t < t₂` (absent at `t`, present at `t + 1`). -/
def NewlyPlacedIn {G : IdxDAG} (P : PebSeq G) (t₁ t₂ v : Nat) : Prop :=
  ∃ t, t₁ ≤ t ∧ t < t₂ ∧ v ∉ P.cfg t ∧ v ∈ P.cfg (t + 1)

/-- Monotonicity of `PebbledIn` under interval enlargement. -/
theorem PebbledIn.mono {G : IdxDAG} {P : PebSeq G} {t₁ t₂ t₁' t₂' v : Nat}
    (h : PebbledIn P t₁ t₂ v) (h1 : t₁' ≤ t₁) (h2 : t₂ ≤ t₂') : PebbledIn P t₁' t₂' v :=
  let ⟨t, ht1, ht2, hm⟩ := h
  ⟨t, le_trans h1 ht1, le_trans ht2 h2, hm⟩

/-- Monotonicity of `NewlyPlacedIn` under interval enlargement. -/
theorem NewlyPlacedIn.mono {G : IdxDAG} {P : PebSeq G} {t₁ t₂ t₁' t₂' v : Nat}
    (h : NewlyPlacedIn P t₁ t₂ v) (h1 : t₁' ≤ t₁) (h2 : t₂ ≤ t₂') :
    NewlyPlacedIn P t₁' t₂' v :=
  let ⟨t, ht1, ht2, hnot, hm⟩ := h
  ⟨t, le_trans h1 ht1, lt_of_lt_of_le ht2 h2, hnot, hm⟩

/-- If `v` is newly placed during `[t₁, t₂)` (`t₂ ≤ P.len`), every predecessor `u ∈ G.preds v`
is pebbled during `[t₁, t₂]`. -/
theorem pebbledIn_pred_of_newlyPlacedIn {G : IdxDAG} {P : PebSeq G} {t₁ t₂ u v : Nat}
    (ht₂ : t₂ ≤ P.len) (hv : NewlyPlacedIn P t₁ t₂ v) (hu : u ∈ G.preds v) :
    PebbledIn P t₁ t₂ u := by
  obtain ⟨t, ht1, ht2, hnot, hmem⟩ := hv
  exact ⟨t, ht1, le_of_lt ht2, P.preds_mem_of_newly_placed (by omega) hnot hmem u hu⟩

/-- **Path bottleneck lemma.** If `v` is reachable from `u` in `G` avoiding `P.cfg t₁` and `v`
is pebbled during `[t₁, t₂]` (`t₂ ≤ P.len`), then `u` must be newly placed during `[t₁, t₂)`. -/
theorem newlyPlacedIn_of_reachAvoiding {G : IdxDAG} {P : PebSeq G} {t₁ t₂ u v : Nat}
    (ht₂ : t₂ ≤ P.len) (hreach : ReachAvoiding G (P.cfg t₁) u v) (hv : PebbledIn P t₁ t₂ v) :
    NewlyPlacedIn P t₁ t₂ u := by
  classical
  induction hreach with
  | refl _ huS =>
      obtain ⟨t, ht1, ht2, hmem⟩ := hv
      have hex : ∃ d, t₁ + d ≤ t₂ ∧ u ∈ P.cfg (t₁ + d) :=
        ⟨t - t₁, by omega, by simpa [show t₁ + (t - t₁) = t by omega] using hmem⟩
      set d := Nat.find hex
      have hspec : t₁ + d ≤ t₂ ∧ u ∈ P.cfg (t₁ + d) := Nat.find_spec hex
      obtain ⟨hd_le, hd_mem⟩ := hspec
      have hd_pos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        rw [hd0, Nat.add_zero] at hd_mem
        exact huS hd_mem
      have hprev : u ∉ P.cfg (t₁ + (d - 1)) := by
        intro hp
        have := Nat.find_min hex (show d - 1 < d by omega)
        exact this ⟨by omega, hp⟩
      exact ⟨t₁ + (d - 1), by omega, by omega, hprev,
        by simpa [show t₁ + (d - 1) + 1 = t₁ + d by omega] using hd_mem⟩
  | @step b c _ _ hxy hwS ih =>
      obtain ⟨t, ht1, ht2, hmem⟩ := hv
      have hex : ∃ d, t₁ + d ≤ t₂ ∧ c ∈ P.cfg (t₁ + d) :=
        ⟨t - t₁, by omega, by simpa [show t₁ + (t - t₁) = t by omega] using hmem⟩
      set d := Nat.find hex
      have hspec : t₁ + d ≤ t₂ ∧ c ∈ P.cfg (t₁ + d) := Nat.find_spec hex
      obtain ⟨hd_le, hd_mem⟩ := hspec
      have hd_pos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        rw [hd0, Nat.add_zero] at hd_mem
        exact hwS hd_mem
      have hprev : c ∉ P.cfg (t₁ + (d - 1)) := by
        intro hp
        have := Nat.find_min hex (show d - 1 < d by omega)
        exact this ⟨by omega, hp⟩
      have hbmem : b ∈ P.cfg (t₁ + (d - 1)) :=
        P.preds_mem_of_newly_placed (by omega) hprev
          (by simpa [show t₁ + (d - 1) + 1 = t₁ + d by omega] using hd_mem) b hxy
      exact ih ⟨t₁ + (d - 1), by omega, by omega, hbmem⟩

/-- An edge-preserving injective embedding of an `IODAG n` into an ambient `IdxDAG`. -/
structure SubDAG {n : Nat} (H : IODAG n) (G : IdxDAG) where
  -- Vertex map from `H` into `G`.
  map : Nat → Nat
  -- Vertices of `H` map into range of `G`.
  map_lt : ∀ v, v < H.size → map v < G.size
  -- Injectivity on `H`'s vertices.
  map_inj : ∀ u v, u < H.size → v < H.size → map u = map v → u = v
  -- Edge preservation.
  map_edge : ∀ v, v < H.size → ∀ u ∈ H.preds v, map u ∈ G.preds (map v)

/-- The finite set of image vertices of a `SubDAG` embedding inside the ambient `IdxDAG`. -/
def SubDAG.verts {n : Nat} {H : IODAG n} {G : IdxDAG} (φ : SubDAG H G) : Finset Nat :=
  (Finset.range H.size).image φ.map

/-- Identity embedding of an `IODAG n` into its own `toIdxDAG`. -/
def SubDAG.id {n : Nat} (H : IODAG n) : SubDAG H H.toIdxDAG where
  map := fun v => v
  map_lt := fun _ hv => hv
  map_inj := fun _ _ _ _ h => h
  map_edge := fun _ _ _ hu => hu

/-- Composition of a `SubDAG` embedding into `K.toIdxDAG` with a `SubDAG` embedding of `K` into `G`. -/
def SubDAG.comp {n m : Nat} {H : IODAG n} {K : IODAG m} {G : IdxDAG}
    (φ : SubDAG H K.toIdxDAG) (ψ : SubDAG K G) : SubDAG H G where
  map := fun v => ψ.map (φ.map v)
  map_lt := fun v hv => ψ.map_lt _ (φ.map_lt v hv)
  map_inj := fun u v hu hv heq =>
    φ.map_inj u v hu hv (ψ.map_inj _ _ (φ.map_lt u hu) (φ.map_lt v hv) heq)
  map_edge := fun v hv u hu => ψ.map_edge _ (φ.map_lt v hv) _ (φ.map_edge v hv u hu)

/-- Image vertices of a composed embedding lie inside the outer embedding's vertices. -/
theorem SubDAG.verts_comp_subset {n m : Nat} {H : IODAG n} {K : IODAG m} {G : IdxDAG}
    (φ : SubDAG H K.toIdxDAG) (ψ : SubDAG K G) :
    (φ.comp ψ).verts ⊆ ψ.verts := by
  intro x hx
  simp only [SubDAG.verts, SubDAG.comp, Finset.mem_image, Finset.mem_range] at hx ⊢
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨φ.map v, φ.map_lt v hv, rfl⟩

/-- Pulling back a `ReachAvoiding` path across a `SubDAG` embedding. -/
theorem SubDAG.reachAvoiding {n : Nat} {H : IODAG n} {G : IdxDAG} (φ : SubDAG H G)
    (S : Finset Nat) {u v : Nat}
    (h : ReachAvoiding H.toIdxDAG
      ((Finset.range H.size).filter (fun x => φ.map x ∈ S)) u v) :
    ReachAvoiding G S (φ.map u) (φ.map v) := by
  induction h with
  | refl hu hS =>
      refine ReachAvoiding.refl (φ.map_lt _ hu) ?_
      intro hmem
      exact hS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hmem⟩)
  | step _ hw hxy hS ih =>
      refine ReachAvoiding.step ih (φ.map_lt _ hw) (φ.map_edge _ hw _ hxy) ?_
      intro hmem
      exact hS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, hmem⟩)

/-- **Superconcentrator Black-Pebbling Bottleneck Lemma.**
Let `H : IODAG n` be an `n`-superconcentrator embedded via `φ : SubDAG H G` in an ambient `IdxDAG`
`G`, and let `P : PebSeq G` be any black pebbling trace. During any interval `[t₁, t₂]`
(`t₂ ≤ P.len`), if `B : Finset (Fin n)` is a set of outputs all pebbled during `[t₁, t₂]` with
`(P.cfg t₁ ∩ φ.verts).card < B.card`, then there exists a set `A_new : Finset (Fin n)` of inputs
all newly placed during `[t₁, t₂)` such that `n ≤ A_new.card + (P.cfg t₁ ∩ φ.verts).card`. -/
theorem superconcentrator_pebbling_bottleneck {n : Nat} {H : IODAG n} {G : IdxDAG}
    (hSC : IsSuperconcentratorCut H) (φ : SubDAG H G) (P : PebSeq G)
    {t₁ t₂ : Nat} (ht₂ : t₂ ≤ P.len) (B : Finset (Fin n))
    (hB : ∀ j ∈ B, PebbledIn P t₁ t₂ (φ.map (H.out j)))
    (hlt : (P.cfg t₁ ∩ φ.verts).card < B.card) :
    ∃ A_new : Finset (Fin n),
      (∀ i ∈ A_new, NewlyPlacedIn P t₁ t₂ (φ.map (H.inp i))) ∧
      n ≤ A_new.card + (P.cfg t₁ ∩ φ.verts).card := by
  classical
  set S_pre : Finset Nat := (Finset.range H.size).filter (fun x => φ.map x ∈ P.cfg t₁)
  have hSpre_card : S_pre.card = (P.cfg t₁ ∩ φ.verts).card := by
    refine Finset.card_bij (fun x _ => φ.map x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxlt, hxS⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_inter.mpr ⟨hxS, Finset.mem_image.mpr ⟨x, hxlt, rfl⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      exact φ.map_inj x₁ x₂
        (Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1) heq
    · intro v hv
      obtain ⟨hvS, hvV⟩ := Finset.mem_inter.mp hv
      simp only [SubDAG.verts, Finset.mem_image] at hvV
      obtain ⟨x, hxlt, rfl⟩ := hvV
      exact ⟨x, Finset.mem_filter.mpr ⟨hxlt, hvS⟩, rfl⟩
  let A_new := Finset.univ.filter (fun i : Fin n => NewlyPlacedIn P t₁ t₂ (φ.map (H.inp i)))
  let A_miss := Finset.univ \ A_new
  have hsep : Separates H.toIdxDAG (A_miss.image H.inp) (B.image H.out) S_pre := by
    intro a ha b hb hreach
    simp only [Finset.mem_image] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    have hGreach := φ.reachAvoiding (P.cfg t₁) hreach
    have hnewA : NewlyPlacedIn P t₁ t₂ (φ.map (H.inp i)) :=
      newlyPlacedIn_of_reachAvoiding ht₂ hGreach (hB j hj)
    have hi_new : i ∈ A_new := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnewA⟩
    exact (Finset.mem_sdiff.mp hi).2 hi_new
  have hcut := hSC A_miss B S_pre hsep
  rw [hSpre_card] at hcut
  have hAmiss_card : A_miss.card + A_new.card = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A_new)
    simpa [A_miss] using h
  exact ⟨A_new, fun i hi => (Finset.mem_filter.mp hi).2, by omega⟩

end SuperconcentratorGraphCore

end PNP
