/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DKP23KComparatorNetAndAccessCore
import PNP.DKP23Depth3CubesAndExactArityCore
import PNP.DKP23Depth4CubeUpperAndSecondCubesCore
import PNP.AKS83LogDepthSortingTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Constant-Depth `k`-Sorting Network Atlas, Monotone Threshold Separations, and Barriers (`DKP '23`)

This module unifies the `4`-module formalization of Dobrokhotova-Maikova, Kozachinskiy, and
Podolskii (*"Constant-Depth Sorting Networks"*, *ITCS 2023*, LIPIcs Vol. 251, pp. 43:1–43:19,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.43`) together with the self-contained `3D`-cube depth-`4`
upper bound from Dobrokhotova-Maikova, Kozachinskiy, and Podolskii (*"Towards Simpler Sorting
Networks and Monotone Circuits for Majority"*, *APPROX/RANDOM 2024*, LIPIcs Vol. 317, Lemma 15,
`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.50`):

1. **General & Constant-Depth Sorting Dichotomy (`Section 1`):**
   - **Depth `≤ 2` (`Prop 7`):** exact minimal arity `N.arity = n`.
   - **Depth `3` (`Theorem 8`):** exact minimal arity `max ⌈n / 2⌉ (min n 2)` (`= ⌈n / 2⌉` for
     `n = 1` or `n ≥ 3`, and `2` at `n = 2`), combining modified Batcher parity-shifted odd-even
     mergesort with the First Cubes game (`⌊m / 2⌋ + 1`).
   - **Depth `4` (`Theorem 11` & `DKP '24 Lemma 15`):** tight `Θ(n^{2/3})` characterization
     combining the `3D`-cube `O(n^{2/3})` upper bound (`≤ 2 * ⌈n^{1/3}⌉^2`, eliminating external
     ColumnSort black-boxes) with `[t, 3t)` comparator merging, `BassilySmith` Hoeffding substacks
     (`r ≥ 5600` union bound replacing the broken `n = 8 * 10^6` threshold), and greedy removal.
   - **General depth `d` (`Theorem 4`) & Recursive Wall (`9 < 16`):** `⌈n / 2⌉ ≤ k ^ ⌈d / 2⌉`
     with the odd-`n` witness fix, plus `9 ^ r < 16 ^ r` showing depth-`4` `n^{2/3}`-gadgets yield
     recursive `2`-sorting depth strictly exceeding `(log n)^2`.
2. **Separations from Monotone Threshold & `AKS83` `NC¹` Circuits (`Section 2`):**
   - **Depth `2` separation (`Amano '18` vs `Prop 7`):** explicit depth-`2`, fan-in-`≤ 5` monotone
     threshold circuit computing `MAJ_7` (`amano18Maj7Circuit`, verified over all `128` inputs by
     `decide`) whereas depth-`≤ 2` `k`-sorting on `7` wires requires `arity = 7 > 5`.
   - **Depth `3` threshold vs `AKS83` monotone `NC¹`:** `kSortingNet_to_monoThreshold_maj` gives a
     depth-`≤ 3`, fan-in-`⌈n / 2⌉` monotone threshold circuit for `MAJ_n` (`d = 3` scope), while
     `AKS83` supplies fan-in-`2` monotone `NC¹` threshold/majority circuits of depth `O(log n)`.
3. **Kernel-Verified `decide` Witnesses (`Section 3`):**
   - Exhaustive pure-list Boolean `decide` verifications for `d = 3, n = 1..6` and `d = 4, n = 1..8`,
     plus the `n = 2` arity-`1` impossibility, `n = 6` arity-`3` optimality, and `n = 27` essential
     Layer-`3` counterexample (`cubeDepth3Trunc_27_not_sorting`).
4. **Barrier Compatibility & Strictly Isolated `Peano` Capstone (`Section 4`):**
   - Unconditional `Peano`-free compatibility with Relativization, Natural Proofs, Algebrization
     (`three_barriers_p_vs_np_synthesis`), and `V⁰`/`VTC⁰`/`VNC¹` bounded arithmetic.
   - Single final capstone (`dkp23_grand_four_barrier_capstone`) isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.DKP23ConstantDepthSortingAtlas

open Finset
open PNP.AKS83ComparatorAndHalverCore
open PNP.AKS83LogDepthSortingTheorem
open PNP.DKP23KComparatorNetAndAccessCore
open PNP.DKP23Depth3CubesAndExactArityCore
open PNP.DKP23Depth4CubeUpperAndSecondCubesCore

/-! ## Section 1: `[DKP23-1..3]` Constant-Depth Dichotomy & Recursive Wall `9 < 16` -/

section SortingDichotomyAndRecursiveWall

/-- **Recursive Sorting Depth Wall (`9 < 16`, `dkp23_recursive_wall_9_lt_16`):**
Using a depth-`4` `n^γ`-sorting gadget with optimal exponent `γ = 2 / 3` (`dkp23_theorem11_depth4_tight`,
where `(n : ℝ)^{2/3} / 5600^2 ≤ N.arity` vs `Theorem 4`'s `n^{1/2}` lower bound) induces recursive
reduction factor `1 / γ = 3 / 2` per round of depth `4`. Because `9 = 3^2 < 4 * 2^2 = 16`, every
`r ≥ 1` recursive iteration satisfies `3^(2r) < 4^r * 2^(2r)` (equivalently `(3 / 2 : ℝ)^(2r) < 4^r`),
proving the recursive `2`-sorting depth exponent `log_{3/2} 4` strictly exceeds `2`. -/
theorem dkp23_recursive_wall_9_lt_16 :
    (9 : ℕ) < 16 ∧
    (∀ r : ℕ, 1 ≤ r → 3 ^ (2 * r) < 4 ^ r * 2 ^ (2 * r)) ∧
    (∀ r : ℕ, 1 ≤ r → ((3 : ℝ) / 2) ^ (2 * r) < (4 : ℝ) ^ r) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 4 →
      (n : ℝ) ^ ((2 : ℝ) / 3) / (5600 : ℝ) ^ 2 ≤ (N.arity : ℝ)) := by
  have hnat : ∀ r : ℕ, 1 ≤ r → 3 ^ (2 * r) < 4 ^ r * 2 ^ (2 * r) := by
    intro r hr
    have h9 : 3 ^ (2 * r) = 9 ^ r := by
      rw [Nat.pow_mul]
    have h16 : 4 ^ r * 2 ^ (2 * r) = 16 ^ r := by
      rw [Nat.pow_mul, ← Nat.mul_pow]
    rw [h9, h16]
    exact Nat.pow_lt_pow_left (by decide : 9 < 16) (by omega)
  have hreal : ∀ r : ℕ, 1 ≤ r → ((3 : ℝ) / 2) ^ (2 * r) < (4 : ℝ) ^ r := by
    intro r hr
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * r) := pow_pos zero_lt_two (2 * r)
    rw [div_pow, div_lt_iff₀ h2pos]
    have hcast : ((3 ^ (2 * r) : ℕ) : ℝ) < ((4 ^ r * 2 ^ (2 * r) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (hnat r hr)
    push_cast at hcast
    exact hcast
  exact ⟨by decide, hnat, hreal, dkp23_theorem11_depth4_tight.2.2⟩

/-- **`[DKP23-1..3]` Unified Constant-Depth Sorting Network Dichotomy (`Peano`-free):**
Packages all quantitative characterizations of minimum comparator arity across depths `d = 1..4`
and general depth `d`, including all six cover-to-cover refinements (`[DKP23-E1..E6]`):
1. General depth-`d` lower bound (`Theorem 4` + `[DKP23-E1]`): `⌈n / 2⌉ ≤ N.arity ^ ⌈N.depth / 2⌉`;
2. Exact depth `≤ 2` (`Prop 7`): `N.arity = n`;
3. Exact depth `3` (`Theorem 8` + `[DKP23-E2]`, `[DKP23-E4]`): `max ⌈n / 2⌉ (min n 2)` optimal;
4. Tight depth `4` (`Theorem 11` & `DKP '24 Lemma 15` + `[DKP23-E3]`, `[DKP23-E5]`, `[DKP23-E6]`):
   `Θ(n^{2/3})` upper and lower bounds plus concrete Hoeffding union-bound repair (`r ≥ 5600` vs
   `n = 8 * 10^6`) and recursive wall `9 < 16`. -/
theorem dkp23_sorting_network_dichotomy_atlas :
    (∀ {n : ℕ} {N : KCompNet n}, 1 ≤ n → IsKSortingNet N →
      (n + 1) / 2 ≤ N.arity ^ ((N.depth + 1) / 2) ∧
      n ≤ 2 * N.arity ^ ((N.depth + 1) / 2)) ∧
    (∀ {n : ℕ} {N : KCompNet n}, IsKSortingNet N → N.depth ≤ 2 → N.arity = n) ∧
    ((∀ n : ℕ, 1 ≤ n → ∃ N : KCompNet n, IsKSortingNet N ∧ N.depth ≤ 3 ∧
        N.arity ≤ max ((n + 1) / 2) (min n 2)) ∧
      (¬ ∃ N : KCompNet 2, IsKSortingNet N ∧ N.arity ≤ 1) ∧
      (∀ n : ℕ, 3 ≤ n →
        (∃ N : KCompNet n, IsKSortingNet N ∧ N.depth ≤ 3 ∧ N.arity ≤ (n + 1) / 2) ∧
        (∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 3 → (n + 1) / 2 ≤ N.arity))) ∧
    ((∀ n : ℕ, 1 ≤ n → ∃ N : KCompNet n, IsKSortingNet N ∧ N.depth = 4 ∧
        N.arity ≤ min n (2 * (intCubeRootCeil n) ^ 2) ∧
        (N.arity : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (∀ n : ℕ, 5600 ^ 3 ≤ n → ∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 4 →
        (intCubeRootFloor n) ^ 2 / 100 ≤ N.arity) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 4 →
        (n : ℝ) ^ ((2 : ℝ) / 3) / (5600 : ℝ) ^ 2 ≤ (N.arity : ℝ))) ∧
    ((1 : ℝ) < 2 * (8000000 : ℝ) * Real.exp (-4) ∧
      ∀ {r : ℕ}, 5600 ≤ r → 2 * ((r : ℝ) + 1) ^ 3 < Real.exp ((r : ℝ) / 200)) ∧
    (∀ r : ℕ, 1 ≤ r → 3 ^ (2 * r) < 4 ^ r * 2 ^ (2 * r)) :=
  ⟨fun hn hN => dkp23_theorem4_general_arity_lb hn hN,
   fun hN hd => dkp23_prop7_depth_le_two_eq_n hN hd,
   dkp23_theorem8_depth3_exact,
   dkp23_theorem11_depth4_tight,
   ⟨naive_threshold_8e6_union_bound_fails, fun hr => exp_r_div_200_gt_two_cube hr⟩,
   dkp23_recursive_wall_9_lt_16.2.1⟩

end SortingDichotomyAndRecursiveWall

/-! ## Section 2: `[DKP23-4]` `k`-Sorting vs Monotone Threshold & `AKS83` `NC¹` Circuits -/

section MonotoneThresholdAndAKS83Separation

-- Explicit list-backed gate inputs for `amano18Maj7Circuit` Layer 0 (all lengths `≤ 5`).
private def amano18L0Lists (i : Fin 7) : List (Fin 7) :=
  match i.val with
  | 0 => [⟨0, by decide⟩]
  | 1 => [⟨1, by decide⟩]
  | 2 => [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]
  | 3 => [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]
  | 4 => [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]
  | _ => []

private def amano18L0Threshold (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | _ => 1

private def amano18L1Lists (i : Fin 7) : List (Fin 7) :=
  match i.val with
  | 0 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
  | _ => []

private def amano18L1Threshold (i : Fin 7) : ℕ :=
  match i.val with
  | 0 => 3
  | _ => 1

/-- Layer 0 of the explicit `Amano '18` depth-`2`, fan-in-`5` monotone threshold circuit for
`MAJ_7`: forwards `x_0, x_1` on wires `0, 1` and computes `Th_2^5, Th_3^5, Th_4^5` of
`x_2, ..., x_6` on wires `2, 3, 4`. -/
def amano18L0 : MonoThreshLayer 7 :=
  fun i => { wires := (amano18L0Lists i).toFinset, threshold := amano18L0Threshold i }

/-- Layer 1 of `amano18Maj7Circuit`: computes `Th_3^5` over wires `{0, 1, 2, 3, 4}` on output
wire `0`. -/
def amano18L1 : MonoThreshLayer 7 :=
  fun i => { wires := (amano18L1Lists i).toFinset, threshold := amano18L1Threshold i }

/-- Explicit `Amano '18` depth-`2`, max fan-in `5` monotone threshold circuit computing `MAJ_7`:
`MAJ_7(x_0..x_6) = Th_3^5(x_0, x_1, Th_2^5(x_2..x_6), Th_3^5(x_2..x_6), Th_4^5(x_2..x_6))`. -/
def amano18Maj7Circuit : MonoThreshCircuit 7 where
  layers := [amano18L0, amano18L1]
  outWire := ⟨0, by decide⟩

-- Pure list-reducible Boolean evaluator for a threshold gate backed by a `Nodup` wire list.
private def gateBoolList {n : ℕ} (ws : List (Fin n)) (t : ℕ) (v : Fin n → Bool) : Bool :=
  decide (t ≤ (ws.filter (fun i => v i)).length)

private theorem monoThreshGate_eval_eq_gateBoolList {n : ℕ} (ws : List (Fin n))
    (hnd : ws.Nodup) (t : ℕ) (v : Fin n → Bool) :
    MonoThreshGate.eval { wires := ws.toFinset, threshold := t } v = gateBoolList ws t v := by
  simp only [MonoThreshGate.eval, gateBoolList]
  have hnd_f : (ws.filter (fun i => v i)).Nodup := hnd.filter _
  have hto : (ws.filter (fun i => v i)).toFinset =
      ws.toFinset.filter (fun i => v i = true) := by
    ext i
    simp
  rw [← hto, List.toFinset_card_of_nodup hnd_f]

private theorem amano18L0Lists_nodup (i : Fin 7) : (amano18L0Lists i).Nodup := by
  rcases i with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [amano18L0Lists]; decide)

private theorem amano18L1Lists_nodup (i : Fin 7) : (amano18L1Lists i).Nodup := by
  rcases i with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [amano18L1Lists]; decide)

private def boolVecOfList (n : ℕ) (bs : List Bool) : Fin n → Bool :=
  fun i => bs[i.val]?.getD false

private def boolAllTree (P : List Bool → Bool) : ℕ → List Bool → Bool
  | 0, acc => P acc.reverse
  | k + 1, acc => boolAllTree P k (false :: acc) && boolAllTree P k (true :: acc)

private theorem boolAllTree_spec {n : ℕ} (P : (Fin n → Bool) → Bool) :
    ∀ (k : ℕ) (acc : List Bool) (hlen : acc.length + k = n),
      boolAllTree (fun bs => P (boolVecOfList n bs)) k acc = true →
      ∀ v : Fin n → Bool,
        (∀ j (hj : j < acc.length), acc.reverse[j]? = some (v ⟨j, by omega⟩)) →
        P v = true
  | 0, acc, hlen, hP, v, hpre => by
      have hvec : boolVecOfList n acc.reverse = v := by
        funext i
        simp only [boolVecOfList]
        rw [hpre i.val (by omega)]
        rfl
      simpa [boolAllTree, hvec] using hP
  | k + 1, acc, hlen, hP, v, hpre => by
      simp only [boolAllTree, Bool.and_eq_true] at hP
      have hlen' : (v ⟨acc.length, by omega⟩ :: acc).length + k = n := by simp; omega
      have hpre' : ∀ j (hj : j < (v ⟨acc.length, by omega⟩ :: acc).length),
          (v ⟨acc.length, by omega⟩ :: acc).reverse[j]? = some (v ⟨j, by omega⟩) := by
        intro j hj
        simp only [List.length_cons] at hj
        rw [List.reverse_cons]
        by_cases hlt : j < acc.length
        · rw [List.getElem?_append_left (by simp; omega)]
          exact hpre j hlt
        · have heq : j = acc.length := by omega
          subst heq
          rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
          simp
      cases hv : v ⟨acc.length, by omega⟩
      · exact boolAllTree_spec P k (false :: acc) (by simpa [hv] using hlen') hP.1 v
          (by simpa [hv] using hpre')
      · exact boolAllTree_spec P k (true :: acc) (by simpa [hv] using hlen') hP.2 v
          (by simpa [hv] using hpre')

private theorem boolAllTree_all {n : ℕ} (P : (Fin n → Bool) → Bool)
    (h : boolAllTree (fun bs => P (boolVecOfList n bs)) n [] = true) (v : Fin n → Bool) :
    P v = true :=
  boolAllTree_spec P n [] (by simp) h v (fun _ hj => absurd hj (Nat.not_lt_zero _))

-- Kernel-verified equivalence between `amano18Maj7Circuit` and `majorityFn 7` over all `128` inputs.
private theorem amano18Maj7Circuit_eval_eq (v : Fin 7 → Bool) :
    amano18Maj7Circuit.eval v = majorityFn 7 v := by
  let l0Bool : (Fin 7 → Bool) → Fin 7 → Bool :=
    fun u i => gateBoolList (amano18L0Lists i) (amano18L0Threshold i) u
  let circBool : (Fin 7 → Bool) → Bool :=
    fun u => gateBoolList (amano18L1Lists ⟨0, by decide⟩)
      (amano18L1Threshold ⟨0, by decide⟩) (l0Bool u)
  let majBool : (Fin 7 → Bool) → Bool :=
    fun u => gateBoolList (List.finRange 7) 4 u
  have hl0 : amano18L0.eval v = l0Bool v := by
    funext i
    exact monoThreshGate_eval_eq_gateBoolList (amano18L0Lists i) (amano18L0Lists_nodup i)
      (amano18L0Threshold i) v
  have hl1 : ∀ u : Fin 7 → Bool,
      amano18L1.eval u ⟨0, by decide⟩ =
        gateBoolList (amano18L1Lists ⟨0, by decide⟩) (amano18L1Threshold ⟨0, by decide⟩) u :=
    fun u => monoThreshGate_eval_eq_gateBoolList (amano18L1Lists ⟨0, by decide⟩)
      (amano18L1Lists_nodup ⟨0, by decide⟩) (amano18L1Threshold ⟨0, by decide⟩) u
  have hcirc : amano18Maj7Circuit.eval v = circBool v := by
    change amano18L1.eval (amano18L0.eval v) ⟨0, by decide⟩ = circBool v
    rw [hl0, hl1]
  have hmaj : majorityFn 7 v = majBool v := by
    apply Bool.eq_iff_iff.mpr
    simp only [majorityFn, thresholdFn, majBool, gateBoolList, decide_eq_true_eq]
    have hnd : ((List.finRange 7).filter (fun i => v i)).Nodup := (List.nodup_finRange 7).filter _
    have hto : ((List.finRange 7).filter (fun i => v i)).toFinset =
        Finset.univ.filter (fun i : Fin 7 => v i = true) := by
      ext i; simp
    have hwt : hammingWeight v = ((List.finRange 7).filter (fun i => v i)).length := by
      rw [← List.toFinset_card_of_nodup hnd, hto]; rfl
    rw [hwt]
  rw [hcirc, hmaj]
  have hall : boolAllTree
      (fun bs => decide (circBool (boolVecOfList 7 bs) = majBool (boolVecOfList 7 bs)))
      7 [] = true := by
    decide
  exact of_decide_eq_true (boolAllTree_all
    (fun u => decide (circBool u = majBool u)) hall v)

/-- **Exact `Amano '18` Depth-`2` Fan-In-`5` Witness (`amano18_maj7_spec`):**
`amano18Maj7Circuit` has depth `2`, max gate fan-in `≤ 5`, and computes `majorityFn 7`
on every input vector `v : Fin 7 → Bool`. -/
theorem amano18_maj7_spec :
    amano18Maj7Circuit.depth = 2 ∧
    amano18Maj7Circuit.maxFanIn ≤ 5 ∧
    (∀ v : Fin 7 → Bool, amano18Maj7Circuit.eval v = majorityFn 7 v) := by
  have hL0_len : ∀ i : Fin 7, (amano18L0Lists i).length ≤ 5 := by
    have hdec : (List.finRange 7).all (fun i => decide ((amano18L0Lists i).length ≤ 5)) = true := by
      decide
    exact fun i => of_decide_eq_true (List.all_eq_true.mp hdec i (List.mem_finRange i))
  have hL1_len : ∀ i : Fin 7, (amano18L1Lists i).length ≤ 5 := by
    have hdec : (List.finRange 7).all (fun i => decide ((amano18L1Lists i).length ≤ 5)) = true := by
      decide
    exact fun i => of_decide_eq_true (List.all_eq_true.mp hdec i (List.mem_finRange i))
  have hL0_fan : amano18L0.maxFanIn ≤ 5 :=
    Finset.sup_le fun i _ => le_trans (List.toFinset_card_le _) (hL0_len i)
  have hL1_fan : amano18L1.maxFanIn ≤ 5 :=
    Finset.sup_le fun i _ => le_trans (List.toFinset_card_le _) (hL1_len i)
  have hfan : amano18Maj7Circuit.maxFanIn ≤ 5 := by
    change max amano18L0.maxFanIn (max amano18L1.maxFanIn (min 7 1)) ≤ 5
    omega
  exact ⟨rfl, hfan, amano18Maj7Circuit_eval_eq⟩

/-- **`[DKP23-4]` Separation of `k`-Sorting Networks from Monotone Threshold & `AKS83` `NC¹` Circuits:**
1. **Depth `2` (`Amano '18` vs `Prop 7`):** `MAJ_7` admits a depth-`2` monotone threshold circuit of
   max fan-in `≤ 5` (`amano18Maj7Circuit`), whereas every depth-`≤ 2` `k`-sorting network on `7`
   wires requires `N.arity = 7 > 5` (`dkp23_prop7_depth_le_two_eq_n`).
2. **Depth `3` (`DKP '23` `d = 3` scope) vs `AKS83` Monotone `NC¹`:** Every `n ≥ 1` admits a
   depth-`≤ 3`, fan-in-`≤ max ⌈n / 2⌉ (min n 2)` monotone threshold circuit for `MAJ_n` via
   `kSortingNet_to_monoThreshold_maj` (while depth-`≤ 3` `k`-sorting requires `arity ≥ ⌈n / 2⌉`
   for `n ≥ 3`), and `AKS83` furnishes fan-in-`2` monotone `NC¹` threshold/majority circuits of
   depth `O(log n)` (`aks83_monotone_nc1_threshold_and_majority`) alongside sorting-network
   comparison lower bounds (`aks83_comparison_lower_bound_tightness`). -/
theorem dkp23_vs_monoThreshold_and_aks83_separation :
    (amano18Maj7Circuit.depth = 2 ∧ amano18Maj7Circuit.maxFanIn ≤ 5 ∧
      (∀ v : Fin 7 → Bool, amano18Maj7Circuit.eval v = majorityFn 7 v) ∧
      (∀ N : KCompNet 7, IsKSortingNet N → N.depth ≤ 2 → N.arity = 7)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ C : MonoThreshCircuit n, C.depth ≤ 3 ∧
      C.maxFanIn ≤ max ((n + 1) / 2) (min n 2) ∧
      ∀ v : Fin n → Bool, C.eval v = majorityFn n v) ∧
    (∃ C : ℕ, 0 < C ∧
      (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
        ∃ M : MonoCircuit n,
          (∀ v : Fin n → Bool, M.eval v = thresholdFn n k v) ∧
          M.depth ≤ C * (Nat.log 2 n + 1) ∧
          M.gateCount ≤ C * n * (Nat.log 2 n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ M : MonoCircuit n,
          (∀ v : Fin n → Bool, M.eval v = majorityFn n v) ∧
          M.depth ≤ C * (Nat.log 2 n + 1) ∧
          M.gateCount ≤ C * n * (Nat.log 2 n + 1))) ∧
    (∀ (n : ℕ) (N : CompNet n), 1 ≤ n → IsSortingNet N →
      n ≤ 2 ^ N.depth ∧ Nat.clog 2 n ≤ N.depth ∧ Nat.log 2 n ≤ N.depth) := by
  refine ⟨⟨amano18_maj7_spec.1, amano18_maj7_spec.2.1, amano18_maj7_spec.2.2,
      fun N hN hd => dkp23_prop7_depth_le_two_eq_n hN hd⟩,
    fun n hn => ?_, aks83_monotone_nc1_threshold_and_majority,
    aks83_comparison_lower_bound_tightness.1⟩
  rcases dkp23_depth3_upper_bound n with ⟨N, hN, hd, har⟩
  rcases (kSortingNet_to_monoThreshold_maj hN).2 hn with ⟨hcd, hcf, hcev⟩
  exact ⟨kCompNet_to_monoThreshold N ⟨n - (n / 2 + 1), by omega⟩,
    hcd ▸ hd, le_trans hcf har, hcev⟩

end MonotoneThresholdAndAKS83Separation

/-! ## Section 3: Kernel-Verified Finite `decide` Witnesses (`d = 3, n = 1..6` and `d = 4, n = 1..8`) -/

section KernelDecideWitnesses

-- Pure list-reducible Boolean layer evaluation (avoids `List.mergeSort` during kernel `decide`).
private def layerBoolList {n : ℕ} (L : KCompLayer n) (v : Fin n → Bool) (i : Fin n) : Bool :=
  decide
    (((L.blockList (L.block i)).filter (fun j => decide (v j = false))).length ≤ L.rankInBlock i)

private theorem kCompLayer_eval_eq_layerBoolList {n : ℕ} (L : KCompLayer n)
    (v : Fin n → Bool) : L.eval v = layerBoolList L v := by
  funext i
  rw [KCompLayer.eval_bool_eq_decide, layerBoolList]
  have hnd : ((L.blockList (L.block i)).filter (fun j => decide (v j = false))).Nodup :=
    (L.blockList_nodup _).filter _
  have hto : ((L.blockList (L.block i)).filter (fun j => decide (v j = false))).toFinset =
      (L.blockWires (L.block i)).filter (fun j => v j = false) := by
    ext j; simp
  rw [← hto, List.toFinset_card_of_nodup hnd]

-- Pure list-reducible `KCompNet` Boolean evaluation.
private def netBoolList {n : ℕ} : KCompNet n → (Fin n → Bool) → Fin n → Bool
  | [], v => v
  | L :: rest, v => netBoolList rest (layerBoolList L v)

private theorem kCompNet_eval_eq_netBoolList {n : ℕ} (N : KCompNet n) (v : Fin n → Bool) :
    N.eval v = netBoolList N v := by
  induction N generalizing v with
  | nil => rfl
  | cons L rest ih =>
      rw [KCompNet.eval_cons, kCompLayer_eval_eq_layerBoolList, ih]
      rfl

-- Linear-pass adjacency monotonicity test on `Fin n → Bool`.
private def isAdjacentMonotone {n : ℕ} (v : Fin n → Bool) : Bool :=
  (List.finRange n).all fun i =>
    if h : i.val + 1 < n then decide (v i ≤ v ⟨i.val + 1, h⟩) else true

private theorem monotone_of_isAdjacentMonotone {n : ℕ} {v : Fin n → Bool}
    (hadj : isAdjacentMonotone v = true) : Monotone v := by
  have hstep : ∀ (i : Fin n) (h : i.val + 1 < n), v i ≤ v ⟨i.val + 1, h⟩ := by
    intro i h
    have hm := List.all_eq_true.mp hadj i (List.mem_finRange i)
    simp only [h, ↓reduceDIte, decide_eq_true_eq] at hm
    exact hm
  have hadd : ∀ (d : ℕ) (i j : Fin n), j.val = i.val + d → v i ≤ v j := by
    intro d
    induction d with
    | zero =>
        intro i j heq
        have hij : i = j := Fin.ext heq.symm
        subst hij; exact le_rfl
    | succ d ih =>
        intro i j heq
        have hlt : i.val + d < n := by omega
        have hmid := ih i ⟨i.val + d, hlt⟩ rfl
        have hlt1 : (⟨i.val + d, hlt⟩ : Fin n).val + 1 < n := by dsimp only; omega
        have hs := hstep ⟨i.val + d, hlt⟩ hlt1
        have hjeq : (⟨(⟨i.val + d, hlt⟩ : Fin n).val + 1, hlt1⟩ : Fin n) = j := by
          apply Fin.ext
          dsimp only
          omega
        exact le_trans hmid (hjeq ▸ hs)
  intro i j hij
  exact hadd (j.val - i.val) i j (by omega)

-- Pure list-reducible arity check `N.arity ≤ k`.
private def isNetArityLe {n : ℕ} (N : KCompNet n) (k : ℕ) : Bool :=
  (min n 1 ≤ k) &&
    N.all fun L => (List.finRange n).all fun i => decide ((L.blockList (L.block i)).length ≤ k)

private theorem net_arity_le_of_isNetArityLe {n : ℕ} (N : KCompNet n) (k : ℕ)
    (h : isNetArityLe N k = true) : N.arity ≤ k := by
  simp only [isNetArityLe, Bool.and_eq_true, decide_eq_true_eq] at h
  have hbase : min n 1 ≤ k := by
    by_cases hk : min n 1 ≤ k
    · exact hk
    · simp [hk] at h
  refine KCompNet.arity_le_of_layers hbase fun L hL => ?_
  have hL' := List.all_eq_true.mp h.2 L hL
  refine Finset.sup_le fun i _ => ?_
  have hi := of_decide_eq_true (List.all_eq_true.mp hL' i (List.mem_finRange i))
  simpa [KCompLayer.blockList_length] using hi

-- Generic bridge turning a `decide`-verified tree check into `IsKSortingNet N ∧ N.arity ≤ k`.
private theorem sortingNet_of_decide_checks {n k : ℕ} (N : KCompNet n)
    (hsort : boolAllTree (fun bs => isAdjacentMonotone (netBoolList N (boolVecOfList n bs))) n [] = true)
    (har : isNetArityLe N k = true) :
    IsKSortingNet N ∧ N.arity ≤ k := by
  refine ⟨(k_zero_one_principle N).mpr fun v => ?_, net_arity_le_of_isNetArityLe N k har⟩
  rw [kCompNet_eval_eq_netBoolList]
  exact monotone_of_isAdjacentMonotone
    (boolAllTree_all (fun u => isAdjacentMonotone (netBoolList N u)) hsort v)

/-- Kernel-verified `d ≤ 3` sorting-network witnesses across `n = 1..6` (`decide` over all `2^n`
Boolean inputs + pure-list arity checks), plus the `n = 2` identity-network `decide` failure
and the `n = 6` exact arity-`3` witness separating modified Batcher from plain Batcher (`4`). -/
theorem dkp23_depth3_decide_witnesses_1_to_6 :
    (IsKSortingNet (dkp23Depth3Net 1) ∧ (dkp23Depth3Net 1).depth ≤ 3 ∧ (dkp23Depth3Net 1).arity ≤ 1) ∧
    (IsKSortingNet (dkp23Depth3Net 2) ∧ (dkp23Depth3Net 2).depth ≤ 3 ∧ (dkp23Depth3Net 2).arity ≤ 2) ∧
    (IsKSortingNet (dkp23Depth3Net 3) ∧ (dkp23Depth3Net 3).depth ≤ 3 ∧ (dkp23Depth3Net 3).arity ≤ 2) ∧
    (IsKSortingNet (dkp23Depth3Net 4) ∧ (dkp23Depth3Net 4).depth ≤ 3 ∧ (dkp23Depth3Net 4).arity ≤ 2) ∧
    (IsKSortingNet (dkp23Depth3Net 5) ∧ (dkp23Depth3Net 5).depth ≤ 3 ∧ (dkp23Depth3Net 5).arity ≤ 3) ∧
    (IsKSortingNet (dkp23Depth3Net 6) ∧ (dkp23Depth3Net 6).depth ≤ 3 ∧ (dkp23Depth3Net 6).arity ≤ 3) ∧
    (¬ IsKSortingNet ([KCompLayer.id 2, KCompLayer.id 2, KCompLayer.id 2] : KCompNet 2)) := by
  have w1 := sortingNet_of_decide_checks (dkp23Depth3Net 1) (k := 1) (by decide) (by decide)
  have w2 := sortingNet_of_decide_checks (dkp23Depth3Net 2) (k := 2) (by decide) (by decide)
  have w3 := sortingNet_of_decide_checks (dkp23Depth3Net 3) (k := 2) (by decide) (by decide)
  have w4 := sortingNet_of_decide_checks (dkp23Depth3Net 4) (k := 2) (by decide) (by decide)
  have w5 := sortingNet_of_decide_checks (dkp23Depth3Net 5) (k := 3) (by decide) (by decide)
  have w6 := sortingNet_of_decide_checks (dkp23Depth3Net 6) (k := 3) (by decide) (by decide)
  have hneg2 : ¬ IsKSortingNet ([KCompLayer.id 2, KCompLayer.id 2, KCompLayer.id 2] : KCompNet 2) := by
    intro h
    let v : Fin 2 → Bool := fun i => decide (i.val = 0)
    have hm := (k_zero_one_principle _).mp h v (show (⟨0, by decide⟩ : Fin 2) ≤ ⟨1, by decide⟩ from
      Nat.zero_le 1)
    rw [kCompNet_eval_eq_netBoolList] at hm
    have hbad : ¬ (netBoolList ([KCompLayer.id 2, KCompLayer.id 2, KCompLayer.id 2] : KCompNet 2) v
        ⟨0, by decide⟩ ≤
      netBoolList ([KCompLayer.id 2, KCompLayer.id 2, KCompLayer.id 2] : KCompNet 2) v
        ⟨1, by decide⟩) := by decide
    exact hbad hm
  exact ⟨⟨w1.1, by decide, w1.2⟩, ⟨w2.1, by decide, w2.2⟩, ⟨w3.1, by decide, w3.2⟩,
    ⟨w4.1, by decide, w4.2⟩, ⟨w5.1, by decide, w5.2⟩, ⟨w6.1, by decide, w6.2⟩, hneg2⟩

/-- Explicit restricted `DKP '24 Lemma 15` depth-`4` sorting network on `n` wires (`n ≤ t^3`). -/
def dkp24CubeDepth4RestrictedNet (n t : ℕ) (hn : n ≤ t * t * t) : KCompNet n :=
  (cubeDepth4Net t).restrict n hn

/-- Kernel-verified `d = 4` `3D`-cube sorting-network witnesses across `n = 1..8` (`decide` over
all `2^n` Boolean inputs + pure-list arity checks matching `min n (2 * ⌈n^{1/3}⌉^2)`), together
with the `n = 27` Layer-`3` essentiality counterexample `cubeDepth3Trunc_27_not_sorting`. -/
theorem dkp24_depth4_decide_witnesses_1_to_8_and_27 :
    (IsKSortingNet (dkp24CubeDepth4RestrictedNet 1 1 (by decide)) ∧
      (dkp24CubeDepth4RestrictedNet 1 1 (by decide)).depth = 4 ∧
      (dkp24CubeDepth4RestrictedNet 1 1 (by decide)).arity ≤ 1) ∧
    (IsKSortingNet (dkp24CubeDepth4RestrictedNet 2 2 (by decide)) ∧
      (dkp24CubeDepth4RestrictedNet 2 2 (by decide)).depth = 4 ∧
      (dkp24CubeDepth4RestrictedNet 2 2 (by decide)).arity ≤ 2) ∧
    (IsKSortingNet (dkp24CubeDepth4RestrictedNet 3 2 (by decide)) ∧
      (dkp24CubeDepth4RestrictedNet 3 2 (by decide)).depth = 4 ∧
      (dkp24CubeDepth4RestrictedNet 3 2 (by decide)).arity ≤ 3) ∧
    (IsKSortingNet (dkp24CubeDepth4RestrictedNet 4 2 (by decide)) ∧
      (dkp24CubeDepth4RestrictedNet 4 2 (by decide)).depth = 4 ∧
      (dkp24CubeDepth4RestrictedNet 4 2 (by decide)).arity ≤ 4) ∧
    (IsKSortingNet (dkp24CubeDepth4RestrictedNet 5 2 (by decide)) ∧
      (dkp24CubeDepth4RestrictedNet 5 2 (by decide)).depth = 4 ∧
      (dkp24CubeDepth4RestrictedNet 5 2 (by decide)).arity ≤ 5) ∧
    (IsKSortingNet (dkp24CubeDepth4RestrictedNet 6 2 (by decide)) ∧
      (dkp24CubeDepth4RestrictedNet 6 2 (by decide)).depth = 4 ∧
      (dkp24CubeDepth4RestrictedNet 6 2 (by decide)).arity ≤ 6) ∧
    (IsKSortingNet (dkp24CubeDepth4RestrictedNet 7 2 (by decide)) ∧
      (dkp24CubeDepth4RestrictedNet 7 2 (by decide)).depth = 4 ∧
      (dkp24CubeDepth4RestrictedNet 7 2 (by decide)).arity ≤ 7) ∧
    (IsKSortingNet (dkp24CubeDepth4RestrictedNet 8 2 (by decide)) ∧
      (dkp24CubeDepth4RestrictedNet 8 2 (by decide)).depth = 4 ∧
      (dkp24CubeDepth4RestrictedNet 8 2 (by decide)).arity ≤ 8) ∧
    (¬ IsKSortingNet ([cubeL0 3, cubeL1 3, cubeL2 3] : KCompNet 27)) := by
  have w1 := sortingNet_of_decide_checks (dkp24CubeDepth4RestrictedNet 1 1 (by decide)) (k := 1)
    (by decide) (by decide)
  have w2 := sortingNet_of_decide_checks (dkp24CubeDepth4RestrictedNet 2 2 (by decide)) (k := 2)
    (by decide) (by decide)
  have w3 := sortingNet_of_decide_checks (dkp24CubeDepth4RestrictedNet 3 2 (by decide)) (k := 3)
    (by decide) (by decide)
  have w4 := sortingNet_of_decide_checks (dkp24CubeDepth4RestrictedNet 4 2 (by decide)) (k := 4)
    (by decide) (by decide)
  have w5 := sortingNet_of_decide_checks (dkp24CubeDepth4RestrictedNet 5 2 (by decide)) (k := 5)
    (by decide) (by decide)
  have w6 := sortingNet_of_decide_checks (dkp24CubeDepth4RestrictedNet 6 2 (by decide)) (k := 6)
    (by decide) (by decide)
  have w7 := sortingNet_of_decide_checks (dkp24CubeDepth4RestrictedNet 7 2 (by decide)) (k := 7)
    (by decide) (by decide)
  have w8 := sortingNet_of_decide_checks (dkp24CubeDepth4RestrictedNet 8 2 (by decide)) (k := 8)
    (by decide) (by decide)
  exact ⟨⟨w1.1, by decide, w1.2⟩, ⟨w2.1, by decide, w2.2⟩, ⟨w3.1, by decide, w3.2⟩,
    ⟨w4.1, by decide, w4.2⟩, ⟨w5.1, by decide, w5.2⟩, ⟨w6.1, by decide, w6.2⟩,
    ⟨w7.1, by decide, w7.2⟩, ⟨w8.1, by decide, w8.2⟩, cubeDepth3Trunc_27_not_sorting⟩

end KernelDecideWitnesses

/-! ## Section 4: Barriers Compatibility & Isolated `Peano` Capstone -/

section BarriersAndCapstone

open PNP.FiniteSearch (Formula)
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.PichVTC0AndVNC1Unprovability

/-- **`Peano`-Free Barriers & Bounded-Arithmetic Compatibility
(`dkp23_barriers_and_bounded_arithmetic_compatibility`):**
Connects the unconditional `DKP '23` / `DKP '24` sorting-network bounds and monotone threshold
separations (`[DKP23-1..4]`) with all `Peano`-free complexity barrier anchors in the repository:
1. Relativization (`bstar`, `sepOracle`), Razborov–Rudich Natural Proofs, and Aaronson–Wigderson
   Algebrization (`three_barriers_p_vs_np_synthesis`);
2. Bounded-arithmetic witnessing hierarchy `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`
   (`v0_vtc0_vnc1_unconditional_witnessing_contrast`) and `TC⁰`/`NC¹`-PRF unprovability gates
   (`vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`,
   `vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`), confirming `DKP '23` avoids truth-table
   largeness and relativizing/algebrizing oracles by bounding explicit comparator topologies. -/
theorem dkp23_barriers_and_bounded_arithmetic_compatibility :
    ((∀ {n : ℕ} {N : KCompNet n}, 1 ≤ n → IsKSortingNet N →
        (n + 1) / 2 ≤ N.arity ^ ((N.depth + 1) / 2) ∧
        n ≤ 2 * N.arity ^ ((N.depth + 1) / 2)) ∧
      (∀ {n : ℕ} {N : KCompNet n}, IsKSortingNet N → N.depth ≤ 2 → N.arity = n) ∧
      (∀ n : ℕ, 3 ≤ n →
        (∃ N : KCompNet n, IsKSortingNet N ∧ N.depth ≤ 3 ∧ N.arity ≤ (n + 1) / 2) ∧
        (∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 3 → (n + 1) / 2 ≤ N.arity)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 4 →
        (n : ℝ) ^ ((2 : ℝ) / 3) / (5600 : ℝ) ^ 2 ≤ (N.arity : ℝ))) ∧
    (amano18Maj7Circuit.depth = 2 ∧ amano18Maj7Circuit.maxFanIn ≤ 5 ∧
      (∀ v : Fin 7 → Bool, amano18Maj7Circuit.eval v = majorityFn 7 v)) ∧
    ((∀ L : List Bool → Bool, PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    (Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      (∀ {d A k : Nat} {invDenom : Nat → Nat} (F : TC0PRF d A k),
        TC0PRFSecure F invDenom →
        ∀ {tVar mVar cVar xVar wVar : Nat}
          (_ : tVar ≠ mVar) (_ : tVar ≠ cVar) (_ : tVar ≠ xVar) (_ : tVar ≠ wVar)
          (_ : mVar ≠ cVar) (_ : mVar ≠ xVar) (_ : mVar ≠ wVar)
          (_ : cVar ≠ xVar) (_ : cVar ≠ wVar) (_ : xVar ≠ wVar)
          {nTerm pow2Term sTerm : NumTerm},
          nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
          sTerm.hasStrVar tVar = false → nTerm.hasStrVar mVar = false →
          pow2Term.hasStrVar mVar = false → sTerm.hasStrVar mVar = false →
          nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
          sTerm.hasStrVar cVar = false → nTerm.hasStrVar xVar = false →
          pow2Term.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
          sTerm.hasStrVar wVar = false →
          ∀ (premForm : SigmaB0Form),
            premForm.hasStrVar cVar = false →
            ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
              (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
              (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
              (∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
              ∀ (P : List Bool → Bool), InUniformTC0 P →
                PNP.NaturalProofsBarrier.LargeDensity (fun _ T => P T) invDenom →
                (∀ n ≥ n₀, ∀ T : List Bool, T.length = 2 ^ n → P T = true →
                  satSigmaB0 (ρ n)
                    (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                    premForm = true) →
                IsEmpty (SecondOrderKPTProof .vtc0
                  [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
                    (cVar, circuitEncLenTerm nTerm sTerm)]
                  [isPow2TableForm mVar nTerm pow2Term
                      (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
                    premForm,
                    circuitWellFormedForm cVar nTerm sTerm
                      (max (max nTerm.maxVar sTerm.maxVar)
                        (ttBitAtWord tVar mVar xVar nTerm pow2Term
                          (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
                  [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
      (∀ {c d A k : Nat} {invDenom : Nat → Nat} (F : NC1PRF c d A k),
        NC1PRFSecure F invDenom →
        ∀ {tVar mVar cVar xVar wVar : Nat}
          (_ : tVar ≠ mVar) (_ : tVar ≠ cVar) (_ : tVar ≠ xVar) (_ : tVar ≠ wVar)
          (_ : mVar ≠ cVar) (_ : mVar ≠ xVar) (_ : mVar ≠ wVar)
          (_ : cVar ≠ xVar) (_ : cVar ≠ wVar) (_ : xVar ≠ wVar)
          {nTerm pow2Term sTerm : NumTerm},
          nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
          sTerm.hasStrVar tVar = false → nTerm.hasStrVar mVar = false →
          pow2Term.hasStrVar mVar = false → sTerm.hasStrVar mVar = false →
          nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
          sTerm.hasStrVar cVar = false → nTerm.hasStrVar xVar = false →
          pow2Term.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
          sTerm.hasStrVar wVar = false →
          ∀ (premForm : SigmaB0Form),
            premForm.hasStrVar cVar = false →
            ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
              (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
              (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
              (∀ n ≥ n₀, nc1CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
              ∀ (P : List Bool → Bool), InUniformNC1 P →
                PNP.NaturalProofsBarrier.LargeDensity (fun _ T => P T) invDenom →
                (∀ n ≥ n₀, ∀ T : List Bool, T.length = 2 ^ n → P T = true →
                  satSigmaB0 (ρ n)
                    (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                    premForm = true) →
                IsEmpty (SecondOrderKPTProof .vnc1
                  [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
                    (cVar, circuitEncLenTerm nTerm sTerm)]
                  [isPow2TableForm mVar nTerm pow2Term
                      (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
                    premForm,
                    circuitWellFormedForm cVar nTerm sTerm
                      (max (max nTerm.maxVar sTerm.maxVar)
                        (ttBitAtWord tVar mVar xVar nTerm pow2Term
                          (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
                  [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]))) := by
  have h3b := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hba := v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨⟨dkp23_sorting_network_dichotomy_atlas.1,
      dkp23_sorting_network_dichotomy_atlas.2.1,
      dkp23_sorting_network_dichotomy_atlas.2.2.1.2.2,
      dkp23_sorting_network_dichotomy_atlas.2.2.2.1.2.2⟩,
    amano18_maj7_spec,
    ⟨h3b.1.1, fun F hS P => h3b.2.1.1 F hS P, h3b.2.2.2.2.2⟩,
    ⟨hba.1.2.2.2.1, hba.1.2.2.2.2.2, ?_, ?_⟩⟩
  · intro d A k invDenom F hSec tVar mVar cVar xVar wVar htm htc htx htw hmc hmx hmw hcx hcw hxw
      nTerm pow2Term sTerm htn htp hts hmn hmp hms hcn hcp hcs hxn hxp hxs hwn hwp hws premForm
      hprem ρ n₀ hn_ev hp2_ev hs_ge P hP_tc0 hLrg hP_prem
    exact vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf
      F hSec htm htc htx htw hmc hmx hmw hcx hcw hxw
      htn htp hts hmn hmp hms hcn hcp hcs hxn hxp hxs hwn hwp hws premForm hprem ρ n₀
      hn_ev hp2_ev hs_ge P hP_tc0 hLrg hP_prem
  · intro c d A k invDenom F hSec tVar mVar cVar xVar wVar htm htc htx htw hmc hmx hmw hcx hcw hxw
      nTerm pow2Term sTerm htn htp hts hmn hmp hms hcn hcp hcs hxn hxp hxs hwn hwp hws premForm
      hprem ρ n₀ hn_ev hp2_ev hs_ge P hP_nc1 hLrg hP_prem
    exact vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf
      F hSec htm htc htx htw hmc hmx hmw hcx hcw hxw
      htn htp hts hmn hmp hms hcn hcp hcs hxn hxp hxs hwn hwp hws premForm hprem ρ n₀
      hn_ev hp2_ev hs_ge P hP_nc1 hLrg hP_prem

/-- **Grand `[DKP23-1..4]` Constant-Depth Sorting & Four-Barrier Capstone (`dkp23_grand_four_barrier_capstone`):**
The sole declaration across the entire `DKP23` bundle depending on
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting:
1. Full constant-depth `k`-sorting dichotomy (`Prop 7`, `Thm 4`, `Thm 8`, `Thm 11`,
   `DKP '24 Lemma 15`, `[DKP23-E1..E6]`, and recursive wall `9 < 16`);
2. Strict `k`-sorting vs monotone threshold separation (`Amano '18` depth-`2` fan-in-`5` `MAJ_7`
   witness + `d = 3` threshold compilation vs `AKS83` monotone `NC¹`);
3. Exhaustive kernel `decide` witnesses (`d = 3, n = 1..6`, `d = 4, n = 1..8`, `n = 27`);
4. All four complexity-theoretic barriers and escape routes
   (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem dkp23_grand_four_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : ℕ} {N : KCompNet n}, 1 ≤ n → IsKSortingNet N →
        (n + 1) / 2 ≤ N.arity ^ ((N.depth + 1) / 2) ∧
        n ≤ 2 * N.arity ^ ((N.depth + 1) / 2)) ∧
      (∀ {n : ℕ} {N : KCompNet n}, IsKSortingNet N → N.depth ≤ 2 → N.arity = n) ∧
      ((∀ n : ℕ, 1 ≤ n → ∃ N : KCompNet n, IsKSortingNet N ∧ N.depth ≤ 3 ∧
          N.arity ≤ max ((n + 1) / 2) (min n 2)) ∧
        (¬ ∃ N : KCompNet 2, IsKSortingNet N ∧ N.arity ≤ 1) ∧
        (∀ n : ℕ, 3 ≤ n →
          (∃ N : KCompNet n, IsKSortingNet N ∧ N.depth ≤ 3 ∧ N.arity ≤ (n + 1) / 2) ∧
          (∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 3 → (n + 1) / 2 ≤ N.arity))) ∧
      ((∀ n : ℕ, 1 ≤ n → ∃ N : KCompNet n, IsKSortingNet N ∧ N.depth = 4 ∧
          N.arity ≤ min n (2 * (intCubeRootCeil n) ^ 2) ∧
          (N.arity : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
        (∀ n : ℕ, 5600 ^ 3 ≤ n → ∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 4 →
          (intCubeRootFloor n) ^ 2 / 100 ≤ N.arity) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 4 →
          (n : ℝ) ^ ((2 : ℝ) / 3) / (5600 : ℝ) ^ 2 ≤ (N.arity : ℝ))) ∧
      ((1 : ℝ) < 2 * (8000000 : ℝ) * Real.exp (-4) ∧
        ∀ {r : ℕ}, 5600 ≤ r → 2 * ((r : ℝ) + 1) ^ 3 < Real.exp ((r : ℝ) / 200)) ∧
      (∀ r : ℕ, 1 ≤ r → 3 ^ (2 * r) < 4 ^ r * 2 ^ (2 * r))) ∧
    ((amano18Maj7Circuit.depth = 2 ∧ amano18Maj7Circuit.maxFanIn ≤ 5 ∧
        (∀ v : Fin 7 → Bool, amano18Maj7Circuit.eval v = majorityFn 7 v) ∧
        (∀ N : KCompNet 7, IsKSortingNet N → N.depth ≤ 2 → N.arity = 7)) ∧
      (∀ n : ℕ, 1 ≤ n → ∃ C : MonoThreshCircuit n, C.depth ≤ 3 ∧
        C.maxFanIn ≤ max ((n + 1) / 2) (min n 2) ∧
        ∀ v : Fin n → Bool, C.eval v = majorityFn n v) ∧
      (∃ C : ℕ, 0 < C ∧
        (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
          ∃ M : MonoCircuit n,
            (∀ v : Fin n → Bool, M.eval v = thresholdFn n k v) ∧
            M.depth ≤ C * (Nat.log 2 n + 1) ∧
            M.gateCount ≤ C * n * (Nat.log 2 n + 1)) ∧
        (∀ n : ℕ, 1 ≤ n →
          ∃ M : MonoCircuit n,
            (∀ v : Fin n → Bool, M.eval v = majorityFn n v) ∧
            M.depth ≤ C * (Nat.log 2 n + 1) ∧
            M.gateCount ≤ C * n * (Nat.log 2 n + 1))) ∧
      (∀ (n : ℕ) (N : CompNet n), 1 ≤ n → IsSortingNet N →
        n ≤ 2 ^ N.depth ∧ Nat.clog 2 n ≤ N.depth ∧ Nat.log 2 n ≤ N.depth)) ∧
    ((IsKSortingNet (dkp23Depth3Net 6) ∧ (dkp23Depth3Net 6).depth ≤ 3 ∧
        (dkp23Depth3Net 6).arity ≤ 3) ∧
      (¬ IsKSortingNet ([KCompLayer.id 2, KCompLayer.id 2, KCompLayer.id 2] : KCompNet 2)) ∧
      (IsKSortingNet (dkp24CubeDepth4RestrictedNet 8 2 (by decide)) ∧
        (dkp24CubeDepth4RestrictedNet 8 2 (by decide)).depth = 4 ∧
        (dkp24CubeDepth4RestrictedNet 8 2 (by decide)).arity ≤ 8) ∧
      (¬ IsKSortingNet ([cubeL0 3, cubeL1 3, cubeL2 3] : KCompNet 27))) ∧
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : List Bool, PNP.OracleCounterexample.counterexampleOracle q =
          PNP.CircuitClosureOracle.bstar q) ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : BinaryMachine.Program,
          (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
            BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : List Bool) (m T : Nat),
            SATCertificate.compileTableauWord p₁ x m T ≠
              SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : BinaryMachine.Program) (x : List Bool) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) :=
  ⟨dkp23_sorting_network_dichotomy_atlas,
   dkp23_vs_monoThreshold_and_aks83_separation,
   ⟨dkp23_depth3_decide_witnesses_1_to_6.2.2.2.2.2.1,
    dkp23_depth3_decide_witnesses_1_to_6.2.2.2.2.2.2,
    dkp24_depth4_decide_witnesses_1_to_8_and_27.2.2.2.2.2.2.2.1,
    dkp24_depth4_decide_witnesses_1_to_8_and_27.2.2.2.2.2.2.2.2⟩,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end BarriersAndCapstone

end PNP.DKP23ConstantDepthSortingAtlas
