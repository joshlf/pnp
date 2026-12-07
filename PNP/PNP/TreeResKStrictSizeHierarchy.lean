/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DynamicalSatisfiabilityResKSpace
import PNP.ResKSwitchingAndSeparations

/-!
# `Tree-Res(k)` Size Separations: `Tree-Res(k) ⊊_p Res(k)`, `DAGRes ⋠_p Tree-Res(k)`, and Friends

Following Juan Luis Esteban, Nicola Galesi, and Jochen Messner, *On the complexity of resolution
with bounded conjunctions*, *Theoretical Computer Science* 321(2–3):347–370 (2004),
`doi:10.1016/j.tcs.2004.04.004`, this module derives size separations for tree-like `k`-DNF
Resolution from the space lower bounds of `DynamicalSatisfiabilityResKSpace` and the Strahler
scheduling of `TreeResKAndSpaceCore`.

## Main Results

1. **`DAGRes` is not `p`-simulated by `Tree-Res(k)` (`dagRes_not_p_simulated_by_treeResK`):** the
   linear ordering principle `gtCNF n` has `DAGRes` refutations of size `≤ 3 n ^ 3 + n`, while every
   `Tree-Res(k)` refutation of `gtCNF (2 k m + 2)` has `≥ 2 ^ m` leaves. This holds for every `k`.
2. **`Tree-Res(k) ⊊_p Res(k)` (`treeResK_strictly_p_dominated_by_dagResK`)** for every `k ≥ 1`.
3. **`Tree-Res(k)` does not `p`-simulate `Res(k + 1)` (`treeResK_not_p_simulates_resK_succ`)**, via
   the existing strict `Res(k)` hierarchy of `ResKSwitchingAndSeparations`.
4. **`Tree-Res(k) ⊊_p AC⁰`-Frege, `TC⁰`-Frege, Frege** (`treeResK_strictly_p_dominated_by_*`).
5. **Lower-bound transfer to `PHP_n`** (`treeResK_php_superpoly_lower_bound`).

## Scope

This module does **not** prove the strict tree-like hierarchy `Tree-Res(k) ⊊_p Tree-Res(k + 1)`
of Esteban, Galesi, and Messner, nor a separation in which `Tree-Res(2)` beats `DAGRes`; only the
`p`-simulation `Tree-Res(k) ≤_p Tree-Res(k + 1)` (`treeResK_p_simulates_in_succ`) is available.
The `GT_n` bound `2 ^ m` with `n = 2 k m + 2` is exponential in `n / k`, that is
`2 ^ Ω(√N / k)` in the number `N = n ^ 2` of variables.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TreeResKStrictSizeHierarchy

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC0FregePHPLowerBound
open PNP.BussFregePHP
open PNP.TC0Frege
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingAndSeparations
open PNP.TreeResKAndSpaceCore
open PNP.DynamicalSatisfiabilityResKSpace

/-! ## Section 1: Size Facts About `GT_n` -/

/-- `gtCNF n` has a `DAGRes` refutation of size at most `3 n ^ 3 + n` (`n ≥ 1`). -/
theorem gtCNF_dagRes_poly (n : Nat) (hn : 1 ≤ n) :
    ∃ δ : DAGResProof (gtCNF n), δ.size ≤ 3 * n ^ 3 + n := by
  obtain ⟨π, hsz⟩ := gtCNF_regularRes_poly_refutation n hn
  exact ⟨regularRes_to_dagRes π, by rw [regularRes_to_dagRes_size]; exact hsz⟩

/-- The symbol size of `gtCNF n` is at most `6 n ^ 4` (`n ≥ 2`). -/
theorem gtCNF_cnfSize_le (n : Nat) (hn : 2 ≤ n) : cnfSize (gtCNF n) ≤ 6 * n ^ 4 := by
  have hfm : ∀ {α β : Type} (l : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
    intro α β l f B hf
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have ha := hf a List.mem_cons_self
        have ht := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
        nlinarith
  have hasym_len : (gtAsymClauses n).length ≤ n * n := by
    have h1 := hfm (List.finRange n)
      (fun i => ((List.finRange n).filter (fun j => decide (j ≠ i))).map fun j => gtAsymClause n i j)
      n (fun i _ => by
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans_eq (List.length_finRange))
    simpa [gtAsymClauses, List.length_finRange] using h1
  have htrans_len : (gtTransClauses n).length ≤ n * (n * n) := by
    have h1 := hfm (List.finRange n)
      (fun i => ((List.finRange n).filter (fun j => decide (j ≠ i))).flatMap fun j =>
        ((List.finRange n).filter (fun k => decide (k ≠ i) && decide (k ≠ j))).map fun k =>
          gtTransClause n i j k)
      (n * n) (fun i _ => by
        have h2 := hfm ((List.finRange n).filter (fun j => decide (j ≠ i)))
          (fun j => ((List.finRange n).filter (fun k => decide (k ≠ i) && decide (k ≠ j))).map
            fun k => gtTransClause n i j k)
          n (fun j _ => by
            rw [List.length_map]
            exact (List.length_filter_le _ _).trans_eq (List.length_finRange))
        have h3 : ((List.finRange n).filter (fun j => decide (j ≠ i))).length ≤ n :=
          (List.length_filter_le _ _).trans_eq (List.length_finRange)
        nlinarith)
    simpa [gtTransClauses, List.length_finRange] using h1
  have hnomax_len : (gtNoMaxClauses n).length = n := by simp [gtNoMaxClauses]
  have hlen : (gtCNF n).length ≤ 3 * n ^ 3 := by
    have hnn : n * n ≤ n ^ 3 := by
      have hpos : 0 < n := by omega
      calc n * n = n ^ 2 * 1 := by ring
        _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ (by omega)
        _ = n ^ 3 := by ring
    have hn1 : n ≤ n ^ 3 := by nlinarith
    have hnnn : n * (n * n) = n ^ 3 := by ring
    dsimp only [gtCNF]
    simp only [List.length_append]
    omega
  have hwid : ∀ c ∈ gtCNF n, c.length + 1 ≤ n + 2 := by
    intro c hc
    dsimp only [gtCNF] at hc
    rcases List.mem_append.mp hc with ha | hb
    · rcases List.mem_append.mp ha with ha1 | ha2
      · simp only [gtAsymClauses, List.mem_flatMap, List.mem_map] at ha1
        rcases ha1 with ⟨i, _, j, _, rfl⟩
        simp only [gtAsymClause, List.length_cons, List.length_nil]
        omega
      · simp only [gtTransClauses, List.mem_flatMap, List.mem_map] at ha2
        rcases ha2 with ⟨i, _, j, _, k, _, rfl⟩
        simp only [gtTransClause, List.length_cons, List.length_nil]
        omega
    · simp only [gtNoMaxClauses, List.mem_map] at hb
      rcases hb with ⟨i, _, rfl⟩
      have hfl : (gtNoMaxClause n i).length ≤ n := by
        dsimp only [gtNoMaxClause]
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans_eq (List.length_finRange)
      omega
  have hsz := cnfSize_le (n + 2) (gtCNF n) hwid
  have hmul : (gtCNF n).length * (n + 2) ≤ (3 * n ^ 3) * (2 * n) :=
    Nat.mul_le_mul hlen (by omega)
  have h6 : (3 * n ^ 3) * (2 * n) = 6 * n ^ 4 := by ring
  omega

/-! ## Section 2: `DAGRes` Is Not `p`-Simulated by `Tree-Res(k)` -/

/-- Arithmetic core: the `GT_n` cost `Z` (proof size, formula size, number of variables, `+ 2`)
satisfies `Z ≤ 11 n ^ 4` for `n ≥ 2`. -/
theorem gt_cost_le (n s : Nat) (hn : 2 ≤ n) (hs : s ≤ 3 * n ^ 3 + n) :
    s + cnfSize (gtCNF n) + n * n + 2 ≤ 11 * n ^ 4 := by
  have hc := gtCNF_cnfSize_le n hn
  have h1 : 3 * n ^ 3 ≤ 2 * n ^ 4 := by nlinarith
  have h2 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (Nat.pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : n * n ≤ n ^ 4 := by
    calc n * n = n ^ 2 := (Nat.pow_two n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ≤ n ^ 4 := by omega
  omega

/-- **`DAGRes ⋠_p Tree-Res(k)`:** for every `k`, tree-like `k`-DNF Resolution does not
`p`-simulate general DAG Resolution (witnessed by `gtCNF (2 k m + 2)`). -/
theorem dagRes_not_p_simulated_by_treeResK (k : Nat) :
    ¬ PSimulates (treeResKSystem k) dagResSystem := by
  rintro ⟨c, e, hsim⟩
  let C := c * 11 ^ e * (2 * k + 2) ^ (4 * e)
  obtain ⟨m, _, hlt⟩ := exp_dominates_poly (4 * e) C
  let n := 2 * k * m + 2
  have hn2 : 2 ≤ n := by omega
  obtain ⟨δ, hδ⟩ := gtCNF_dagRes_poly n (by omega)
  obtain ⟨π, hπ⟩ := hsim δ
  have hπ' : π.size ≤ c * (δ.size + cnfSize (gtCNF n) + n * n + 2) ^ e := hπ
  have hlb := gtCNF_treeResK_size_lb k m π
  have hcost := gt_cost_le n δ.size hn2 hδ
  have hn_le : n ≤ (2 * k + 2) * (m + 2) := by
    show 2 * k * m + 2 ≤ (2 * k + 2) * (m + 2)
    nlinarith
  have hpow : (δ.size + cnfSize (gtCNF n) + n * n + 2) ^ e ≤
      11 ^ e * (2 * k + 2) ^ (4 * e) * (m + 2) ^ (4 * e) := by
    calc (δ.size + cnfSize (gtCNF n) + n * n + 2) ^ e ≤ (11 * n ^ 4) ^ e :=
          Nat.pow_le_pow_left hcost e
      _ = 11 ^ e * n ^ (4 * e) := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ 11 ^ e * ((2 * k + 2) * (m + 2)) ^ (4 * e) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le _)
      _ = 11 ^ e * (2 * k + 2) ^ (4 * e) * (m + 2) ^ (4 * e) := by
          rw [Nat.mul_pow, Nat.mul_assoc]
  have hfin : 2 ^ m ≤ C * (m + 2) ^ (4 * e) := by
    calc 2 ^ m ≤ π.size := hlb
      _ ≤ c * (δ.size + cnfSize (gtCNF n) + n * n + 2) ^ e := hπ'
      _ ≤ c * (11 ^ e * (2 * k + 2) ^ (4 * e) * (m + 2) ^ (4 * e)) := Nat.mul_le_mul_left c hpow
      _ = C * (m + 2) ^ (4 * e) := by simp only [C, Nat.mul_assoc]
  omega

/-- `Res(k)` (`k ≥ 1`) `p`-simulates general DAG Resolution. -/
theorem resK_p_simulates_dagRes {k : Nat} (hk : 1 ≤ k) : PSimulates (resKSystem k) dagResSystem :=
  PSimulates.trans (resK_p_simulates_le hk) res1_p_simulates_dagRes

/-- **`Tree-Res(k) ⊊_p Res(k)`** for every `k ≥ 1`: `Res(k)` `p`-simulates `Tree-Res(k)` (with no
size overhead) but not conversely. -/
theorem treeResK_strictly_p_dominated_by_dagResK (k : Nat) (hk : 1 ≤ k) :
    PSimulates (resKSystem k) (treeResKSystem k) ∧
    ¬ PSimulates (treeResKSystem k) (resKSystem k) :=
  ⟨resK_p_simulates_treeResK k, fun h =>
    dagRes_not_p_simulated_by_treeResK k (PSimulates.trans h (resK_p_simulates_dagRes hk))⟩

/-- **`Tree-Res(k)` does not `p`-simulate `Res(k + 1)`** (for every `k`). -/
theorem treeResK_not_p_simulates_resK_succ (k : Nat) :
    ¬ PSimulates (treeResKSystem k) (resKSystem (k + 1)) := fun h =>
  resK_not_p_simulates_succ k (PSimulates.trans (resK_p_simulates_treeResK k) h)

/-- **Tree-like Resolution is strictly dominated by DAG Resolution, viewed through `Tree-Res(1)`:**
`Tree-Res(1)` `p`-simulates tree-like Resolution (and conversely, `treeResK1_p_equiv_treeRes`) and
does not `p`-simulate `DAGRes`. -/
theorem treeResK1_sandwich :
    PSimulates (treeResKSystem 1) BussFregePHP.treeResSystem ∧ ¬ PSimulates (treeResKSystem 1) dagResSystem :=
  ⟨treeResK1_p_simulates_treeRes, dagRes_not_p_simulated_by_treeResK 1⟩

/-! ## Section 3: Strict Domination by Bounded-Depth and Unrestricted Frege -/

/-- **`Tree-Res(k) ⊊_p AC⁰`-Frege** for `k ≥ 1` and depth `d ≥ 1`. -/
theorem treeResK_strictly_p_dominated_by_ac0Frege (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    PSimulates (ac0PKFregeSystem d) (treeResKSystem k) ∧
    ¬ PSimulates (treeResKSystem k) (ac0PKFregeSystem d) :=
  ⟨PSimulates.trans (resK_p_simulates_in_ac0Frege k d hd) (resK_p_simulates_treeResK k),
    fun h => (resK_strictly_p_dominated_by_ac0Frege k d hk hd).2
      (PSimulates.trans (resK_p_simulates_treeResK k) h)⟩

/-- **`Tree-Res(k) ⊊_p TC⁰`-Frege** for `k ≥ 1` and depth `d ≥ 1`. -/
theorem treeResK_strictly_p_dominated_by_tc0Frege (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) (treeResKSystem k) ∧
    ¬ PSimulates (treeResKSystem k) (tc0PKFregeSystem d) :=
  ⟨PSimulates.trans (resK_p_simulates_in_tc0Frege k d hd) (resK_p_simulates_treeResK k),
    fun h => (resK_strictly_p_dominated_by_tc0Frege k d hk hd).2
      (PSimulates.trans (resK_p_simulates_treeResK k) h)⟩

/-- **`Tree-Res(k) ⊊_p` Frege** for `k ≥ 1`. -/
theorem treeResK_strictly_p_dominated_by_frege (k : Nat) (hk : 1 ≤ k) :
    PSimulates pkFregeSystem (treeResKSystem k) ∧ ¬ PSimulates (treeResKSystem k) pkFregeSystem :=
  ⟨PSimulates.trans (resK_p_simulates_in_frege k) (resK_p_simulates_treeResK k),
    fun h => (resK_strictly_p_dominated_by_frege k hk).2
      (PSimulates.trans (resK_p_simulates_treeResK k) h)⟩

/-! ## Section 4: Lower-Bound Transfer to the Pigeonhole Principle -/

/-- **Superpolynomial `Tree-Res(k)` lower bound on `PHP_n`** (transferred from `Res(k)`). -/
theorem treeResK_php_superpoly_lower_bound (k deg C : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ ∀ π : TreeResKProof k (phpCNF n), C * (n + 2) ^ deg < π.size := by
  obtain ⟨n, hn, hlb⟩ := resK_php_superpoly_lower_bound k deg C
  exact ⟨n, hn, fun π => π.toResK_symbolSize ▸ hlb π.toResK⟩

end PNP.TreeResKStrictSizeHierarchy
