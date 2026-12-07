/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DeterministicLiftingAndPartitionAtlas
import PNP.GPWRandomizedRectSimulationCore

/-!
# Randomized Query-to-Communication Lifting Lower Bounds and Separations (Göös–Pitassi–Watson)

This module applies the Göös–Pitassi–Watson bounded-error randomized query-to-communication lifting
theorem (`PNP.GPWRandomizedRectSimulationCore`) and Yao's minimax principle
(`PNP.RandomizedQueryAndCommCore`) to derive concrete, unconditional randomized communication
complexity lower bounds and complexity-class separations:

1. **Randomized Query & Lifted Communication Lower Bounds for `OR_n` (`orFn`):**
   - Proves the Yao hard-distribution lower bound `randDT_or_lb`: every randomized decision tree
     computing `OR_n` with error `≤ ε` has depth `d ≥ (1 - 2 ε) · n` (for `ε = 1/3`, `n ≤ 3 d`).
   - Lifts via `gpw_bpp_lifting_third` to **`randCC_lifted_or_lb`**: for `m = M^5` with
     `2^24 * n^2 * 144 ≤ M`, every bounded-error `1/3` randomized protocol for `OR_n ∘ Ind_m^n`
     has cost `c` satisfying `n · log₂ m ≤ 26244 · c` (`R_{1/3}^{cc}(OR_n ∘ Ind_m^n) = Ω(n log m)`),
     paired with the matching `O(n log m)` upper bound `randCC_lifted_or_ub`.
2. **Randomized Query & Lifted Communication Lower Bounds for `PARITY_n` (`parityFn`):**
   - Uses a path-preserving fixed-point-free involution on `{0, 1}^n` to prove that every
     deterministic decision tree of depth `< n` has exact error `1/2` on `PARITY_n` under the
     uniform distribution (`parityFn_det_uniform_err`), yielding `randDT_parity_lb`:
     `ε < 1/2 → HasRandDTDepth (parityFn n) ε d → n ≤ d`.
   - Lifts directly via `gpw_randomized_query_to_comm_lifting` (`D = 12`, `1/3 + 1/12 = 5/12 < 1/2`,
     requiring no majority amplification) to **`randCC_lifted_parity_lb`**:
     `n · log₂ m ≤ 108 · c` (`R_{1/3}^{cc}(PARITY_n ∘ Ind_m^n) = Ω(n log m)`).
3. **Unconditional Exponential `NP^{cc}` vs. `BPP^{cc}` / `RP^{cc}` Separation:**
   - Defines nondeterministic 1-rectangle covers (`HasNondetOneCover`) and one-sided randomized
     models (`HasOneSidedRandDTDepth`, `HasOneSidedRandCCCost`, modeling `RP`).
   - Proves `lifted_or_nondetOneCover`: `OR_n ∘ Ind_m^n` has an exact 1-monochromatic rectangle
     cover of size `n · m` (`N^1 = O(log n)` bits), yielding an unconditional exponential
     separation `exponential_np_vs_bpp_cc_separation` between nondeterministic communication
     complexity `N^1` and bounded-error (and one-sided) randomized communication complexity
     `R_{1/3}^{cc} = Ω(n log n)`.
4. **Unconditional Total-Function Polynomial `P^{cc}` vs. `BPP^{cc}` Separation (Iterated `MAJ_3`):**
   - Defines iterated 3-bit majority `iterMaj3 t : Assignment (3 ^ (t + 1)) → Bool` via block
     composition (`blockComposeFn`).
   - Proves exact deterministic query lower bound `iterMaj3_dt_lb` (`3 ^ (t + 1) ≤ dtDepth T`) via
     `dtDepth_blockCompose_lb`, and constructs a zero-error (Las Vegas) randomized decision tree
     `iterMaj3LasVegas t` with expected query cost at most `(8 / 3) ^ (t + 1)` on every input.
   - Applies Markov truncation (`iterMaj3_randDT_ub`: depth `≤ 3 · (8/3)^{t+1} + 1` at error `1/3`)
     and lifts both bounds to prove **`total_fn_p_vs_bpp_cc_poly_separation`**: for every constant
     `C : Nat`, there exists a total Boolean function `F` (`iterMaj3 t ∘ Ind_m^n`) with a `1/3`-error
     randomized communication protocol of cost `c_rand` while every deterministic protocol `π`
     computing `F` satisfies `(C * (c_rand + 1)) ^ 10 < π.ccCost ^ 9`
     (`D^{cc}(F) = Ω((R_{1/3}^{cc}(F))^{10/9})`).

## References

- Mika Göös, Toniann Pitassi, and Thomas Watson (2017 / 2020), *Query-to-communication lifting
  for BPP*, 58th IEEE FOCS (2017), pp. 132–143, `doi:10.1109/focs.2017.21`; *SIAM J. Comput.*
  49(4):FOCS17-441–FOCS17-461 (2020), `doi:10.1137/17m115339x`.
- Michael Saks and Avi Wigderson (1986), *Probabilistic Boolean decision trees and the complexity
  of evaluating game trees*, 27th IEEE FOCS (1986), pp. 29–38.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GPWRandomizedSeparationsAndBounds

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.GGKSResolutionLifting (indexGadget indAssign)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtComputeFn HasDTDepth fullQueryDT
  fullQueryDT_spec DetCommProtocol HasCCCost liftedFn)
open PNP.GPWQueryToCommLiftingTheorem (gpw_lifting_bool_fn)
open PNP.DeterministicLiftingAndPartitionAtlas (blockIdx blockComposeFn unfixedCount subcubeMinDT
  subcubeMinDT_le_dtDepth dtDepth_blockCompose_lb)
open PNP.RandomizedQueryAndCommCore (FinDist InputDist RandDT HasRandDTDepth HasDistDTDepth
  dtDistErr minimax_randDT_iff_distDT RandCommProtocol HasRandCCCost randCC_lifting_upper_bound)
open PNP.GPWRandomizedRectSimulationCore (gpw_randomized_query_to_comm_lifting
  gpw_bpp_lifting_third)

/-! ## Section 1: Decision-Tree Query Path, Cost, Truncation, and Composition Primitives -/

/-- The list of variable indices queried by a deterministic decision tree `T` on input `z`. -/
def queriedVars {n : Nat} {α : Type} : QueryDT n α → Assignment n → List (Fin n)
  | .leaf _, _ => []
  | .branch i ch, z => i :: queriedVars (ch (z i)) z

/-- Exact number of queries made by decision tree `T` on input `z`. -/
def dtCost {n : Nat} {α : Type} : QueryDT n α → Assignment n → Nat
  | .leaf _, _ => 0
  | .branch i ch, z => 1 + dtCost (ch (z i)) z

/-- The length of `queriedVars T z` equals `dtCost T z`. -/
theorem queriedVars_length_eq_dtCost {n : Nat} {α : Type} :
    ∀ (T : QueryDT n α) (z : Assignment n), (queriedVars T z).length = dtCost T z
  | .leaf _, _ => rfl
  | .branch i ch, z => by
      simp only [queriedVars, dtCost, List.length_cons, queriedVars_length_eq_dtCost, Nat.add_comm]

/-- On every input `z`, `dtCost T z ≤ dtDepth T`. -/
theorem dtCost_le_dtDepth {n : Nat} {α : Type} :
    ∀ (T : QueryDT n α) (z : Assignment n), dtCost T z ≤ dtDepth T
  | .leaf _, _ => Nat.le_refl 0
  | .branch i ch, z => by
      simp only [dtCost, dtDepth]
      cases hzi : z i with
      | false =>
          have h := dtCost_le_dtDepth (ch false) z
          have hmax : dtDepth (ch false) ≤ max (dtDepth (ch false)) (dtDepth (ch true)) :=
            Nat.le_max_left _ _
          omega
      | true =>
          have h := dtCost_le_dtDepth (ch true) z
          have hmax : dtDepth (ch true) ≤ max (dtDepth (ch false)) (dtDepth (ch true)) :=
            Nat.le_max_right _ _
          omega

/-- On every input `z`, `(queriedVars T z).length ≤ dtDepth T`. -/
theorem queriedVars_length_le_dtDepth {n : Nat} {α : Type} (T : QueryDT n α) (z : Assignment n) :
    (queriedVars T z).length ≤ dtDepth T := by
  rw [queriedVars_length_eq_dtCost]
  exact dtCost_le_dtDepth T z

/-- If `z'` agrees with `z` on every variable in `queriedVars T z`, then `T` follows the exact same
query path and outputs the exact same value on `z'` as on `z`. -/
theorem queriedVars_and_eval_eq_of_agree {n : Nat} {α : Type} :
    ∀ (T : QueryDT n α) (z z' : Assignment n),
      (∀ i ∈ queriedVars T z, z' i = z i) →
      queriedVars T z' = queriedVars T z ∧ T.eval z' = T.eval z
  | .leaf _, _, _, _ => ⟨rfl, rfl⟩
  | .branch i ch, z, z', hag => by
      have hi : z' i = z i := hag i List.mem_cons_self
      simp only [queriedVars, PNP.QueryTFNP.QueryDT.eval, hi]
      have hrec := queriedVars_and_eval_eq_of_agree (ch (z i)) z z' fun j hj =>
        hag j (List.mem_cons_of_mem i hj)
      exact ⟨by simp [hrec.1], hrec.2⟩

/-! ## Section 2: Unconditional `OR_n` Randomized Query & Lifted Communication Lower Bounds -/

/-- The `n`-bit Boolean disjunction `OR_n(z) = ⋁_{i < n} z_i`. -/
def orFn (n : Nat) (z : Assignment n) : Bool :=
  (List.finRange n).any z

/-- The all-zero Boolean assignment `0^n`. -/
def zeroAssign (n : Nat) : Assignment n := fun _ => false

/-- The `i`-th weight-1 indicator assignment `e_i` (true only at coordinate `i`). -/
def unitAssign {n : Nat} (i : Fin n) : Assignment n := fun j => decide (j = i)

/-- `orFn n (zeroAssign n) = false`. -/
theorem orFn_zeroAssign (n : Nat) : orFn n (zeroAssign n) = false := by
  dsimp only [orFn, zeroAssign]
  rw [List.any_eq_false]
  intro _ _; simp [zeroAssign]

/-- `orFn n (unitAssign i) = true` for every coordinate `i : Fin n`. -/
theorem orFn_unitAssign {n : Nat} (i : Fin n) : orFn n (unitAssign i) = true := by
  dsimp only [orFn, unitAssign]
  exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true rfl⟩

private theorem unitAssign_ne_zeroAssign {n : Nat} (i : Fin n) : unitAssign i ≠ zeroAssign n := by
  intro h
  have hi := congrFun h i
  simp [unitAssign, zeroAssign] at hi

private theorem unitAssign_injective {n : Nat} : Function.Injective (@unitAssign n) := by
  intro i j hij
  have hi := congrFun hij i
  simp only [unitAssign, decide_true] at hi
  exact of_decide_eq_true hi.symm

/-- Yao hard input distribution for `OR_n`: places mass `1 / 2` on `0^n` and mass `1 / (2 n)` on
each of the `n` weight-1 assignments `e_i`. -/
noncomputable def orHardDist (n : Nat) (hn : 1 ≤ n) : InputDist (Assignment n) where
  prob z :=
    if z = zeroAssign n then (1 / 2 : ℝ)
    else if ∃ i : Fin n, z = unitAssign i then 1 / (2 * (n : ℝ))
    else 0
  nonneg z := by
    split_ifs
    · norm_num
    · positivity
    · norm_num
  sum_one := by
    classical
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdisj : Disjoint ({zeroAssign n} : Finset (Assignment n))
        (Finset.univ.image (@unitAssign n)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨i, _, hi⟩
      exact unitAssign_ne_zeroAssign i hi
    let S : Finset (Assignment n) :=
      {zeroAssign n} ∪ Finset.univ.image (@unitAssign n)
    have hsum_sub : ∑ z : Assignment n,
        (if z = zeroAssign n then (1 / 2 : ℝ)
          else if ∃ i : Fin n, z = unitAssign i then 1 / (2 * (n : ℝ)) else 0) =
        ∑ z ∈ S,
          (if z = zeroAssign n then (1 / 2 : ℝ)
            else if ∃ i : Fin n, z = unitAssign i then 1 / (2 * (n : ℝ)) else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun z _ hzS => ?_
      have hnz : z ≠ zeroAssign n := fun h => hzS (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))
      have hnu : ¬ ∃ i : Fin n, z = unitAssign i := by
        rintro ⟨i, rfl⟩
        exact hzS (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      simp [hnz, hnu]
    rw [hsum_sub, Finset.sum_union hdisj, Finset.sum_singleton]
    simp only [↓reduceIte]
    have himg : ∑ z ∈ Finset.univ.image (@unitAssign n),
        (if z = zeroAssign n then (1 / 2 : ℝ)
          else if ∃ i : Fin n, z = unitAssign i then 1 / (2 * (n : ℝ)) else 0) =
        ∑ _i : Fin n, (1 / (2 * (n : ℝ))) := by
      rw [Finset.sum_image (fun a _ b _ h => unitAssign_injective h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne := unitAssign_ne_zeroAssign i
      simp only [hne, ↓reduceIte]
      have hex : ∃ j : Fin n, unitAssign i = unitAssign j := ⟨i, rfl⟩
      simp [hex]
    rw [himg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hnpos]
    ring

/-- **Distributional Query Lower Bound for `OR_n` (`orFn_det_dist_err_lb`):**
Every deterministic decision tree `T` of depth `dtDepth T` errs on `orFn n` under `orHardDist n`
with probability at least `((n : ℝ) - (dtDepth T : ℝ)) / (2 * (n : ℝ))`. -/
theorem orFn_det_dist_err_lb {n : Nat} (hn : 1 ≤ n) (T : QueryDT n Bool) :
    ((n : ℝ) - (dtDepth T : ℝ)) / (2 * (n : ℝ)) ≤ dtDistErr T (orFn n) (orHardDist n hn) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdist_eq : dtDistErr T (orFn n) (orHardDist n hn) =
      ∑ z : Assignment n, (orHardDist n hn).prob z *
        (if T.eval z = orFn n z then (0 : ℝ) else 1) := by
    dsimp only [dtDistErr, InputDist.expect]
    exact Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
  rw [hdist_eq]
  cases hz0 : T.eval (zeroAssign n) with
  | true =>
      have hsingle : (orHardDist n hn).prob (zeroAssign n) *
          (if T.eval (zeroAssign n) = orFn n (zeroAssign n) then (0 : ℝ) else 1) ≤
          ∑ z : Assignment n, (orHardDist n hn).prob z *
            (if T.eval z = orFn n z then (0 : ℝ) else 1) :=
        Finset.single_le_sum (f := fun z => (orHardDist n hn).prob z *
            if T.eval z = orFn n z then (0 : ℝ) else 1)
          (fun z _ => mul_nonneg ((orHardDist n hn).nonneg z) (by split_ifs <;> norm_num))
          (Finset.mem_univ (zeroAssign n))
      have hval : (orHardDist n hn).prob (zeroAssign n) *
          (if T.eval (zeroAssign n) = orFn n (zeroAssign n) then (0 : ℝ) else 1) = 1 / 2 := by
        simp [orHardDist, hz0, orFn_zeroAssign]
      rw [hval] at hsingle
      have hle : ((n : ℝ) - (dtDepth T : ℝ)) / (2 * (n : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (0 : ℝ) ≤ (dtDepth T : ℝ) := Nat.cast_nonneg _
        linarith
      exact le_trans hle hsingle
  | false =>
      let Q : Finset (Fin n) := (queriedVars T (zeroAssign n)).toFinset
      let U : Finset (Fin n) := Finset.univ \ Q
      have hQcard : Q.card ≤ dtDepth T :=
        Nat.le_trans (List.toFinset_card_le _) (queriedVars_length_le_dtDepth T (zeroAssign n))
      have hUcard : n ≤ U.card + dtDepth T := by
        have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        change U.card + Q.card = n at hpart
        omega
      have herr_on_U : ∀ i ∈ U, T.eval (unitAssign i) = false := fun i hi => by
        have hiNotQ : i ∉ Q := (Finset.mem_sdiff.mp hi).2
        have hiNotL : i ∉ queriedVars T (zeroAssign n) := fun hmem =>
          hiNotQ (List.mem_toFinset.mpr hmem)
        have hag : ∀ j ∈ queriedVars T (zeroAssign n), unitAssign i j = zeroAssign n j := fun j hj => by
          have hne : j ≠ i := fun h => hiNotL (h ▸ hj)
          simp [unitAssign, zeroAssign, hne]
        rw [(queriedVars_and_eval_eq_of_agree T (zeroAssign n) (unitAssign i) hag).2, hz0]
      have hsub_sum : ∑ z ∈ U.image (@unitAssign n),
          (orHardDist n hn).prob z * (if T.eval z = orFn n z then (0 : ℝ) else 1) ≤
          ∑ z : Assignment n,
            (orHardDist n hn).prob z * (if T.eval z = orFn n z then (0 : ℝ) else 1) :=
        Finset.sum_le_univ_sum_of_nonneg fun z =>
          mul_nonneg ((orHardDist n hn).nonneg z) (by split_ifs <;> norm_num)
      have heval_sum : ∑ z ∈ U.image (@unitAssign n),
          (orHardDist n hn).prob z * (if T.eval z = orFn n z then (0 : ℝ) else 1) =
          (U.card : ℝ) / (2 * (n : ℝ)) := by
        rw [Finset.sum_image (fun a _ b _ h => unitAssign_injective h)]
        have hterm : ∀ i ∈ U,
            (orHardDist n hn).prob (unitAssign i) *
              (if T.eval (unitAssign i) = orFn n (unitAssign i) then (0 : ℝ) else 1) =
            1 / (2 * (n : ℝ)) := fun i hi => by
          have hne := unitAssign_ne_zeroAssign i
          have hex : ∃ j : Fin n, unitAssign i = unitAssign j := ⟨i, rfl⟩
          simp [orHardDist, hne, hex, herr_on_U i hi, orFn_unitAssign]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [heval_sum] at hsub_sum
      have hle : ((n : ℝ) - (dtDepth T : ℝ)) / (2 * (n : ℝ)) ≤ (U.card : ℝ) / (2 * (n : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hcast : (n : ℝ) ≤ (U.card : ℝ) + (dtDepth T : ℝ) := by exact_mod_cast hUcard
        linarith
      exact le_trans hle hsub_sum

/-- **Unconditional Randomized Query Lower Bound for `OR_n` (`randDT_or_lb`):**
For any `1 ≤ n`, every randomized decision tree computing `OR_n` with worst-case error `≤ ε` has
depth `d` satisfying `(1 - 2 * ε) * n ≤ d`. -/
theorem randDT_or_lb {n d : Nat} {ε : ℝ} (hn : 1 ≤ n) (h : HasRandDTDepth (orFn n) ε d) :
    (1 - 2 * ε) * (n : ℝ) ≤ (d : ℝ) := by
  have hdist := (minimax_randDT_iff_distDT (orFn n) ε d).mp h (orHardDist n hn)
  obtain ⟨T, hTdep, hTerr⟩ := hdist
  have hlb := orFn_det_dist_err_lb hn T
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : ((n : ℝ) - (dtDepth T : ℝ)) / (2 * (n : ℝ)) ≤ ε := le_trans hlb hTerr
  rw [div_le_iff₀ (by positivity)] at h1
  have hd_cast : (dtDepth T : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hTdep
  linarith

/-- Specialized `1/3`-error randomized query lower bound for `OR_n`: `n ≤ 3 * d`. -/
theorem randDT_or_third_lb {n d : Nat} (hn : 1 ≤ n) (h : HasRandDTDepth (orFn n) (1 / 3) d) :
    n ≤ 3 * d := by
  have hreal := randDT_or_lb hn h
  have hcast : (n : ℝ) ≤ 3 * (d : ℝ) := by linarith
  exact_mod_cast hcast

/-- **Unconditional Lifted `OR_n` Randomized Communication Lower Bound (`randCC_lifted_or_lb`):**
For `1 ≤ n` and polynomial index gadget `m = M^5` with `2 ^ 24 * n ^ 2 * 144 ≤ M`, every
`1/3`-error public-coin randomized communication protocol computing `OR_n ∘ Ind_m^n` has cost `c`
satisfying `n * Nat.log 2 (M ^ 5) ≤ 26244 * c` (`R_{1/3}^{cc}(OR_n ∘ Ind_m^n) = Ω(n log m)`). -/
theorem randCC_lifted_or_lb {n M c : Nat} (hn : 1 ≤ n) (hM : 2 ^ 24 * n ^ 2 * 144 ≤ M)
    (hcc : HasRandCCCost (liftedFn (orFn n) (M ^ 5)) (1 / 3) c) :
    n * Nat.log 2 (M ^ 5) ≤ 26244 * c := by
  have hM' : 2 ^ 24 * 144 * n ^ 2 ≤ M := by rw [Nat.mul_right_comm]; exact hM
  obtain ⟨d, hd, _, hmul⟩ := gpw_bpp_lifting_third hn hM' hcc
  have hnd : n ≤ 3 * d := randDT_or_third_lb hn hd
  calc n * Nat.log 2 (M ^ 5)
      ≤ (3 * d) * Nat.log 2 (M ^ 5) := Nat.mul_le_mul_right _ hnd
    _ = 3 * (d * Nat.log 2 (M ^ 5)) := by ring
    _ ≤ 3 * (8748 * c) := Nat.mul_le_mul_left 3 hmul
    _ = 26244 * c := by ring

/-- Matching `O(n log m)` randomized (indeed deterministic) communication upper bound for
`OR_n ∘ Ind_m^n`. -/
theorem randCC_lifted_or_ub {n m : Nat} (hm : 0 < m) :
    HasRandCCCost (liftedFn (orFn n) m) (1 / 3) (n * (Nat.log 2 m + 2)) := by
  have hdt : HasRandDTDepth (orFn n) (1 / 3) n := by
    refine ⟨FinDist.pure (fullQueryDT (orFn n)), ?_, fun z => ?_⟩
    · have h0 : RandDT.depth (FinDist.pure (fullQueryDT (orFn n)) : RandDT n Bool) =
          dtDepth (fullQueryDT (orFn n)) := by
        simp [RandDT.depth, FinDist.pure]
      rw [h0]; exact (fullQueryDT_spec (orFn n)).1
    · dsimp only [RandDT.fnErrProb]
      rw [FinDist.expect_pure, (fullQueryDT_spec (orFn n)).2 z]
      norm_num
  exact (randCC_lifting_upper_bound hm hdt).2

/-! ## Section 3: Unconditional `PARITY_n` Randomized Query & Lifted Communication Lower Bounds -/

/-- The `n`-bit Boolean parity function `PARITY_n(z) = ⨁_{i < n} z_i`. -/
def parityFn (n : Nat) (z : Assignment n) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (z i)) false

/-- Toggle bit `i` of Boolean assignment `z`. -/
def flipBit {n : Nat} (i : Fin n) (z : Assignment n) : Assignment n :=
  fun j => if j = i then !z j else z j

private theorem flipBit_involutive {n : Nat} (i : Fin n) (z : Assignment n) :
    flipBit i (flipBit i z) = z := by
  funext j
  by_cases h : j = i <;> simp [flipBit, h]

private theorem foldl_xor_init {α : Type} (L : List α) (g : α → Bool) (b : Bool) :
    L.foldl (fun acc x => xor acc (g x)) b = xor b (L.foldl (fun acc x => xor acc (g x)) false) := by
  revert b
  induction L with
  | nil => intro b; simp
  | cons a rest ih =>
      intro b
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor b (g a)), ih (g a), Bool.xor_assoc]

private theorem foldl_xor_not_mem {n : Nat} (i : Fin n) (z : Assignment n) :
    ∀ (L : List (Fin n)), i ∉ L →
      L.foldl (fun acc j => xor acc (flipBit i z j)) false =
      L.foldl (fun acc j => xor acc (z j)) false
  | [], _ => rfl
  | a :: rest, hnot => by
      have hne : a ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
      have hrest : i ∉ rest := fun h => hnot (List.mem_cons_of_mem a h)
      have hfa : flipBit i z a = z a := by simp [flipBit, hne]
      simp only [List.foldl_cons, Bool.false_xor, hfa]
      rw [foldl_xor_init rest (flipBit i z), foldl_xor_init rest z, foldl_xor_not_mem i z rest hrest]

private theorem foldl_xor_mem_nodup {n : Nat} (i : Fin n) (z : Assignment n) :
    ∀ (L : List (Fin n)), L.Nodup → i ∈ L →
      L.foldl (fun acc j => xor acc (flipBit i z j)) false =
      !(L.foldl (fun acc j => xor acc (z j)) false)
  | [], _, hmem => by cases hmem
  | a :: rest, hnd, hmem => by
      obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · have hfi : flipBit i z i = !z i := by simp [flipBit]
        simp only [List.foldl_cons, Bool.false_xor, hfi]
        rw [foldl_xor_init rest (flipBit i z), foldl_xor_init rest z,
          foldl_xor_not_mem i z rest ha_not]
        cases z i <;> cases rest.foldl (fun acc j => xor acc (z j)) false <;> rfl
      · have hne : a ≠ i := fun h => ha_not (h ▸ hmem_rest)
        have hfa : flipBit i z a = z a := by simp [flipBit, hne]
        simp only [List.foldl_cons, Bool.false_xor, hfa]
        rw [foldl_xor_init rest (flipBit i z), foldl_xor_init rest z,
          foldl_xor_mem_nodup i z rest hrest_nd hmem_rest]
        cases z a <;> cases rest.foldl (fun acc j => xor acc (z j)) false <;> rfl

/-- Flipping any single coordinate `i` toggles `parityFn n`. -/
theorem parityFn_flipBit {n : Nat} (i : Fin n) (z : Assignment n) :
    parityFn n (flipBit i z) = !(parityFn n z) :=
  foldl_xor_mem_nodup i z (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

private def firstUnqueried {n : Nat} {α : Type} (T : QueryDT n α) (z : Assignment n) :
    Option (Fin n) :=
  (List.finRange n).find? fun i => decide (i ∉ queriedVars T z)

private theorem firstUnqueried_isSome_of_lt {n : Nat} {α : Type} (T : QueryDT n α)
    (hlt : dtDepth T < n) (z : Assignment n) :
    ∃ i : Fin n, firstUnqueried T z = some i ∧ i ∉ queriedVars T z := by
  have hlen : (queriedVars T z).length < n :=
    Nat.lt_of_le_of_lt (queriedVars_length_le_dtDepth T z) hlt
  have hex : ∃ i : Fin n, i ∉ queriedVars T z := by
    by_contra hall
    push Not at hall
    have hcard : n ≤ (queriedVars T z).toFinset.card := by
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ (queriedVars T z).toFinset := fun i _ =>
        List.mem_toFinset.mpr (hall i)
      have := Finset.card_le_card hsub
      rwa [Finset.card_univ, Fintype.card_fin] at this
    have hle := List.toFinset_card_le (queriedVars T z)
    omega
  obtain ⟨i0, hi0⟩ := hex
  cases hopt : firstUnqueried T z with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hopt i0 (List.mem_finRange i0)
      rw [decide_eq_true hi0] at hnone
      exact hnone rfl
  | some i =>
      have hfs := List.find?_some hopt
      exact ⟨i, rfl, of_decide_eq_true hfs⟩

/-- **Exact Uniform-Distribution Error of Shallow Decision Trees on `PARITY_n`
(`parityFn_det_uniform_err`):**
Every deterministic decision tree `T` of depth strictly less than `n` errs on `parityFn n` on
exactly half of all `{0, 1}^n` inputs (`dtDistErr T (parityFn n) (InputDist.uniform _) = 1 / 2`). -/
theorem parityFn_det_uniform_err {n : Nat} (T : QueryDT n Bool) (hlt : dtDepth T < n) :
    dtDistErr T (parityFn n) (InputDist.uniform (Assignment n)) = 1 / 2 := by
  classical
  let φ : Assignment n → Assignment n := fun z =>
    match firstUnqueried T z with
    | some i => flipBit i z
    | none => z
  have hφ_prop : ∀ z : Assignment n,
      φ (φ z) = z ∧ T.eval (φ z) = T.eval z ∧ parityFn n (φ z) = !(parityFn n z) := fun z => by
    obtain ⟨i, hi_eq, hi_not⟩ := firstUnqueried_isSome_of_lt T hlt z
    have hφz : φ z = flipBit i z := by simp [φ, hi_eq]
    have hag : ∀ j ∈ queriedVars T z, flipBit i z j = z j := fun j hj => by
      have hne : j ≠ i := fun h => hi_not (h ▸ hj)
      simp [flipBit, hne]
    obtain ⟨hqv, hev⟩ := queriedVars_and_eval_eq_of_agree T z (flipBit i z) hag
    have hfu_eq : firstUnqueried T (flipBit i z) = some i := by
      dsimp only [firstUnqueried]; rw [hqv]; exact hi_eq
    refine ⟨by simp [hφz, φ, hfu_eq, flipBit_involutive], by rw [hφz, hev],
      by rw [hφz, parityFn_flipBit]⟩
  let e : Assignment n ≃ Assignment n :=
    { toFun := φ, invFun := φ, left_inv := fun z => (hφ_prop z).1,
      right_inv := fun z => (hφ_prop z).1 }
  let err : Assignment n → ℝ := fun z => if T.eval z = parityFn n z then 0 else 1
  have hpair : ∀ z : Assignment n, err z + err (φ z) = 1 := fun z => by
    obtain ⟨_, hev, hpar⟩ := hφ_prop z
    dsimp only [err]
    rw [hev, hpar]
    cases T.eval z <;> cases parityFn n z <;> norm_num
  have hsum_eq : ∑ z : Assignment n, err (φ z) = ∑ z : Assignment n, err z :=
    Equiv.sum_comp e err
  have h2sum : 2 * ∑ z : Assignment n, err z = (Fintype.card (Assignment n) : ℝ) := by
    have hadd : ∑ z : Assignment n, err z + ∑ z : Assignment n, err (φ z) =
        ∑ z : Assignment n, (err z + err (φ z)) := (Finset.sum_add_distrib).symm
    rw [hsum_eq] at hadd
    have h1 : ∑ z : Assignment n, (err z + err (φ z)) = (Fintype.card (Assignment n) : ℝ) := by
      simp [hpair]
    linarith
  dsimp only [dtDistErr, InputDist.expect, InputDist.uniform]
  rw [← Finset.mul_sum]
  have hcard_ne : (Fintype.card (Assignment n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  have hsum_val : ∑ z : Assignment n, err z = (Fintype.card (Assignment n) : ℝ) / 2 := by linarith
  have hsum_congr : (∑ i : Assignment n,
      @ite ℝ (T.eval i = parityFn n i) (Classical.propDecidable _) 0 1) =
      ∑ z : Assignment n, err z :=
    Finset.sum_congr rfl fun z _ => by dsimp only [err]; split_ifs <;> rfl
  rw [hsum_congr, hsum_val]
  field_simp [hcard_ne]

/-- **Unconditional Randomized Query Lower Bound for `PARITY_n` (`randDT_parity_lb`):**
For any error `ε < 1 / 2`, every randomized decision tree computing `PARITY_n` with worst-case
error `≤ ε` has depth at least `n`. -/
theorem randDT_parity_lb {n d : Nat} {ε : ℝ} (hε : ε < 1 / 2)
    (h : HasRandDTDepth (parityFn n) ε d) : n ≤ d := by
  have hdist := (minimax_randDT_iff_distDT (parityFn n) ε d).mp h (InputDist.uniform (Assignment n))
  obtain ⟨T, hTdep, hTerr⟩ := hdist
  by_contra hlt
  have hTlt : dtDepth T < n := by omega
  rw [parityFn_det_uniform_err T hTlt] at hTerr
  linarith

private theorem log2_pow5_le_six_log2_sep {M : Nat} (hM : 256 ≤ M) :
    Nat.log 2 (M ^ 5) ≤ 6 * Nat.log 2 M := by
  have hlog8 : 8 ≤ Nat.log 2 M := by
    by_contra hlt
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.log 2 M + 1 ≤ 8))
    have : 2 ^ 8 = 256 := by decide
    omega
  have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hlt5 : M ^ 5 < (2 ^ (Nat.log 2 M + 1)) ^ 5 := Nat.pow_lt_pow_left hlt (by decide)
  rw [← Nat.pow_mul] at hlt5
  have hlog5 : Nat.log 2 (M ^ 5) < (Nat.log 2 M + 1) * 5 := by
    by_contra hge
    have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : (Nat.log 2 M + 1) * 5 ≤ Nat.log 2 (M ^ 5))).trans
      (Nat.pow_log_le_self 2 (by have : 0 < M ^ 5 := Nat.pow_pos (by omega); omega))
    omega
  omega

/-- **Unconditional Lifted `PARITY_n` Randomized Communication Lower Bound
(`randCC_lifted_parity_lb`):**
For `1 ≤ n` and polynomial index gadget `m = M^5` with `2 ^ 24 * n ^ 2 * 144 ≤ M`, every
`1/3`-error public-coin randomized communication protocol computing `PARITY_n ∘ Ind_m^n` has cost
`c` satisfying `n * Nat.log 2 (M ^ 5) ≤ 108 * c` (`R_{1/3}^{cc}(PARITY_n ∘ Ind_m^n) = Ω(n log m)`). -/
theorem randCC_lifted_parity_lb {n M c : Nat} (hn : 1 ≤ n) (hM : 2 ^ 24 * n ^ 2 * 144 ≤ M)
    (hcc : HasRandCCCost (liftedFn (parityFn n) (M ^ 5)) (1 / 3) c) :
    n * Nat.log 2 (M ^ 5) ≤ 108 * c := by
  have hM12 : 2 ^ 24 * n ^ 2 * 12 ^ 2 ≤ M := by simpa using hM
  obtain ⟨d, hd, h0, hdep⟩ := gpw_randomized_query_to_comm_lifting (D := 12) hn (by decide) hM12 hcc
  have hnd : n ≤ d := randDT_parity_lb (by norm_num : (1 / 3 : ℝ) + 1 / (12 : ℝ) < 1 / 2) hd
  by_cases hc0 : c = 0
  · have hd0 := h0 hc0; omega
  · have hclog : Nat.clog 2 (6 * 12) = 7 := by decide
    rw [hclog] at hdep
    have h18 : d * Nat.log 2 M ≤ 18 * c := by omega
    have hM256 : 256 ≤ M := by
      have : 1 ≤ n ^ 2 := Nat.pow_pos hn
      have : 256 ≤ 2 ^ 24 * 1 * 144 := by decide
      nlinarith
    have h6 := log2_pow5_le_six_log2_sep hM256
    calc n * Nat.log 2 (M ^ 5)
        ≤ d * Nat.log 2 (M ^ 5) := Nat.mul_le_mul_right _ hnd
      _ ≤ d * (6 * Nat.log 2 M) := Nat.mul_le_mul_left d h6
      _ = 6 * (d * Nat.log 2 M) := by ring
      _ ≤ 6 * (18 * c) := Nat.mul_le_mul_left 6 h18
      _ = 108 * c := by ring

/-! ## Section 4: Unconditional Exponential `NP^{cc}` vs. `BPP^{cc}` / `RP^{cc}` Separation -/

/-- Nondeterministic 1-rectangle cover complexity `N^1(F) ≤ k`: all `1`-inputs of `F : X → Y → Bool`
are covered by a list of at most `k` 1-monochromatic combinatorial rectangles `A × B`. -/
def HasNondetOneCover {X Y : Type} (F : X → Y → Bool) (k : Nat) : Prop :=
  ∃ R : List ((X → Prop) × (Y → Prop)),
    R.length ≤ k ∧ ∀ x y, F x y = true ↔ ∃ rect ∈ R, rect.1 x ∧ rect.2 y

/-- One-sided-error (`RP^{dt}`) randomized decision-tree complexity: zero error on `0`-inputs and
error at most `ε` on `1`-inputs, with worst-case query depth at most `d`. -/
def HasOneSidedRandDTDepth {n : Nat} (f : Assignment n → Bool) (ε : ℝ) (d : Nat) : Prop :=
  ∃ T : RandDT n Bool, T.depth ≤ d ∧
    (∀ z, f z = false → T.fnErrProb f z = 0) ∧
    (∀ z, f z = true → T.fnErrProb f z ≤ ε)

/-- One-sided-error (`RP^{cc}`) randomized communication complexity: zero error on `0`-inputs and
error at most `ε` on `1`-inputs, with worst-case communication cost at most `c`. -/
def HasOneSidedRandCCCost {X Y : Type} (F : X → Y → Bool) (ε : ℝ) (c : Nat) : Prop :=
  ∃ P : RandCommProtocol X Y Bool, P.cost ≤ c ∧
    (∀ x y, F x y = false → P.fnErrProb F x y = 0) ∧
    (∀ x y, F x y = true → P.fnErrProb F x y ≤ ε)

/-- Every one-sided-error (`RP^{cc}`) protocol with non-negative error bound `0 ≤ ε` is also a
two-sided bounded-error (`BPP^{cc}`) protocol of the same cost. -/
theorem hasRandCCCost_of_oneSided {X Y : Type} {F : X → Y → Bool} {ε : ℝ} {c : Nat}
    (hε : 0 ≤ ε) (h : HasOneSidedRandCCCost F ε c) : HasRandCCCost F ε c := by
  obtain ⟨P, hPc, h0, h1⟩ := h
  refine ⟨P, hPc, fun x y => ?_⟩
  cases hF : F x y with
  | false => rw [h0 x y hF]; exact hε
  | true => exact h1 x y hF

/-- **Small Nondeterministic 1-Cover for `OR_n ∘ Ind_m^n` (`lifted_or_nondetOneCover`):**
The lifted `OR_n` function has an exact 1-monochromatic rectangle cover of size `n * m`
(`log₂ N^1(OR_n ∘ Ind_m^n) ≤ ⌈log₂(n · m)⌉ = O(log n)` for polynomial `m`). -/
theorem lifted_or_nondetOneCover (n m : Nat) :
    HasNondetOneCover (liftedFn (orFn n) m) (n * m) := by
  let R : List ((XDom n m → Prop) × (YDom n m → Prop)) :=
    (List.finRange n).flatMap fun i =>
      (List.finRange m).map fun a => (fun x => x i = a, fun y => y i a = true)
  refine ⟨R, ?_, fun x y => ?_⟩
  · have hlen : ∀ (L : List (Fin n)),
        (L.flatMap fun i => (List.finRange m).map fun a =>
          ((fun x : XDom n m => x i = a), (fun y : YDom n m => y i a = true))).length =
        L.length * m := fun L => by
      induction L with
      | nil => simp
      | cons i rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
            List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    dsimp only [R]
    rw [hlen, List.length_finRange]
  · dsimp only [liftedFn, orFn, indAssign, indexGadget]
    constructor
    · intro h
      obtain ⟨i, hi, hyi⟩ := List.any_eq_true.mp h
      refine ⟨(fun x' => x' i = x i, fun y' => y' i (x i) = true), ?_, rfl, hyi⟩
      exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨x i, List.mem_finRange (x i), rfl⟩⟩
    · rintro ⟨rect, hrect, hx, hy⟩
      obtain ⟨i, hi, hmap⟩ := List.mem_flatMap.mp hrect
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hmap
      dsimp only at hx hy
      exact List.any_eq_true.mpr ⟨i, hi, by dsimp only [indAssign, indexGadget]; rw [hx]; exact hy⟩

private theorem pow_log_gt_poly (d C : Nat) : ∃ k : Nat, C * (k + 1) ^ d < 2 ^ k := by
  let a := d + 1
  have hlin_scaled : ∀ A : Nat, ∃ t : Nat, 1 ≤ t ∧ A * t + 1 ≤ 2 ^ t := by
    intro A
    have hsq : ∀ r : Nat, 4 ≤ r → r ^ 2 ≤ 2 ^ r := by
      intro r hr
      induction r with
      | zero => omega
      | succ s ih =>
          by_cases hs : 4 ≤ s
          · have ihs := ih hs
            have hstep : (s + 1) ^ 2 ≤ 2 * s ^ 2 := by nlinarith
            have h2s : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [h2s]; exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 ihs)
          · have : s + 1 = 4 := by omega
            rw [this]; decide
    refine ⟨max (A + 1) 4, by omega, ?_⟩
    have h1 : A * max (A + 1) 4 + 1 ≤ (max (A + 1) 4) ^ 2 := by
      have : A + 1 ≤ max (A + 1) 4 := Nat.le_max_left _ _
      have : 4 ≤ max (A + 1) 4 := Nat.le_max_right _ _
      nlinarith
    exact Nat.le_trans h1 (hsq _ (Nat.le_max_right _ _))
  obtain ⟨t, ht1, ht_bound⟩ := hlin_scaled (max a (C + 1))
  refine ⟨a * t, ?_⟩
  have h1 : a * t + 1 ≤ 2 ^ t := by
    have : a ≤ max a (C + 1) := Nat.le_max_left _ _
    have : a * t ≤ max a (C + 1) * t := Nat.mul_le_mul_right t this
    omega
  have h2 : C < 2 ^ t := by
    have hle1 : C + 1 ≤ max a (C + 1) := Nat.le_max_right _ _
    have hle2 : max a (C + 1) ≤ max a (C + 1) * t := Nat.le_mul_of_pos_right _ ht1
    omega
  have hpow : (a * t + 1) ^ d ≤ 2 ^ (d * t) := by
    rw [Nat.mul_comm d t, Nat.pow_mul]
    exact Nat.pow_le_pow_left h1 d
  have hsplit : 2 ^ (a * t) = 2 ^ t * 2 ^ (d * t) := by
    dsimp only [a]; rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
  rw [hsplit]
  have hpos : 0 < 2 ^ (d * t) := Nat.pow_pos (by decide)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C hpow) (Nat.mul_lt_mul_of_pos_right h2 hpos)

/-- **Unconditional Exponential `NP^{cc}` vs. `BPP^{cc}` (and `RP^{cc}`) Separation
(`exponential_np_vs_bpp_cc_separation`):**
For every degree `p : Nat` and multiplicative constant `C : Nat`, there exists a total Boolean
function `F = OR_n ∘ Ind_m^n` (`n ≥ 1`, `m = M^5`) whose nondeterministic 1-rectangle cover size
`k` has logarithmic bit-complexity `N^1 = log₂ k` while **every** `1/3`-error randomized
communication protocol (and hence every one-sided `RP^{cc}` protocol) requires cost `c` exceeding
`C * (Nat.log 2 k + 1) ^ p`. -/
theorem exponential_np_vs_bpp_cc_separation (p C : Nat) :
    ∃ (n m k : Nat),
      HasNondetOneCover (liftedFn (orFn n) m) k ∧
      (∀ c : Nat, HasRandCCCost (liftedFn (orFn n) m) (1 / 3) c →
        C * (Nat.log 2 k + 1) ^ p < c) ∧
      (∀ c : Nat, HasOneSidedRandCCCost (liftedFn (orFn n) m) (1 / 3) c →
        C * (Nat.log 2 k + 1) ^ p < c) := by
  obtain ⟨r, hr⟩ := pow_log_gt_poly p (26244 * (C + 1) * 180 ^ p)
  let n : Nat := 2 ^ r
  have hn : 1 ≤ n := Nat.pow_pos (by decide)
  let M : Nat := 2 ^ 24 * n ^ 2 * 144
  have hM : 2 ^ 24 * n ^ 2 * 144 ≤ M := Nat.le_refl _
  have hmain : ∀ c : Nat, HasRandCCCost (liftedFn (orFn n) (M ^ 5)) (1 / 3) c →
      C * (Nat.log 2 (n * M ^ 5) + 1) ^ p < c := by
    intro c hcc
    have hlb := randCC_lifted_or_lb hn hM hcc
    have hM_lt : M < 2 ^ (2 * r + 32) := by
      dsimp only [M, n]
      have h144 : 144 < 2 ^ 8 := by decide
      have hn2 : (2 ^ r) ^ 2 = 2 ^ (2 * r) := by rw [← Nat.pow_mul, Nat.mul_comm]
      rw [hn2]
      calc 2 ^ 24 * 2 ^ (2 * r) * 144
          < 2 ^ 24 * 2 ^ (2 * r) * 2 ^ 8 :=
            Nat.mul_lt_mul_of_pos_left h144 (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
        _ = 2 ^ (2 * r + 32) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hkm_lt : n * M ^ 5 < 2 ^ (11 * r + 160) := by
      have hM5 : M ^ 5 < (2 ^ (2 * r + 32)) ^ 5 := Nat.pow_lt_pow_left hM_lt (by decide)
      rw [← Nat.pow_mul] at hM5
      calc n * M ^ 5
          < 2 ^ r * 2 ^ ((2 * r + 32) * 5) := Nat.mul_lt_mul_of_pos_left hM5 (Nat.pow_pos (by decide))
        _ = 2 ^ (11 * r + 160) := by rw [← Nat.pow_add]; congr 1; omega
    have hlog_k : Nat.log 2 (n * M ^ 5) + 1 ≤ 180 * (r + 1) := by
      have hlt : Nat.log 2 (n * M ^ 5) < 11 * r + 160 := by
        by_contra hge
        have hpos : 0 < n * M ^ 5 := Nat.mul_pos hn (Nat.pow_pos (by dsimp only [M]; positivity))
        have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 11 * r + 160 ≤ Nat.log 2 (n * M ^ 5))).trans
          (Nat.pow_log_le_self 2 (by omega))
        omega
      omega
    have hlogM5_ge1 : 1 ≤ Nat.log 2 (M ^ 5) := by
      have hM2 : 2 ≤ M ^ 5 := by
        have h24 : 2 ≤ M := by dsimp only [M]; have : 1 ≤ n ^ 2 := Nat.pow_pos hn; nlinarith
        exact Nat.le_trans h24 (Nat.le_self_pow (by decide) M)
      by_contra h0
      have hle : Nat.log 2 (M ^ 5) + 1 ≤ 1 := by omega
      have hlt := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M ^ 5)).trans_le
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
      omega
    have hpow_k : (Nat.log 2 (n * M ^ 5) + 1) ^ p ≤ 180 ^ p * (r + 1) ^ p := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hlog_k p
    have hstrict : 26244 * (C * (Nat.log 2 (n * M ^ 5) + 1) ^ p) < n * Nat.log 2 (M ^ 5) := by
      have h1 : 26244 * (C * (Nat.log 2 (n * M ^ 5) + 1) ^ p) ≤
          26244 * (C + 1) * 180 ^ p * (r + 1) ^ p := by
        have hC : C ≤ C + 1 := Nat.le_succ C
        calc 26244 * (C * (Nat.log 2 (n * M ^ 5) + 1) ^ p)
            ≤ 26244 * ((C + 1) * (180 ^ p * (r + 1) ^ p)) :=
              Nat.mul_le_mul_left 26244 (Nat.mul_le_mul hC hpow_k)
          _ = 26244 * (C + 1) * 180 ^ p * (r + 1) ^ p := by ring
      have h2 : n ≤ n * Nat.log 2 (M ^ 5) := Nat.le_mul_of_pos_right n hlogM5_ge1
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le hr h2)
    have hlt_c : 26244 * (C * (Nat.log 2 (n * M ^ 5) + 1) ^ p) < 26244 * c :=
      Nat.lt_of_lt_of_le hstrict hlb
    exact Nat.lt_of_mul_lt_mul_left hlt_c
  exact ⟨n, M ^ 5, n * M ^ 5, lifted_or_nondetOneCover n (M ^ 5), hmain,
    fun c h1 => hmain c (hasRandCCCost_of_oneSided (by norm_num) h1)⟩

/-! ## Section 5: Unconditional Total-Function Polynomial `P^{cc}` vs. `BPP^{cc}` Separation -/

/-- The 3-bit majority Boolean function `MAJ_3(z_0, z_1, z_2)`. -/
def maj3 (z : Assignment 3) : Bool :=
  (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2)

/-- Exhaustive kernel-verified decision-tree depth lower bound `3 ≤ subcubeMinDT 3 maj3 ...`. -/
theorem maj3_minDT_ge :
    3 ≤ subcubeMinDT 3 maj3 (unfixedCount (fun _ : Fin 3 => false))
      (fun _ => false) (fun _ => false) := by
  decide

/-- Every deterministic decision tree computing `maj3` has depth at least `3`. -/
theorem maj3_dt_lb (T : QueryDT 3 Bool) (hT : dtComputeFn T maj3) : 3 ≤ dtDepth T :=
  Nat.le_trans maj3_minDT_ge
    (subcubeMinDT_le_dtDepth T (fun _ => false) (fun _ => false) fun x _ => hT x)

/-- Iterated 3-bit majority `MAJ_3^{(t + 1)}` on `3 ^ (t + 1)` Boolean variables via block
composition (`blockComposeFn`). -/
def iterMaj3 : (t : Nat) → Assignment (3 ^ (t + 1)) → Bool
  | 0 => maj3
  | t + 1 => blockComposeFn (iterMaj3 t) maj3

/-- **Deterministic Query Lower Bound for Iterated Majority (`iterMaj3_dt_lb`):**
Every deterministic decision tree computing `iterMaj3 t` has depth at least `3 ^ (t + 1)`. -/
theorem iterMaj3_dt_lb :
    ∀ (t : Nat) (T : QueryDT (3 ^ (t + 1)) Bool),
      dtComputeFn T (iterMaj3 t) → 3 ^ (t + 1) ≤ dtDepth T
  | 0, T, hT => maj3_dt_lb T hT
  | t + 1, T, hT => by
      obtain ⟨Tg, hTg, hmul⟩ := dtDepth_blockCompose_lb (by decide : 0 < 3)
        (iterMaj3 t) maj3 maj3_minDT_ge T hT
      have ih := iterMaj3_dt_lb t Tg hTg
      have h1 : 3 ^ (t + 1 + 1) ≤ 3 * dtDepth Tg := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left 3 ih
      exact Nat.le_trans h1 hmul

/-- Relabel all variable indices of a decision tree along `σ : Fin n → Fin m`. -/
def dtMapVars {n m : Nat} {α : Type} (σ : Fin n → Fin m) : QueryDT n α → QueryDT m α
  | .leaf o => .leaf o
  | .branch i ch => .branch (σ i) fun b => dtMapVars σ (ch b)

/-- Monadic substitution of decision trees at leaves: run `t`, then continue with `k (t.eval z)`. -/
def dtBind {m : Nat} {α β : Type} : QueryDT m α → (α → QueryDT m β) → QueryDT m β
  | .leaf o, k => k o
  | .branch i ch, k => .branch i fun b => dtBind (ch b) k

/-- Truncate a Boolean decision tree at query budget `B` (defaulting to `false` if exceeded). -/
def dtTruncate {n : Nat} : Nat → QueryDT n Bool → QueryDT n Bool
  | _, .leaf b => .leaf b
  | 0, .branch _ _ => .leaf false
  | B + 1, .branch i ch => .branch i fun b => dtTruncate B (ch b)

private theorem dtMapVars_spec {n m : Nat} {α : Type} (σ : Fin n → Fin m) :
    ∀ (t : QueryDT n α) (z : Assignment m),
      (dtMapVars σ t).eval z = t.eval (fun j => z (σ j)) ∧
      dtCost (dtMapVars σ t) z = dtCost t (fun j => z (σ j))
  | .leaf _, _ => ⟨rfl, rfl⟩
  | .branch i ch, z => by
      simp only [dtMapVars, PNP.QueryTFNP.QueryDT.eval, dtCost]
      have h := dtMapVars_spec σ (ch (z (σ i))) z
      exact ⟨h.1, by simp [h.2]⟩

private theorem dtBind_spec {m : Nat} {α β : Type} :
    ∀ (t : QueryDT m α) (k : α → QueryDT m β) (z : Assignment m),
      (dtBind t k).eval z = (k (t.eval z)).eval z ∧
      dtCost (dtBind t k) z = dtCost t z + dtCost (k (t.eval z)) z
  | .leaf o, k, z => by simp [dtBind, PNP.QueryTFNP.QueryDT.eval, dtCost]
  | .branch i ch, k, z => by
      simp only [dtBind, PNP.QueryTFNP.QueryDT.eval, dtCost]
      have h := dtBind_spec (ch (z i)) k z
      exact ⟨h.1, by simp [h.2, Nat.add_assoc]⟩

private theorem dtTruncate_depth_le {n : Nat} :
    ∀ (B : Nat) (t : QueryDT n Bool), dtDepth (dtTruncate B t) ≤ B
  | 0, .leaf _ => Nat.zero_le _
  | _ + 1, .leaf _ => Nat.zero_le _
  | 0, .branch _ _ => Nat.le_refl 0
  | B + 1, .branch _ ch => by
      simp only [dtTruncate, dtDepth]
      have hl := dtTruncate_depth_le B (ch false)
      have hr := dtTruncate_depth_le B (ch true)
      omega

private theorem dtTruncate_eval_eq_of_cost_le {n : Nat} :
    ∀ (B : Nat) (t : QueryDT n Bool) (z : Assignment n),
      dtCost t z ≤ B → (dtTruncate B t).eval z = t.eval z
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .leaf _, _, _ => rfl
  | 0, .branch _ _, z, hc => by simp [dtCost] at hc
  | B + 1, .branch i ch, z, hc => by
      simp only [dtTruncate, PNP.QueryTFNP.QueryDT.eval]
      simp only [dtCost] at hc
      exact dtTruncate_eval_eq_of_cost_le B (ch (z i)) z (by omega)

-- Binary branch helper for `QueryDT`.
private def dtBranch {n : Nat} {α : Type} (i : Fin n) (l r : QueryDT n α) : QueryDT n α :=
  .branch i fun b => if b then r else l

-- Decision tree computing `maj3` by querying `i`, then `j`, stopping if `z_i = z_j`, else
-- querying `k`.
private def maj3Tree (i j k : Fin 3) : QueryDT 3 Bool :=
  dtBranch i
    (dtBranch j (.leaf false) (dtBranch k (.leaf false) (.leaf true)))
    (dtBranch j (dtBranch k (.leaf false) (.leaf true)) (.leaf true))

/-- Zero-error (Las Vegas) randomized decision tree for `maj3`: chooses one of the 3 cyclic
variable orderings uniformly at random, achieving expected query cost at most `8 / 3` on every
input. -/
noncomputable def maj3LasVegas : RandDT 3 Bool where
  entries :=
    [ ((1 / 3 : ℝ), maj3Tree 0 1 2),
      ((1 / 3 : ℝ), maj3Tree 1 2 0),
      ((1 / 3 : ℝ), maj3Tree 2 0 1) ]
  nonneg e he := by
    rcases List.mem_cons.mp he with rfl | h1
    · norm_num
    · rcases List.mem_cons.mp h1 with rfl | h2
      · norm_num
      · rcases List.mem_singleton.mp h2 with rfl; norm_num
  sum_one := by norm_num

private theorem maj3LasVegas_spec (z : Assignment 3) :
    (∀ e ∈ maj3LasVegas.entries, e.2.eval z = maj3 z) ∧
    maj3LasVegas.expect (fun t => (dtCost t z : ℝ)) ≤ 8 / 3 := by
  have hz : ∀ (b0 b1 b2 : Bool),
      let z' : Assignment 3 := fun i =>
        match i.val with
        | 0 => b0
        | 1 => b1
        | _ => b2
      ((maj3Tree 0 1 2).eval z' = maj3 z' ∧
       (maj3Tree 1 2 0).eval z' = maj3 z' ∧
       (maj3Tree 2 0 1).eval z' = maj3 z') ∧
      dtCost (maj3Tree 0 1 2) z' + dtCost (maj3Tree 1 2 0) z' + dtCost (maj3Tree 2 0 1) z' ≤ 8 := by
    decide
  have hzeq : z = (fun i : Fin 3 => match i.val with | 0 => z 0 | 1 => z 1 | _ => z 2) := by
    funext i; fin_cases i <;> rfl
  obtain ⟨⟨he0, he1, he2⟩, hcost⟩ := hz (z 0) (z 1) (z 2)
  rw [← hzeq] at he0 he1 he2 hcost
  refine ⟨fun e he => ?_, ?_⟩
  · rcases List.mem_cons.mp he with rfl | h1
    · exact he0
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact he1
      · rcases List.mem_singleton.mp h2 with rfl; exact he2
  · dsimp only [FinDist.expect, maj3LasVegas]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hcast : (dtCost (maj3Tree 0 1 2) z : ℝ) + (dtCost (maj3Tree 1 2 0) z : ℝ) +
        (dtCost (maj3Tree 2 0 1) z : ℝ) ≤ 8 := by exact_mod_cast hcost
    linarith

-- Compose a single outer decision tree `t : QueryDT k Bool` with a zero-error inner randomized
-- decision tree `Th : RandDT n Bool`, producing a randomized tree on `k * n` variables.
private noncomputable def composeTreeRandDT {k n : Nat} (Th : RandDT n Bool) :
    QueryDT k Bool → RandDT (k * n) Bool
  | .leaf b => FinDist.pure (.leaf b)
  | .branch i ch =>
      let L := composeTreeRandDT Th (ch false)
      let R := composeTreeRandDT Th (ch true)
      FinDist.map
        (fun p : QueryDT n Bool × (QueryDT (k * n) Bool × QueryDT (k * n) Bool) =>
          dtBind (dtMapVars (blockIdx i) p.1) (fun b => if b then p.2.2 else p.2.1))
        (Th.prod (L.prod R))

private theorem composeTreeRandDT_spec {k n : Nat} {h : Assignment n → Bool} {Ch : ℝ}
    (Th : RandDT n Bool) (hCh : 0 ≤ Ch)
    (hTh_zero : ∀ e ∈ Th.entries, ∀ w : Assignment n, e.2.eval w = h w)
    (hTh_cost : ∀ w : Assignment n, Th.expect (fun th => (dtCost th w : ℝ)) ≤ Ch) :
    ∀ (t : QueryDT k Bool) (z : Assignment (k * n)),
      let hZ : Assignment k := fun i => h (fun j => z (blockIdx i j))
      (∀ e ∈ (composeTreeRandDT Th t).entries, e.2.eval z = t.eval hZ) ∧
      (composeTreeRandDT Th t).expect (fun tr => (dtCost tr z : ℝ)) ≤ (dtCost t hZ : ℝ) * Ch
  | .leaf b, z => by
      refine ⟨fun e he => ?_, ?_⟩
      · simp only [composeTreeRandDT, FinDist.pure, List.mem_singleton] at he
        subst he; rfl
      · simp [composeTreeRandDT, FinDist.expect_pure, dtCost]
  | .branch i ch, z => by
      intro hZ
      have ihL := composeTreeRandDT_spec Th hCh hTh_zero hTh_cost (ch false) z
      have ihR := composeTreeRandDT_spec Th hCh hTh_zero hTh_cost (ch true) z
      let L := composeTreeRandDT Th (ch false)
      let R := composeTreeRandDT Th (ch true)
      refine ⟨fun e he => ?_, ?_⟩
      · dsimp only [composeTreeRandDT, FinDist.map, FinDist.prod] at he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        obtain ⟨e1, he1, hmap1⟩ := List.mem_flatMap.mp hp
        obtain ⟨e2, he2, heq1⟩ := List.mem_map.mp hmap1
        obtain ⟨el, hel, hmap2⟩ := List.mem_flatMap.mp he2
        obtain ⟨er, her, heq2⟩ := List.mem_map.mp hmap2
        rw [← heq1, ← heq2]
        dsimp only
        rw [(dtBind_spec _ _ z).1, (dtMapVars_spec (blockIdx i) e1.2 z).1,
          hTh_zero e1 he1 (fun j => z (blockIdx i j))]
        simp only [PNP.QueryTFNP.QueryDT.eval]
        have hzi_eq : h (fun j => z (blockIdx i j)) = hZ i := rfl
        rw [hzi_eq]
        cases hZ i with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ihL.1 el hel
        | true => simp only [↓reduceIte]; exact ihR.1 er her
      · dsimp only [composeTreeRandDT]
        rw [FinDist.expect_map, FinDist.expect_prod]
        have hstep : ∀ e1 ∈ Th.entries,
            (L.prod R).expect (fun lr =>
              (dtCost (dtBind (dtMapVars (blockIdx i) e1.2) (fun b => if b then lr.2 else lr.1)) z : ℝ)) =
            (dtCost e1.2 (fun j => z (blockIdx i j)) : ℝ) +
              (if hZ i then R.expect (fun tr => (dtCost tr z : ℝ))
                else L.expect (fun tl => (dtCost tl z : ℝ))) := fun e1 he1 => by
          have hpt : ∀ e2 ∈ (L.prod R).entries,
              (dtCost (dtBind (dtMapVars (blockIdx i) e1.2)
                (fun b => if b then e2.2.2 else e2.2.1)) z : ℝ) =
              (dtCost e1.2 (fun j => z (blockIdx i j)) : ℝ) +
                (if hZ i then (dtCost e2.2.2 z : ℝ) else (dtCost e2.2.1 z : ℝ)) := fun e2 _ => by
            rw [(dtBind_spec _ _ z).2, (dtMapVars_spec (blockIdx i) e1.2 z).1,
              (dtMapVars_spec (blockIdx i) e1.2 z).2,
              hTh_zero e1 he1 (fun j => z (blockIdx i j))]
            have hzi_eq : h (fun j => z (blockIdx i j)) = hZ i := rfl
            rw [hzi_eq]
            push_cast
            cases hZ i <;> simp
          rw [(L.prod R).expect_congr
            (g := fun lr => (dtCost e1.2 (fun j => z (blockIdx i j)) : ℝ) +
              (if hZ i then (dtCost lr.2 z : ℝ) else (dtCost lr.1 z : ℝ))) hpt]
          have hadd : ∀ (d : FinDist (QueryDT (k * n) Bool × QueryDT (k * n) Bool))
              (c : ℝ) (g : QueryDT (k * n) Bool × QueryDT (k * n) Bool → ℝ),
              d.expect (fun x => c + g x) = c + d.expect g := fun d c g => by
            have hlin : ∀ (Ls : List (ℝ × (QueryDT (k * n) Bool × QueryDT (k * n) Bool))),
                (Ls.map fun e => e.1 * (c + g e.2)).sum =
                (Ls.map Prod.fst).sum * c + (Ls.map fun e => e.1 * g e.2).sum := fun Ls => by
              induction Ls with
              | nil => simp
              | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
            dsimp only [FinDist.expect]; rw [hlin, d.sum_one, one_mul]
          rw [hadd]
          congr 1
          cases hZ i with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [FinDist.expect_prod]
              have h1 : ∀ eL ∈ L.entries, R.expect (fun _ => (dtCost eL.2 z : ℝ)) = (dtCost eL.2 z : ℝ) :=
                fun eL _ => R.expect_const _
              exact L.expect_congr h1
          | true =>
              simp only [↓reduceIte]
              rw [FinDist.expect_prod]
              dsimp only
              exact L.expect_const _
        rw [Th.expect_congr
          (g := fun th => (dtCost th (fun j => z (blockIdx i j)) : ℝ) +
            (if hZ i then R.expect (fun tr => (dtCost tr z : ℝ))
              else L.expect (fun tl => (dtCost tl z : ℝ)))) hstep]
        have haddTh : ∀ (c : ℝ) (g : QueryDT n Bool → ℝ),
            Th.expect (fun x => g x + c) = Th.expect g + c := fun c g => by
          have hlin : ∀ (Ls : List (ℝ × QueryDT n Bool)),
              (Ls.map fun e => e.1 * (g e.2 + c)).sum =
              (Ls.map fun e => e.1 * g e.2).sum + (Ls.map Prod.fst).sum * c := fun Ls => by
            induction Ls with
            | nil => simp
            | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
          dsimp only [FinDist.expect]; rw [hlin, Th.sum_one, one_mul]
        rw [haddTh]
        have h1 := hTh_cost (fun j => z (blockIdx i j))
        simp only [dtCost]
        cases hzi : hZ i with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            have h2 := ihL.2; nlinarith
        | true =>
            simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
            have h2 := ihR.2; nlinarith

-- Block composition of two zero-error randomized decision trees `Tg` and `Th`.
private noncomputable def blockComposeRandDT {k n : Nat}
    (Tg : RandDT k Bool) (Th : RandDT n Bool) : RandDT (k * n) Bool :=
  FinDist.mix (Tg.entries.map fun e => (e.1, composeTreeRandDT Th e.2))
    (fun e he => by obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he; exact Tg.nonneg e0 he0)
    (by rw [List.map_map]; exact Tg.sum_one)

private theorem blockComposeRandDT_spec {k n : Nat} {g : Assignment k → Bool}
    {h : Assignment n → Bool} {Cg Ch : ℝ}
    (Tg : RandDT k Bool) (Th : RandDT n Bool) (hCh : 0 ≤ Ch)
    (hTg_zero : ∀ e ∈ Tg.entries, ∀ w : Assignment k, e.2.eval w = g w)
    (hTg_cost : ∀ w : Assignment k, Tg.expect (fun tg => (dtCost tg w : ℝ)) ≤ Cg)
    (hTh_zero : ∀ e ∈ Th.entries, ∀ w : Assignment n, e.2.eval w = h w)
    (hTh_cost : ∀ w : Assignment n, Th.expect (fun th => (dtCost th w : ℝ)) ≤ Ch)
    (z : Assignment (k * n)) :
    (∀ e ∈ (blockComposeRandDT Tg Th).entries, e.2.eval z = blockComposeFn g h z) ∧
    (blockComposeRandDT Tg Th).expect (fun tr => (dtCost tr z : ℝ)) ≤ Cg * Ch := by
  let hZ : Assignment k := fun i => h (fun j => z (blockIdx i j))
  refine ⟨fun e he => ?_, ?_⟩
  · dsimp only [blockComposeRandDT, FinDist.mix] at he
    obtain ⟨w, hw, hmap⟩ := List.mem_flatMap.mp he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hmap
    obtain ⟨eg, heg, rfl⟩ := List.mem_map.mp hw
    rw [(composeTreeRandDT_spec Th hCh hTh_zero hTh_cost eg.2 z).1 e' he', hTg_zero eg heg hZ]
    rfl
  · dsimp only [blockComposeRandDT]
    rw [FinDist.expect_mix, List.map_map]
    dsimp only [Function.comp_def]
    have hpt : ∀ e ∈ Tg.entries,
        (composeTreeRandDT Th e.2).expect (fun tr => (dtCost tr z : ℝ)) ≤
          (dtCost e.2 hZ : ℝ) * Ch := fun e _ =>
      (composeTreeRandDT_spec Th hCh hTh_zero hTh_cost e.2 z).2
    have hle := Tg.expect_le_expect
      (f := fun tg => (composeTreeRandDT Th tg).expect (fun tr => (dtCost tr z : ℝ)))
      (g := fun tg => (dtCost tg hZ : ℝ) * Ch) hpt
    have hpull : Tg.expect (fun tg => (dtCost tg hZ : ℝ) * Ch) =
        Ch * Tg.expect (fun tg => (dtCost tg hZ : ℝ)) := by
      rw [← Tg.expect_const_mul]
      exact Tg.expect_congr fun _ _ => mul_comm _ _
    have h1 : (Tg.entries.map fun e => e.1 *
        (composeTreeRandDT Th e.2).expect (fun tr => (dtCost tr z : ℝ))).sum ≤
        Ch * Tg.expect (fun tg => (dtCost tg hZ : ℝ)) := by
      rw [← hpull]; exact hle
    have h2 := mul_le_mul_of_nonneg_left (hTg_cost hZ) hCh
    linarith

/-- Zero-error (Las Vegas) randomized decision tree for `iterMaj3 t`, with expected query cost at
most `(8 / 3) ^ (t + 1)` on every input. -/
noncomputable def iterMaj3LasVegas : (t : Nat) → RandDT (3 ^ (t + 1)) Bool
  | 0 => maj3LasVegas
  | t + 1 => blockComposeRandDT (iterMaj3LasVegas t) maj3LasVegas

/-- **Las Vegas Expected Query Upper Bound for `iterMaj3 t` (`iterMaj3LasVegas_spec`):**
`iterMaj3LasVegas t` computes `iterMaj3 t` with zero error on every input and expected query cost
at most `(8 / 3) ^ (t + 1)`. -/
theorem iterMaj3LasVegas_spec :
    ∀ (t : Nat) (z : Assignment (3 ^ (t + 1))),
      (∀ e ∈ (iterMaj3LasVegas t).entries, e.2.eval z = iterMaj3 t z) ∧
      (iterMaj3LasVegas t).expect (fun tr => (dtCost tr z : ℝ)) ≤ (8 / 3 : ℝ) ^ (t + 1)
  | 0, z => by
      have h := maj3LasVegas_spec z
      exact ⟨h.1, le_trans h.2 (by norm_num)⟩
  | t + 1, z => by
      have h := blockComposeRandDT_spec (iterMaj3LasVegas t) maj3LasVegas (by norm_num)
        (fun e he w => (iterMaj3LasVegas_spec t w).1 e he)
        (fun w => (iterMaj3LasVegas_spec t w).2)
        (fun e he w => (maj3LasVegas_spec w).1 e he)
        (fun w => (maj3LasVegas_spec w).2) z
      exact ⟨h.1, le_trans h.2 (le_of_eq (pow_succ (8 / 3 : ℝ) (t + 1)).symm)⟩

/-- **Bounded-Error `1/3` Randomized Query Upper Bound for `iterMaj3 t` (`iterMaj3_randDT_ub`):**
Truncating `iterMaj3LasVegas t` at depth `B = 3 * 8 ^ (t + 1) / 3 ^ (t + 1) + 1` yields a
worst-case depth-`B` randomized decision tree computing `iterMaj3 t` with error at most `1 / 3`
on every input (by Markov's inequality). -/
theorem iterMaj3_randDT_ub (t : Nat) :
    HasRandDTDepth (iterMaj3 t) (1 / 3) (3 * 8 ^ (t + 1) / 3 ^ (t + 1) + 1) := by
  let B : Nat := 3 * 8 ^ (t + 1) / 3 ^ (t + 1) + 1
  let T : RandDT (3 ^ (t + 1)) Bool := FinDist.map (dtTruncate B) (iterMaj3LasVegas t)
  refine ⟨T, ?_, fun z => ?_⟩
  · refine RandDT.depth_le_of_all T B fun e he => ?_
    obtain ⟨e0, _, rfl⟩ := List.mem_map.mp he
    exact dtTruncate_depth_le B e0.2
  · have hspec := iterMaj3LasVegas_spec t z
    have hBgt : 3 * (8 / 3 : ℝ) ^ (t + 1) < (B : ℝ) := by
      have hnat : 3 * 8 ^ (t + 1) < B * 3 ^ (t + 1) := by
        dsimp only [B]
        have hpos : 0 < 3 ^ (t + 1) := Nat.pow_pos (by decide)
        have hdm := Nat.div_add_mod (3 * 8 ^ (t + 1)) (3 ^ (t + 1))
        have hmlt := Nat.mod_lt (3 * 8 ^ (t + 1)) hpos
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (3 * 8 ^ (t + 1) / 3 ^ (t + 1))]
        omega
      have hcast : 3 * (8 : ℝ) ^ (t + 1) < (B : ℝ) * (3 : ℝ) ^ (t + 1) := by exact_mod_cast hnat
      rw [div_pow, mul_div_assoc', div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3) _)]
      exact hcast
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    dsimp only [RandDT.fnErrProb, T]
    rw [FinDist.expect_map]
    have hpt : ∀ e ∈ (iterMaj3LasVegas t).entries,
        (if (dtTruncate B e.2).eval z = iterMaj3 t z then (0 : ℝ) else 1) ≤
          (dtCost e.2 z : ℝ) / (B : ℝ) := fun e he => by
      by_cases hc : dtCost e.2 z ≤ B
      · rw [dtTruncate_eval_eq_of_cost_le B e.2 z hc, hspec.1 e he]
        simp only [↓reduceIte]
        exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hBpos)
      · have hgt : B < dtCost e.2 z := by omega
        have h1 : (1 : ℝ) ≤ (dtCost e.2 z : ℝ) / (B : ℝ) := by
          rw [one_le_div hBpos]; exact Nat.cast_le.mpr (Nat.le_of_lt hgt)
        split_ifs
        · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hBpos)
        · exact h1
    have hle := (iterMaj3LasVegas t).expect_le_expect
      (f := fun tr => if (dtTruncate B tr).eval z = iterMaj3 t z then (0 : ℝ) else 1)
      (g := fun tr => (dtCost tr z : ℝ) / (B : ℝ)) hpt
    have hpull : (iterMaj3LasVegas t).expect (fun tr => (dtCost tr z : ℝ) / (B : ℝ)) =
        (B : ℝ)⁻¹ * (iterMaj3LasVegas t).expect (fun tr => (dtCost tr z : ℝ)) := by
      rw [← (iterMaj3LasVegas t).expect_const_mul]
      exact (iterMaj3LasVegas t).expect_congr fun _ _ => by rw [div_eq_mul_inv, mul_comm]
    rw [hpull] at hle
    have hmarkov : (B : ℝ)⁻¹ * (iterMaj3LasVegas t).expect (fun tr => (dtCost tr z : ℝ)) ≤ 1 / 3 := by
      rw [inv_mul_eq_div, div_le_iff₀ hBpos]
      linarith [hspec.2]
    have hcongr : (iterMaj3LasVegas t).expect
        (fun tr => @ite ℝ ((dtTruncate B tr).eval z = iterMaj3 t z) (Classical.propDecidable _) 0 1) =
        (iterMaj3LasVegas t).expect
          (fun tr => if (dtTruncate B tr).eval z = iterMaj3 t z then (0 : ℝ) else 1) :=
      (iterMaj3LasVegas t).expect_congr fun _ _ => by split_ifs <;> rfl
    exact le_trans (le_of_eq hcongr) (le_trans hle hmarkov)

/-- **Unconditional Total-Function Polynomial `P^{cc}` vs. `BPP^{cc}` Separation
(`total_fn_p_vs_bpp_cc_poly_separation`):**
For every constant `C : Nat`, there exists a total Boolean function `F = iterMaj3 t ∘ Ind_m^n` and
a randomized communication cost `c_rand` such that `F` has a `1/3`-error public-coin randomized
protocol of cost `≤ c_rand` while **every** deterministic communication protocol `π` computing
`F` satisfies `(C * (c_rand + 1)) ^ 10 < π.ccCost ^ 9`
(`D^{cc}(F) = Ω((R_{1/3}^{cc}(F))^{10/9})`). -/
theorem total_fn_p_vs_bpp_cc_poly_separation (C : Nat) :
    ∃ (n m c_rand : Nat) (f : Assignment n → Bool),
      HasRandCCCost (liftedFn f m) (1 / 3) c_rand ∧
      ∀ (π : DetCommProtocol (XDom n m) (YDom n m) Bool),
        π.ComputesFn (liftedFn f m) → (C * (c_rand + 1)) ^ 10 < π.ccCost ^ 9 := by
  -- Use `2 * 8 ^ 90 < 3 ^ 171`, i.e., every 9 levels of `iterMaj3` gain a factor of `> 2`
  -- between `3 ^ (19 * k)` and `8 ^ (10 * k)`!
  have hbase : 2 * 8 ^ 90 < 3 ^ 171 := by decide
  let K : Nat := (C + 1) ^ 10 * 12 ^ 9 * 16 ^ 10 * 150
  obtain ⟨s, hs⟩ := pow_log_gt_poly 1 K
  have hs1 : 1 ≤ s := by
    by_contra h0; have : s = 0 := by omega
    rw [this] at hs
    have hKpos : 0 < K := by dsimp only [K]; positivity
    simp at hs; omega
  let t : Nat := 9 * s - 1
  have ht1 : t + 1 = 9 * s := by omega
  let n : Nat := 3 ^ (t + 1)
  have hn : 1 ≤ n := Nat.pow_pos (by decide)
  let M : Nat := 256 * n
  have hM : 256 * n ≤ M := Nat.le_refl _
  have hm : 0 < M ^ 5 := Nat.pow_pos (by dsimp only [M]; positivity)
  let d_rand : Nat := 3 * 8 ^ (t + 1) / 3 ^ (t + 1) + 1
  let c_rand : Nat := d_rand * (Nat.log 2 (M ^ 5) + 2)
  refine ⟨n, M ^ 5, c_rand, iterMaj3 t, (randCC_lifting_upper_bound hm (iterMaj3_randDT_ub t)).2, ?_⟩
  intro π hπ
  obtain ⟨d_det, ⟨Td, hTd_le, hTd_comp⟩, _, hmul5⟩ :=
    gpw_lifting_bool_fn hn hM ⟨π, Nat.le_refl _, hπ⟩
  have hdet_lb : n ≤ d_det := Nat.le_trans (iterMaj3_dt_lb t Td hTd_comp) hTd_le
  have hcc_lb : n * Nat.log 2 (M ^ 5) ≤ 12 * π.ccCost :=
    Nat.le_trans (Nat.mul_le_mul_right _ hdet_lb) hmul5
  -- Upper bound `Nat.log 2 (M ^ 5)` and lower bound `Nat.log 2 (M ^ 5) ≥ 2`.
  let L : Nat := Nat.log 2 (M ^ 5)
  have hL_ge2 : 2 ≤ L := by
    have hM5 : 4 ≤ M ^ 5 := by
      have : 4 ≤ M := by dsimp only [M]; omega
      exact Nat.le_trans this (Nat.le_self_pow (by decide) M)
    by_contra hlt
    have hle : L + 1 ≤ 2 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M ^ 5)).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    omega
  have hL_ub : L ≤ 150 * (s + 1) := by
    have h3le4 : n ≤ 2 ^ (2 * (t + 1)) := by
      dsimp only [n]
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) (t + 1)
    have hM_le : M ≤ 2 ^ (18 * s + 8) := by
      dsimp only [M]
      calc 256 * n ≤ 2 ^ 8 * 2 ^ (2 * (t + 1)) := Nat.mul_le_mul_left 256 h3le4
        _ = 2 ^ (18 * s + 8) := by rw [← Nat.pow_add, ht1]; congr 1; omega
    have hM5_lt : M ^ 5 < 2 ^ (90 * s + 41) := by
      have h1 : M ^ 5 ≤ (2 ^ (18 * s + 8)) ^ 5 := Nat.pow_le_pow_left hM_le 5
      rw [← Nat.pow_mul] at h1
      have h2 : 2 ^ ((18 * s + 8) * 5) < 2 ^ (90 * s + 41) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      exact Nat.lt_of_le_of_lt h1 h2
    have hL_lt : L < 90 * s + 41 := by
      by_contra hge
      have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 90 * s + 41 ≤ L)).trans
        (Nat.pow_log_le_self 2 (by omega))
      omega
    omega
  -- Bound `n * (c_rand + 1) ≤ 16 * 8 ^ (t + 1) * L`.
  have hcrand_n : n * (c_rand + 1) ≤ 16 * 8 ^ (t + 1) * L := by
    have hd_n : n * d_rand ≤ 4 * 8 ^ (t + 1) := by
      dsimp only [n, d_rand]
      have hdm := Nat.div_mul_le_self (3 * 8 ^ (t + 1)) (3 ^ (t + 1))
      have h3le8 : 3 ^ (t + 1) ≤ 8 ^ (t + 1) := Nat.pow_le_pow_left (by decide) _
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (3 ^ (t + 1))]
      omega
    have hL2 : L + 2 ≤ 2 * L := by omega
    have h1 : c_rand + 1 ≤ 2 * (d_rand * (L + 2)) := by
      have hd1 : 1 ≤ d_rand := Nat.succ_pos _
      have hpos : 1 ≤ d_rand * (L + 2) := Nat.mul_pos hd1 (by omega)
      change d_rand * (L + 2) + 1 ≤ 2 * (d_rand * (L + 2))
      omega
    calc n * (c_rand + 1)
        ≤ n * (2 * (d_rand * (L + 2))) := Nat.mul_le_mul_left n h1
      _ ≤ n * (2 * (d_rand * (2 * L))) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d_rand hL2))
      _ = 4 * (n * d_rand) * L := by ring
      _ ≤ 4 * (4 * 8 ^ (t + 1)) * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 4 hd_n)
      _ = 16 * 8 ^ (t + 1) * L := by ring
  -- Compare `(n * 12)^9 * (C * (c_rand + 1))^10` vs `(n * 12)^9 * π.ccCost^9` — even simpler:
  -- multiply both sides of `(C * (c_rand + 1))^10 < π.ccCost^9` by `n^10 * 12^9 * L^9`!
  have hscale_pos : 0 < n ^ 10 * 12 ^ 9 := Nat.mul_pos (Nat.pow_pos hn) (by decide)
  have hmul_strict : (n ^ 10 * 12 ^ 9) * (C * (c_rand + 1)) ^ 10 < (n ^ 10 * 12 ^ 9) * π.ccCost ^ 9 := by
    have hL9_pos : 0 < L ^ 9 := Nat.pow_pos (by omega)
    have hpow_gain : 2 ^ s * 8 ^ (10 * (t + 1)) ≤ 3 ^ (19 * (t + 1)) := by
      rw [ht1]
      have h1 : (2 * 8 ^ 90) ^ s ≤ (3 ^ 171) ^ s := Nat.pow_le_pow_left (Nat.le_of_lt hbase) s
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
      simpa only [show 90 * s = 10 * (9 * s) by ring, show 171 * s = 19 * (9 * s) by ring] using h1
    have hLHS : (n ^ 10 * 12 ^ 9) * (C * (c_rand + 1)) ^ 10 ≤
        K * (s + 1) * 8 ^ (10 * (t + 1)) * L ^ 9 := by
      have h1 : (n ^ 10 * 12 ^ 9) * (C * (c_rand + 1)) ^ 10 =
          C ^ 10 * 12 ^ 9 * (n * (c_rand + 1)) ^ 10 := by ring
      rw [h1]
      have h2 : (n * (c_rand + 1)) ^ 10 ≤ (16 * 8 ^ (t + 1) * L) ^ 10 := Nat.pow_le_pow_left hcrand_n 10
      have h3 : (16 * 8 ^ (t + 1) * L) ^ 10 = 16 ^ 10 * 8 ^ (10 * (t + 1)) * L * L ^ 9 := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (t + 1) 10]
        have hL10 : L ^ 10 = L * L ^ 9 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hL10]; ring
      rw [h3] at h2
      have hC_le : C ^ 10 ≤ (C + 1) ^ 10 := Nat.pow_le_pow_left (Nat.le_succ C) 10
      calc C ^ 10 * 12 ^ 9 * (n * (c_rand + 1)) ^ 10
          ≤ (C + 1) ^ 10 * 12 ^ 9 * (16 ^ 10 * 8 ^ (10 * (t + 1)) * L * L ^ 9) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hC_le) h2
        _ = ((C + 1) ^ 10 * 12 ^ 9 * 16 ^ 10) * L * 8 ^ (10 * (t + 1)) * L ^ 9 := by ring
        _ ≤ ((C + 1) ^ 10 * 12 ^ 9 * 16 ^ 10) * (150 * (s + 1)) * 8 ^ (10 * (t + 1)) * L ^ 9 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL_ub))
        _ = K * (s + 1) * 8 ^ (10 * (t + 1)) * L ^ 9 := by dsimp only [K]; ring
    have hMID : K * (s + 1) * 8 ^ (10 * (t + 1)) * L ^ 9 < 3 ^ (19 * (t + 1)) * L ^ 9 := by
      have h1 : K * (s + 1) < 2 ^ s := by simpa only [pow_one] using hs
      have h2 : K * (s + 1) * 8 ^ (10 * (t + 1)) < 2 ^ s * 8 ^ (10 * (t + 1)) :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le h2 hpow_gain) hL9_pos
    have hRHS : 3 ^ (19 * (t + 1)) * L ^ 9 ≤ (n ^ 10 * 12 ^ 9) * π.ccCost ^ 9 := by
      have h1 : (n * L) ^ 9 ≤ (12 * π.ccCost) ^ 9 := Nat.pow_le_pow_left hcc_lb 9
      have h2 : n ^ 10 * (n * L) ^ 9 ≤ n ^ 10 * (12 * π.ccCost) ^ 9 := Nat.mul_le_mul_left _ h1
      have hLhs_eq : n ^ 10 * (n * L) ^ 9 = 3 ^ (19 * (t + 1)) * L ^ 9 := by
        dsimp only [n]
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
        congr 2; ring
      have hRhs_eq : n ^ 10 * (12 * π.ccCost) ^ 9 = (n ^ 10 * 12 ^ 9) * π.ccCost ^ 9 := by
        rw [Nat.mul_pow]; ring
      rwa [hLhs_eq, hRhs_eq] at h2
    exact Nat.lt_of_le_of_lt hLHS (Nat.lt_of_lt_of_le hMID hRHS)
  exact Nat.lt_of_mul_lt_mul_left hmul_strict

end PNP.GPWRandomizedSeparationsAndBounds
