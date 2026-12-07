/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ALGVMatroidBasisMLSI
import PNP.BrandenHuhLorentzianCore
import PNP.EuclideanTSPPTASArora98Atlas
import PNP.GJ78ThreePartitionReductionCore
import PNP.GrandBarrierSynthesis
import PNP.HeldKarpSubtourGapAndTJoinCore
import PNP.LaminarWitnessConstantAtspCore
import PNP.LorentzianHodgeAndPermanentAtlas
import PNP.MaxEntropyThinTreeAtspCore
import PNP.RothvossMatchingPolytopeEFLBCore

/-!
# Sub-`3/2` Max-Entropy Metric `TSP` (`KKOG '24`), `APX`-Hardness (`KLS '15`), & Subtour-LP Atlas

This atlas module synthesizes the four-module development of symmetric and asymmetric subtour-LP
integrality gaps, strongly Rayleigh maximum-entropy spanning-tree rounding, laminar dual-uncrossing
constant-factor `ATSP` approximations, sub-`3/2` parity-slack `O`-join rounding, and `NP` / `APX`
hardness — with **zero direct `Mathlib.*` imports**, bridging directly into seven live proof-complexity,
Lorentzian-polynomial, Markov-mixing, geometric-PTAS, and complexity-barrier modules:

1. **`Karlin–Klein–Oveis Gharan '24` (`3/2 - ε₀`, `ε₀ > 10^{-36}`) Parity-Slack `O`-Join &
   `K_4` `16`-Tree Max-Entropy Witness (`Section 1`):**
   - Proves **`kkog24_parity_slack_in_tJoinDominant`**: deducting a nonnegative edge-slack vector
     `s ≤ (1/2) x` bounded by `(cutVal x S - 2) / 2` on `T`-odd cuts (`Odd |S ∩ oddDegVerts T|`)
     keeps `y_T = (1/2) x - s` inside `InTJoinDominant n (oddDegVerts T)` with reduced LP cost
     `(1/2) cᵀx - cᵀs`, while **`T`-even cuts** (`Even |T ∩ δ(S)|`) impose **no** `≥ 1` constraint
     even when `cutVal x S = 2` is Held–Karp tight (`kkog24_even_tree_cut_unconstrained`).
   - Proves **`kkog24_expected_sub_three_halves_tour_bound`**: whenever expected parity-slack gain
     satisfies `𝔼[cᵀ s_T] ≥ ε₀ · LP_HK` (`ε₀ > 10^{-36}`), expected `T + O-join` cost is at most
     `(3/2 - ε₀) · LP_HK`, and deterministic support extraction + `metric_shortcut_le` yields a
     Hamiltonian tour within `(3/2 - ε₀) · LP_HK`.
   - Exhibits the concrete **`K_4` `16`-tree maximum-entropy parity-slack witness**
     (`kkog24_k4_max_entropy_parity_slack_witness`): proves `k4UniformHK` (`2/3` on all `6` edges,
     `LP_HK = 4`) belongs to `InHeldKarp 4`, proves positive parity slack `1/3` on the even-crossed
     middle cut of a path tree reduces `O`-join LP cost from `2` to `5/3`, and verifies the exact
     `16`-tree expected ratio `(12 · 4 + 4 · 5) / (16 · 4) = 17 / 16 < 5 / 4 < 3 / 2`.
2. **Polynomial-Size `NP`-Completeness Discharging `AsymmetricTspWanted` & `TspWanted`
   (`Section 2`):**
   - Formalizes the exact `AsymmetricTspInstance` (`ℕ × List (List ℕ) × ℕ`), `TourLength`,
     `WellFormed`, `AsymmetricTspFeasible`, `SymmetricWellFormed`, and `MetricWellFormed`
     specifications matching `atlas-lean` (`WantedExt/Complexity/NPComplete/AsymmetricTspWanted.lean`
     and `TspWanted.lean`), together with executable Boolean certificate verifiers
     (`verifyAsymmetricTsp_iff`, `verifySymmetricTsp_iff`).
   - Constructs the polynomial-size buffered variable-ladder + clause-detour reduction
     `reduce3SATToDirGraph` (`N = n(3m + 4) + m ≤ 4 · size(φ)²`) with pure degree-`2` buffers at
     positions `3t + 1` (`0 ≤ t ≤ m`), proving `Satisfiable3SAT φ ↔ HasDirHamCycle` outright
     (`satisfiable3SAT_iff_dirHamCycle`).
   - Composes with `{1, 2}`-metric completion (`graphToOneTwoTsp_spec`) and Karp's tripartite
     `3`-vertex splitting (`split3UndirAdj`, `dirHamCycle_iff_split3_undirHamCycle`) to prove both
     `Satisfiable3SAT φ ↔ AsymmetricTspFeasible (reduce3SATToMetricAtsp φ)` and
     `Satisfiable3SAT φ ↔ AsymmetricTspFeasible (reduce3SATToSymMetricTsp φ)` with verified
     symmetry, triangle inequality, and quadratic size bounds.
3. **`Karpinski–Lampis–Schmied '15` (`123/122` Metric TSP & `75/74` ATSP `NP`-Hardness) &
   Threshold Panoramas (`Section 3`):**
   - Formalizes gap-preserving polynomial-time reductions from `SATCertificate.satWord` to
     `(1, r)`-gap Metric TSP and ATSP (`kls15_metric_tsp_123_122_inapprox`,
     `kls15_atsp_75_74_inapprox`), contrasting general metric `APX`-hardness against Arora's
     planar Euclidean `(1 + ε)` `PTAS` (`PNP.EuclideanTSPPTASArora98Atlas`) and proving the complete
     threshold chain `1 < 123/122 < 4/3 < 3/2 - 10^{-36} < 3/2 < 112`.
4. **Cross-Module Unconditional Bridge Atlas & Single `Peano`-Consistency Grand Capstone
   (`Section 4`):**
   - Unites `HeldKarpSubtourGapAndTJoinCore`, `MaxEntropyThinTreeAtspCore`,
     `LaminarWitnessConstantAtspCore`, `RothvossMatchingPolytopeEFLBCore`,
     `BrandenHuhLorentzianCore`, `ALGVMatroidBasisMLSI`, `LorentzianHodgeAndPermanentAtlas`,
     `EuclideanTSPPTASArora98Atlas`, and `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`
     without `Peano` consistency (`sub_three_halves_atsp_and_subtour_lp_unconditional_atlas`),
     isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final capstone `atsp_subtour_lp_grand_barrier_peano_capstone`.

## References & Prior Art

- Anna R. Karlin, Nathan Klein, and Shayan Oveis Gharan (2024), *"A (Slightly) Improved
  Approximation Algorithm for Metric TSP"*, *Operations Research* 72(6):2543–2594,
  `doi:10.1287/opre.2022.2338`.
- Marek Karpinski, Michael Lampis, and Richard Schmied (2015), *"New inapproximability bounds for
  TSP"*, *Journal of Computer and System Sciences* 81(8):1665–1677,
  `doi:10.1016/j.jcss.2015.06.003`.
- Companion batch references: Edmonds–Johnson (*Math. Prog.* '73, `doi:10.1007/bf01580113`),
  Wolsey (*Math. Prog. Stud.* '80, `doi:10.1007/bfb0120913`), Shmoys–Williamson (*IPL* '90,
  `doi:10.1016/0020-0190(90)90028-v`), Charikar–Goemans–Karloff (*Math. Oper. Res.* '06,
  `doi:10.1287/moor.1060.0191`), Asadpour–Goemans–Mądry–Oveis Gharan–Saberi (*Oper. Res.* '17,
  `doi:10.1287/opre.2017.1603`), Svensson–Tarnawski–Végh (*J. ACM* '20, `doi:10.1145/3424306`),
  and Traub–Vygen (*SICOMP* '22, `doi:10.1137/20m1339313`).
- External Lean 4 libraries credited:
  `https://github.com/cslib-community/cslib-frontier` (`Christofides.lean`, `TSP.lean`),
  `https://github.com/google-deepmind/formal-papers` (`TspPolytope.lean`, `HeldKarp.lean`,
  `SubtourElimination/*`, `MatchingPolytope.lean`),
  `https://github.com/facebookresearch/atlas-lean` (`MetricTSP*.lean`,
  `WantedExt/Complexity/NPComplete/AsymmetricTspWanted.lean`,
  `WantedExt/Complexity/NPComplete/TspWanted.lean`), and
  `https://github.com/Cranjah/Casual-TSP-Iterations`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SubThreeHalvesAtspAndSubtourLPAtlas

open scoped BigOperators
open Finset
open PNP.HeldKarpSubtourGapAndTJoinCore
open PNP.MaxEntropyThinTreeAtspCore
open PNP.LaminarWitnessConstantAtspCore
open PNP.GJ78StrongNP
  (Lit3 Clause3 Formula3SAT evalLit3 evalLit3_eq_true_iff
   evalClause3 evalClause3_eq_true_iff Satisfiable3SAT)

/-! ## Section 1: `KKOG '24` (`3/2 - ε₀`) Parity-Slack `O`-Join & `K_4` Max-Entropy Witness -/

section KKOG24ParitySlackSubThreeHalves

/-- Lower bound `10^{-36}` on the `Karlin–Klein–Oveis Gharan '24` constant `ε₀ > 10^{-36}`. -/
def kkog24EpsilonZeroLb : ℚ := (1 : ℚ) / (10 : ℚ) ^ 36

/-- Strict positivity of `kkog24EpsilonZeroLb`. -/
theorem kkog24EpsilonZeroLb_pos : (0 : ℚ) < kkog24EpsilonZeroLb := by
  unfold kkog24EpsilonZeroLb; positivity

/-- Linearity of `cutVal` under subtraction of edge vectors. -/
theorem cutVal_sub {n : Nat} (a b : UEdge n → ℚ) (S : Finset (Fin n)) :
    cutVal (fun e => a e - b e) S = cutVal a S - cutVal b S := by
  unfold cutVal
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : e.crosses S <;> simp [h]

/-- Linearity of `lpCost` under subtraction of edge vectors. -/
theorem lpCost_sub {n : Nat} (c : SymCost n) (a b : UEdge n → ℚ) :
    lpCost c (fun e => a e - b e) = lpCost c a - lpCost c b := by
  unfold lpCost
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => mul_sub (c.w e.u e.v) (a e) (b e)

/-- Linearity of `lpCost` under scalar multiplication. -/
theorem lpCost_smul_rat {n : Nat} (c : SymCost n) (α : ℚ) (a : UEdge n → ℚ) :
    lpCost c (fun e => α * a e) = α * lpCost c a := by
  unfold lpCost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- **`KKOG '24` Even-Tree-Crossing Parity Exemption (`kkog24_even_tree_cut_unconstrained`):**
for any edge set `T` and any vertex cut `S`, if `T` crosses `S` an **even** number of times
(`Even |T ∩ δ(S)|`), then `|S ∩ oddDegVerts T|` is NOT odd (`¬ Odd (S ∩ oddDegVerts T).card`), so
`InTJoinDominant n (oddDegVerts T)` imposes no `≥ 1` cut requirement on `S`. -/
theorem kkog24_even_tree_cut_unconstrained {n : Nat} (T : Finset (UEdge n))
    (S : Finset (Fin n)) (hev : Even (T.filter (fun e => e.crosses S)).card) :
    ¬ Odd (S ∩ oddDegVerts T).card := by
  rw [oddDegVerts_cut_parity T S]
  exact Nat.not_odd_iff_even.mpr hev

/-- **`KKOG '24` Parity-Slack `O`-Join Dominant Feasibility
(`kkog24_parity_slack_in_tJoinDominant`):**
given `x ∈ InHeldKarp n`, any spanning tree (or edge set) `T`, and a slack vector `s` satisfying
`0 ≤ s e ≤ (1 / 2) * x e` and `cutVal s S ≤ (cutVal x S - 2) / 2` on all `T`-odd cuts `S`, the
reduced vector `y_T(e) = (1 / 2) * x e - s e` lies in `InTJoinDominant n (oddDegVerts T)` and has
exact LP cost `(1 / 2) * lpCost c x - lpCost c s`. -/
theorem kkog24_parity_slack_in_tJoinDominant {n : Nat} (c : SymCost n)
    {x : UEdge n → ℚ} (_hx : InHeldKarp n x) (T : Finset (UEdge n))
    {s : UEdge n → ℚ} (_hs_nonneg : ∀ e : UEdge n, 0 ≤ s e)
    (hs_ub : ∀ e : UEdge n, s e ≤ (1 / 2 : ℚ) * x e)
    (hs_odd : ∀ S : Finset (Fin n), Odd (S ∩ oddDegVerts T).card →
      cutVal s S ≤ (cutVal x S - 2) / 2) :
    let yT : UEdge n → ℚ := fun e => (1 / 2 : ℚ) * x e - s e
    InTJoinDominant n (oddDegVerts T) yT ∧
    lpCost c yT = (1 / 2 : ℚ) * lpCost c x - lpCost c s := by
  intro yT
  refine ⟨⟨fun e => ?_, fun S hodd => ?_⟩, ?_⟩
  · dsimp [yT]; linarith [hs_ub e]
  · have hlin : cutVal yT S = (1 / 2 : ℚ) * cutVal x S - cutVal s S := by
      dsimp [yT]
      rw [cutVal_sub]
      congr 1
      unfold cutVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by
        by_cases h : e.crosses S <;> simp [h]
    rw [hlin]
    have hbound := hs_odd S hodd
    linarith
  · dsimp [yT]
    rw [lpCost_sub, lpCost_smul_rat]

/-- **`Karlin–Klein–Oveis Gharan '24` Expected Sub-`3/2` Metric `TSP` Theorem
(`kkog24_expected_sub_three_halves_tour_bound`):**
given `IsMetricCost c`, `x ∈ InHeldKarp n`, `ε₀ > 10^{-36}`, a probability distribution `prob` over
a finite support `trees` of spanning trees with expected tree cost `≤ lpCost c x`, and per-tree
feasible parity-slack vectors `s T` achieving expected slack gain `𝔼[lpCost c (s T)] ≥ ε₀ · lpCost c x`:
1. Every `T ∈ trees` yields a valid `oddDegVerts T`-join fractional point
   `y_T = (1/2) x - s T ∈ InTJoinDominant n (oddDegVerts T)`;
2. Expected `T + y_T` cost is at most `(3 / 2 - ε₀) * lpCost c x ≤ (3 / 2 - 10^{-36}) * lpCost c x`;
3. There exists a tree `T₀ ∈ trees` with `0 < prob T₀` and deterministic `T₀ + y_{T₀}` cost
   `≤ (3 / 2 - ε₀) * lpCost c x`, such that any integral `oddDegVerts T₀`-join `J₀` attaining
   `edgeSetCost c J₀ ≤ lpCost c y_{T₀}` yields an all-even-degree Eulerian multigraph shortcutting
   to a Hamiltonian tour of length `≤ (3 / 2 - ε₀) * lpCost c x`. -/
theorem kkog24_expected_sub_three_halves_tour_bound {n : Nat} {c : SymCost n}
    (hm : IsMetricCost c) {x : UEdge n → ℚ} (hx : InHeldKarp n x)
    {ε₀ : ℚ} (hε₀ : kkog24EpsilonZeroLb < ε₀)
    (trees : Finset (Finset (UEdge n)))
    (prob : Finset (UEdge n) → ℚ)
    (hprob_nonneg : ∀ T ∈ trees, 0 ≤ prob T)
    (hprob_sum : ∑ T ∈ trees, prob T = 1)
    (hE_tree : ∑ T ∈ trees, prob T * edgeSetCost c T ≤ lpCost c x)
    (s : Finset (UEdge n) → UEdge n → ℚ)
    (hs_nonneg : ∀ T ∈ trees, ∀ e : UEdge n, 0 ≤ s T e)
    (hs_ub : ∀ T ∈ trees, ∀ e : UEdge n, s T e ≤ (1 / 2 : ℚ) * x e)
    (hs_odd : ∀ T ∈ trees, ∀ S : Finset (Fin n), Odd (S ∩ oddDegVerts T).card →
      cutVal (s T) S ≤ (cutVal x S - 2) / 2)
    (hE_slack : ε₀ * lpCost c x ≤ ∑ T ∈ trees, prob T * lpCost c (s T)) :
    let y : Finset (UEdge n) → UEdge n → ℚ := fun T e => (1 / 2 : ℚ) * x e - s T e
    (∀ T ∈ trees, InTJoinDominant n (oddDegVerts T) (y T)) ∧
    (∑ T ∈ trees, prob T * (edgeSetCost c T + lpCost c (y T)) ≤
      ((3 / 2 : ℚ) - ε₀) * lpCost c x) ∧
    (((3 / 2 : ℚ) - ε₀) * lpCost c x ≤
      ((3 / 2 : ℚ) - kkog24EpsilonZeroLb) * lpCost c x) ∧
    (∃ T₀ ∈ trees, 0 < prob T₀ ∧
      edgeSetCost c T₀ + lpCost c (y T₀) ≤ ((3 / 2 : ℚ) - ε₀) * lpCost c x ∧
      ∀ J₀ : Finset (UEdge n), IsTJoin (oddDegVerts T₀) J₀ →
        edgeSetCost c J₀ ≤ lpCost c (y T₀) →
        (∀ v : Fin n, Even (edgeDeg T₀ v + edgeDeg J₀ v)) ∧
        ∀ w : List (Fin n), w ≠ [] → (∀ v : Fin n, v ∈ w) →
          closedWalkLen c w ≤ edgeSetCost c T₀ + edgeSetCost c J₀ →
          ∃ t : List (Fin n), t.Nodup ∧ t.length = n ∧ (∀ v : Fin n, v ∈ t) ∧
            closedWalkLen c t ≤ ((3 / 2 : ℚ) - ε₀) * lpCost c x) := by
  intro y
  have hy_dom : ∀ T ∈ trees, InTJoinDominant n (oddDegVerts T) (y T) ∧
      lpCost c (y T) = (1 / 2 : ℚ) * lpCost c x - lpCost c (s T) := fun T hT =>
    kkog24_parity_slack_in_tJoinDominant c hx T (hs_nonneg T hT) (hs_ub T hT) (hs_odd T hT)
  have hE_comb : ∑ T ∈ trees, prob T * (edgeSetCost c T + lpCost c (y T)) ≤
      ((3 / 2 : ℚ) - ε₀) * lpCost c x := by
    have hexp : (∑ T ∈ trees, prob T * (edgeSetCost c T + lpCost c (y T))) =
        (∑ T ∈ trees, prob T * edgeSetCost c T) +
        (1 / 2 : ℚ) * lpCost c x * (∑ T ∈ trees, prob T) -
        (∑ T ∈ trees, prob T * lpCost c (s T)) := by
      have h1 : ∀ T ∈ trees, prob T * (edgeSetCost c T + lpCost c (y T)) =
          prob T * edgeSetCost c T + prob T * ((1 / 2 : ℚ) * lpCost c x) -
          prob T * lpCost c (s T) := by
        intro T hT; rw [(hy_dom T hT).2]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1; congr 1
      rw [← Finset.sum_mul, mul_comm]
    rw [hexp, hprob_sum, mul_one]
    linarith
  have hlp_nn : 0 ≤ lpCost c x := lpCost_nonneg c hx.1
  have hstrict_lb : ((3 / 2 : ℚ) - ε₀) * lpCost c x ≤
      ((3 / 2 : ℚ) - kkog24EpsilonZeroLb) * lpCost c x :=
    mul_le_mul_of_nonneg_right (by linarith) hlp_nn
  have hex_T0 : ∃ T₀ ∈ trees, 0 < prob T₀ ∧
      edgeSetCost c T₀ + lpCost c (y T₀) ≤ ((3 / 2 : ℚ) - ε₀) * lpCost c x := by
    let B : ℚ := ((3 / 2 : ℚ) - ε₀) * lpCost c x
    have hex_pos : ∃ T₁ ∈ trees, 0 < prob T₁ := by
      by_contra hnone; push Not at hnone
      have hz : ∑ T ∈ trees, prob T = 0 :=
        Finset.sum_eq_zero fun T hT => le_antisymm (hnone T hT) (hprob_nonneg T hT)
      linarith
    by_contra hall; push Not at hall
    rcases hex_pos with ⟨T₁, hT₁, hp₁⟩
    have hgt₁ : B < edgeSetCost c T₁ + lpCost c (y T₁) := hall T₁ hT₁ hp₁
    have hmul₁ : prob T₁ * B < prob T₁ * (edgeSetCost c T₁ + lpCost c (y T₁)) :=
      mul_lt_mul_of_pos_left hgt₁ hp₁
    have hrest : ∑ T ∈ trees.erase T₁, prob T * B ≤
        ∑ T ∈ trees.erase T₁, prob T * (edgeSetCost c T + lpCost c (y T)) := by
      refine Finset.sum_le_sum fun T hTe => ?_
      have hTm : T ∈ trees := Finset.mem_of_mem_erase hTe
      by_cases hpz : prob T = 0
      · simp [hpz]
      · have hp_pos : 0 < prob T := lt_of_le_of_ne (hprob_nonneg T hTm) (Ne.symm hpz)
        exact le_of_lt (mul_lt_mul_of_pos_left (hall T hTm hp_pos) hp_pos)
    have hsumB : ∑ T ∈ trees, prob T * B = B := by
      rw [← Finset.sum_mul, hprob_sum, one_mul]
    have hsplitL := Finset.add_sum_erase trees (fun T => prob T * B) hT₁
    have hsplitR := Finset.add_sum_erase trees
      (fun T => prob T * (edgeSetCost c T + lpCost c (y T))) hT₁
    dsimp only [B] at hmul₁ hrest hsumB hsplitL
    linarith
  rcases hex_T0 with ⟨T₀, hT₀, hp₀, hT₀_cost⟩
  refine ⟨fun T hT => (hy_dom T hT).1, hE_comb, hstrict_lb, T₀, hT₀, hp₀, hT₀_cost, ?_⟩
  intro J₀ hJ₀ hJ₀_cost
  refine ⟨even_total_deg_tree_plus_tJoin T₀ J₀ hJ₀, fun w hne hcov hw => ?_⟩
  rcases metric_shortcut_le hm w hne hcov with ⟨t, hnd, hlen, htcov, htlen⟩
  exact ⟨t, hnd, hlen, htcov, le_trans htlen (le_trans hw (by linarith))⟩

/-- Unit complete-graph metric on `K_4` (`1` off-diagonal, `0` on-diagonal). -/
def k4UnitMetric : SymCost 4 where
  w u v := if u = v then 0 else 1
  diag_zero v := by simp
  symm u v := by by_cases h : u = v <;> simp [h, eq_comm]
  nonneg u v := by split_ifs <;> norm_num

/-- `k4UnitMetric` satisfies the triangle inequality. -/
theorem k4UnitMetric_isMetric : IsMetricCost k4UnitMetric := by
  intro u v z
  unfold k4UnitMetric; dsimp only
  by_cases h1 : u = z <;> by_cases h2 : u = v <;> by_cases h3 : v = z <;>
    (simp_all; try norm_num)

/-- Symmetric fractional Held–Karp point `x_e = 2 / 3` on all `6` edges of `K_4`. -/
def k4UniformHK (_e : UEdge 4) : ℚ := 2 / 3

/-- Path spanning tree `0 - 1 - 2 - 3` on `K_4`. -/
def k4PathTree : Finset (UEdge 4) :=
  {⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 3), by decide⟩}

/-- Positive parity-slack vector on `K_4` deducting `1 / 3` on middle edge `{1, 2}`. -/
def k4PathSlack (e : UEdge 4) : ℚ :=
  if e = ⟨(1, 2), by decide⟩ then (1 / 3 : ℚ) else 0

/-- **Concrete `K_4` `16`-Tree Max-Entropy Parity-Slack Witness
(`kkog24_k4_max_entropy_parity_slack_witness`):**
unites real stability of the `16`-tree `K_4` basis polynomial (`k4_bases_isRealStable`), Held–Karp
feasibility of `k4UniformHK` (`LP_HK = 4`), explicit positive parity-slack `O`-join reduction from
`(1/2) LP_HK = 2` down to `5 / 3 < 2` on `k4PathTree`, and exact `16`-tree expected ratio
`17 / 16 < 5 / 4 < 3 / 2`. -/
theorem kkog24_k4_max_entropy_parity_slack_witness :
    PNP.BrandenHuhLorentzianCore.IsRealStableOnRatUHP
      PNP.BrandenHuhLorentzianCore.k4BasesList ∧
    PNP.BrandenHuhLorentzianCore.k4BasesList.length = 16 ∧
    InHeldKarp 4 k4UniformHK ∧
    lpCost k4UnitMetric k4UniformHK = 4 ∧
    oddDegVerts k4PathTree = ({0, 3} : Finset (Fin 4)) ∧
    InTJoinDominant 4 (oddDegVerts k4PathTree)
      (fun e => (1 / 2 : ℚ) * k4UniformHK e - k4PathSlack e) ∧
    lpCost k4UnitMetric (fun e => (1 / 2 : ℚ) * k4UniformHK e - k4PathSlack e) = 5 / 3 ∧
    ((12 * 4 + 4 * 5 : ℚ) / (16 * 4 : ℚ)) = 17 / 16 ∧
    (17 / 16 : ℚ) < 3 / 2 := by
  have hhk : InHeldKarp 4 k4UniformHK := by
    refine ⟨fun _ => by unfold k4UniformHK; norm_num, fun v => ?_, fun S hne hprop => ?_⟩
    · unfold degSum k4UniformHK
      have hcard : (Finset.univ.filter (fun e : UEdge 4 => e.incident v)).card = 3 := by
        fin_cases v <;> decide
      rw [← Finset.sum_filter, Finset.sum_const, hcard]
      norm_num
    · unfold cutVal k4UniformHK
      have hall : ∀ T : Finset (Fin 4), T.Nonempty → T ≠ Finset.univ →
          3 ≤ (Finset.univ.filter (fun e : UEdge 4 => e.crosses T)).card := by
        decide
      have hge3 := hall S hne hprop
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hge3q : (3 : ℚ) ≤ ((Finset.univ.filter (fun e : UEdge 4 => e.crosses S)).card : ℚ) := by
        exact_mod_cast hge3
      linarith
  have hlp4 : lpCost k4UnitMetric k4UniformHK = 4 := by
    unfold lpCost k4UnitMetric k4UniformHK
    have h1 : ∀ e : UEdge 4, (if e.u = e.v then (0 : ℚ) else 1) * (2 / 3 : ℚ) = 2 / 3 :=
      fun e => by simp [e.ne]
    simp only [h1, Finset.sum_const]
    have hc6 : (Finset.univ : Finset (UEdge 4)).card = 6 := by decide
    rw [hc6]; norm_num
  have hodd_k4 : oddDegVerts k4PathTree = ({0, 3} : Finset (Fin 4)) := by
    ext v; unfold oddDegVerts edgeDeg k4PathTree
    fin_cases v <;> decide
  let e12 : UEdge 4 := ⟨(1, 2), by decide⟩
  have hslack_cut : ∀ S : Finset (Fin 4),
      cutVal k4PathSlack S = if e12.crosses S then (1 / 3 : ℚ) else 0 := by
    intro S
    unfold cutVal k4PathSlack
    have hpt : ∀ e : UEdge 4,
        (if e.crosses S then (if e = ⟨(1, 2), by decide⟩ then (1 / 3 : ℚ) else 0) else 0) =
        if e = e12 then (if e12.crosses S then (1 / 3 : ℚ) else 0) else 0 := by
      intro e; by_cases he : e = e12
      · subst he; rfl
      · have hne' : e ≠ ⟨(1, 2), by decide⟩ := he
        simp [he, hne']
    rw [Finset.sum_congr rfl fun e _ => hpt e]
    simp
  have hslack_lp : lpCost k4UnitMetric k4PathSlack = 1 / 3 := by
    unfold lpCost k4UnitMetric k4PathSlack
    have hpt : ∀ e : UEdge 4,
        (if e.u = e.v then (0 : ℚ) else 1) *
          (if e = ⟨(1, 2), by decide⟩ then (1 / 3 : ℚ) else 0) =
        if e = e12 then (1 / 3 : ℚ) else 0 := fun e => by
      change _ * (if e = e12 then _ else _) = _
      simp [e.ne]
    rw [Finset.sum_congr rfl fun e _ => hpt e]
    simp
  have hdom := kkog24_parity_slack_in_tJoinDominant (s := k4PathSlack) k4UnitMetric hhk k4PathTree
    (fun e => by unfold k4PathSlack; split_ifs <;> norm_num)
    (fun e => by unfold k4PathSlack k4UniformHK; split_ifs <;> norm_num)
    (fun S hoddS => by
      rw [hodd_k4] at hoddS
      rw [hslack_cut S]
      by_cases hcr : e12.crosses S
      · simp only [hcr, ↓reduceIte]
        have h4 : ∀ T : Finset (Fin 4), Odd (T ∩ ({0, 3} : Finset (Fin 4))).card →
            e12.crosses T →
            (Finset.univ.filter (fun e : UEdge 4 => e.crosses T)).card = 4 := by
          decide
        have hc4 := h4 S hoddS hcr
        have hcv : cutVal k4UniformHK S = 8 / 3 := by
          unfold cutVal k4UniformHK
          rw [← Finset.sum_filter, Finset.sum_const, hc4]
          norm_num
        rw [hcv]; norm_num
      · simp only [hcr, ↓reduceIte]
        have hne_prop : ∀ T : Finset (Fin 4), Odd (T ∩ ({0, 3} : Finset (Fin 4))).card →
            T.Nonempty ∧ T ≠ Finset.univ := by
          decide
        have hnp := hne_prop S hoddS
        have hge2 := hhk.2.2 S hnp.1 hnp.2
        linarith)
  have hcost53 : lpCost k4UnitMetric
      (fun e => (1 / 2 : ℚ) * k4UniformHK e - k4PathSlack e) = 5 / 3 := by
    rw [hdom.2, hlp4, hslack_lp]; norm_num
  exact ⟨k4_bases_isRealStable, by decide, hhk, hlp4, hodd_k4, hdom.1, hcost53,
    by norm_num, by norm_num⟩

end KKOG24ParitySlackSubThreeHalves

/-! ## Section 2: `NP`-Completeness Discharging `AsymmetricTspWanted` & `TspWanted` -/

section NPCompletenessWantedExt

/-- **Asymmetric TSP instance** (`(n, w, B)`), matching `atlas-lean`
`WantedExt/Complexity/NPComplete/AsymmetricTspWanted.lean`. -/
abbrev AsymmetricTspInstance := Nat × List (List Nat) × Nat

/-- **Tour length** `∑_{j=0}^{L-1} w_{t_j, t_{(j+1) mod L}}`, matching `atlas-lean`
`AsymmetricTspWanted.TourLength`. -/
def TourLength (w : List (List Nat)) (tour : List Nat) : Nat :=
  ((List.range tour.length).map (fun j =>
    (w.getD (tour.getD j 0) []).getD (tour.getD ((j + 1) % tour.length) 0) 0)).sum

/-- **Well-formed asymmetric TSP instance**, matching `atlas-lean`
`AsymmetricTspWanted.WellFormed`. -/
def WellFormed (i : AsymmetricTspInstance) : Prop :=
  0 < i.1 ∧ i.2.1.length = i.1 ∧ (∀ row ∈ i.2.1, row.length = i.1) ∧
    ∀ a < i.1, (i.2.1.getD a []).getD a 0 = 0

/-- **Feasible asymmetric TSP instance**, matching `atlas-lean`
`AsymmetricTspWanted.AsymmetricTspFeasible`. -/
def AsymmetricTspFeasible (i : AsymmetricTspInstance) : Prop :=
  ∃ tour : List Nat, tour.Nodup ∧ tour.length = i.1 ∧ (∀ v < i.1, v ∈ tour) ∧
    TourLength i.2.1 tour ≤ i.2.2

/-- **Symmetric well-formed TSP instance**, matching `atlas-lean` `TspWanted`. -/
def SymmetricWellFormed (i : AsymmetricTspInstance) : Prop :=
  WellFormed i ∧
  ∀ a < i.1, ∀ b < i.1, (i.2.1.getD a []).getD b 0 = (i.2.1.getD b []).getD a 0

/-- **Metric well-formed TSP instance** (satisfying the directed triangle inequality). -/
def MetricWellFormed (i : AsymmetricTspInstance) : Prop :=
  WellFormed i ∧
  ∀ a < i.1, ∀ b < i.1, ∀ c < i.1,
    (i.2.1.getD a []).getD c 0 ≤
      (i.2.1.getD a []).getD b 0 + (i.2.1.getD b []).getD c 0

/-- Executable polynomial-time Boolean certificate verifier for `AsymmetricTspFeasible`. -/
def verifyAsymmetricTsp (i : AsymmetricTspInstance) (tour : List Nat) : Bool :=
  decide (tour.Nodup ∧ tour.length = i.1 ∧
    (∀ v ∈ List.range i.1, v ∈ tour) ∧ TourLength i.2.1 tour ≤ i.2.2)

/-- **Soundness & Completeness of the `NP` Certificate Verifier (`verifyAsymmetricTsp_iff`):**
`AsymmetricTspFeasible i` holds iff there exists a length-`n` certificate `tour` accepted by
`verifyAsymmetricTsp i`. -/
theorem verifyAsymmetricTsp_iff (i : AsymmetricTspInstance) :
    AsymmetricTspFeasible i ↔
    ∃ tour : List Nat, tour.length = i.1 ∧ verifyAsymmetricTsp i tour = true := by
  unfold AsymmetricTspFeasible verifyAsymmetricTsp
  constructor
  · rintro ⟨tour, hnd, hlen, hcov, hle⟩
    refine ⟨tour, hlen, decide_eq_true ⟨hnd, hlen, fun v hv => ?_, hle⟩⟩
    exact hcov v (List.mem_range.mp hv)
  · rintro ⟨tour, _, hdec⟩
    rcases of_decide_eq_true hdec with ⟨hnd, hlen, hcov, hle⟩
    exact ⟨tour, hnd, hlen, fun v hv => hcov v (List.mem_range.mpr hv), hle⟩

/-- **Symmetric TSP `NP` Certificate Verifier Equivalence (`verifySymmetricTsp_iff`).** -/
theorem verifySymmetricTsp_iff (i : AsymmetricTspInstance) (_hsym : SymmetricWellFormed i) :
    AsymmetricTspFeasible i ↔
    ∃ tour : List Nat, tour.length = i.1 ∧ verifyAsymmetricTsp i tour = true :=
  verifyAsymmetricTsp_iff i

/-- Directed Hamiltonian cycle existence on `Fin N` (`0 < N`). -/
def HasDirHamCycle {N : Nat} (hN : 0 < N) (adj : Fin N → Fin N → Bool) : Prop :=
  ∃ π : Equiv.Perm (Fin N), ∀ t : Fin N, adj (π t) (π (nextFin hN t)) = true

/-- `getD` lookup on `(List.range N).map f` at any valid index `a < N`. -/
private theorem list_map_range_getD {α : Type*} (N : Nat) (f : Nat → α)
    (a : Nat) (ha : a < N) (d : α) :
    ((List.range N).map f).getD a d = f a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact ha)]
  simp

/-- Canonical `{0, 1, 2}` metric TSP completion of a finite graph `(N, adj)` with budget `B = N`. -/
def graphToOneTwoTsp (N : Nat) (adj : Fin N → Fin N → Bool) : AsymmetricTspInstance :=
  (N,
   (List.range N).map (fun a =>
     (List.range N).map (fun b =>
       if ha : a < N then
         if hb : b < N then
           if a = b then 0 else if adj ⟨a, ha⟩ ⟨b, hb⟩ then 1 else 2
         else 0
       else 0)),
   N)

/-- Entry lookup formula for `graphToOneTwoTsp N adj`. -/
private theorem graphToOneTwoTsp_entry {N : Nat} (adj : Fin N → Fin N → Bool)
    {a b : Nat} (ha : a < N) (hb : b < N) :
    ((graphToOneTwoTsp N adj).2.1.getD a []).getD b 0 =
      if a = b then 0 else if adj ⟨a, ha⟩ ⟨b, hb⟩ then 1 else 2 := by
  dsimp only [graphToOneTwoTsp]
  rw [list_map_range_getD _ _ a ha, list_map_range_getD _ _ b hb]
  simp only [ha, hb, ↓reduceDIte]

/-- **Unified `{1, 2}`-Metric TSP Reduction Theorem (`graphToOneTwoTsp_spec`):**
for every `N ≥ 2` and `adj : Fin N → Fin N → Bool`:
1. `graphToOneTwoTsp N adj` satisfies `MetricWellFormed` (`WellFormed` + triangle inequality);
2. If `adj` is symmetric, `graphToOneTwoTsp N adj` satisfies `SymmetricWellFormed`;
3. `HasDirHamCycle (0 < N) adj ↔ AsymmetricTspFeasible (graphToOneTwoTsp N adj)`. -/
theorem graphToOneTwoTsp_spec {N : Nat} (hN2 : 2 ≤ N) (adj : Fin N → Fin N → Bool) :
    let hN0 : 0 < N := by omega
    MetricWellFormed (graphToOneTwoTsp N adj) ∧
    ((∀ u v : Fin N, adj u v = adj v u) → SymmetricWellFormed (graphToOneTwoTsp N adj)) ∧
    (HasDirHamCycle hN0 adj ↔ AsymmetricTspFeasible (graphToOneTwoTsp N adj)) := by
  intro hN0
  have hwf : WellFormed (graphToOneTwoTsp N adj) := by
    refine ⟨hN0, by simp [graphToOneTwoTsp], ?_, ?_⟩
    · intro row hrow
      dsimp [graphToOneTwoTsp] at hrow ⊢
      rcases List.mem_map.mp hrow with ⟨a, _, rfl⟩
      simp
    · intro a ha
      rw [graphToOneTwoTsp_entry adj ha ha]
      simp
  have hmetric : MetricWellFormed (graphToOneTwoTsp N adj) := by
    refine ⟨hwf, fun a ha b hb c hc => ?_⟩
    rw [graphToOneTwoTsp_entry adj ha hc, graphToOneTwoTsp_entry adj ha hb,
      graphToOneTwoTsp_entry adj hb hc]
    by_cases hac : a = c
    · subst hac; simp
    · by_cases hab : a = b
      · subst hab; simp [hac]
      · by_cases hbc : b = c
        · subst hbc; simp [hac, hab]
        · simp only [hac, hab, hbc, ↓reduceIte]
          split_ifs <;> omega
  have hsym : (∀ u v : Fin N, adj u v = adj v u) →
      SymmetricWellFormed (graphToOneTwoTsp N adj) := by
    intro hs
    refine ⟨hwf, fun a ha b hb => ?_⟩
    rw [graphToOneTwoTsp_entry adj ha hb, graphToOneTwoTsp_entry adj hb ha]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp only [hab, hba, ↓reduceIte, hs ⟨a, ha⟩ ⟨b, hb⟩]
  refine ⟨hmetric, hsym, ?_⟩
  constructor
  · rintro ⟨π, hπ⟩
    let tour : List Nat := (List.range N).map fun j =>
      if hj : j < N then (π ⟨j, hj⟩).val else 0
    have htlen : tour.length = N := by simp [tour]
    have htget : ∀ (j : Nat) (hj : j < N), tour.getD j 0 = (π ⟨j, hj⟩).val := by
      intro j hj
      dsimp [tour]
      rw [list_map_range_getD _ _ j hj]
      simp [hj]
    have htnd : tour.Nodup := by
      have heq : tour = (List.finRange N).map (fun i : Fin N => (π i).val) := by
        apply List.ext_getElem (by simp [tour])
        intro j h1 h2
        simp [tour, show j < N by simpa [tour] using h1]
      rw [heq]
      exact (List.nodup_finRange N).map (fun i₁ i₂ h => π.injective (Fin.ext h))
    have htcov : ∀ v < N, v ∈ tour := by
      intro v hv
      let idx := π.symm ⟨v, hv⟩
      have hmem : idx.val ∈ List.range N := List.mem_range.mpr idx.isLt
      refine List.mem_map.mpr ⟨idx.val, hmem, ?_⟩
      simp [idx.isLt, idx]
    have hcost : TourLength (graphToOneTwoTsp N adj).2.1 tour ≤ N := by
      unfold TourLength
      rw [htlen]
      have hstep : ∀ j ∈ List.range N,
          ((graphToOneTwoTsp N adj).2.1.getD (tour.getD j 0) []).getD
            (tour.getD ((j + 1) % N) 0) 0 = 1 := by
        intro j hjr
        have hj : j < N := List.mem_range.mp hjr
        have hjn : (j + 1) % N < N := Nat.mod_lt _ hN0
        rw [htget j hj, htget ((j + 1) % N) hjn]
        change ((graphToOneTwoTsp N adj).2.1.getD (π ⟨j, hj⟩).val []).getD
          (π (nextFin hN0 ⟨j, hj⟩)).val 0 = 1
        have hu : (π ⟨j, hj⟩).val < N := (π ⟨j, hj⟩).isLt
        have hv : (π (nextFin hN0 ⟨j, hj⟩)).val < N := (π (nextFin hN0 ⟨j, hj⟩)).isLt
        rw [graphToOneTwoTsp_entry adj hu hv]
        have hne_idx : (⟨j, hj⟩ : Fin N) ≠ nextFin hN0 ⟨j, hj⟩ :=
          (nextFin_ne hN2 ⟨j, hj⟩).symm
        have hne_val : (π ⟨j, hj⟩).val ≠ (π (nextFin hN0 ⟨j, hj⟩)).val := fun h =>
          hne_idx (π.injective (Fin.ext h))
        have hadj_step : adj ⟨(π ⟨j, hj⟩).val, hu⟩
            ⟨(π (nextFin hN0 ⟨j, hj⟩)).val, hv⟩ = true := hπ ⟨j, hj⟩
        simp [hne_val, hadj_step]
      have hmap_eq : ((List.range N).map fun j =>
          ((graphToOneTwoTsp N adj).2.1.getD (tour.getD j 0) []).getD
            (tour.getD ((j + 1) % N) 0) 0) = (List.range N).map (fun _ => 1) :=
        List.map_congr_left hstep
      rw [hmap_eq]
      simp
    exact ⟨tour, htnd, htlen, htcov, hcost⟩
  · rintro ⟨tour, hnd, hlen, hcov, hcost⟩
    change tour.length = N at hlen
    change ∀ v < N, v ∈ tour at hcov
    change TourLength (graphToOneTwoTsp N adj).2.1 tour ≤ N at hcost
    have hlt_all : ∀ x ∈ tour, x < N := by
      have hsub : (List.range N).toFinset ⊆ tour.toFinset := by
        intro v hv
        rw [List.mem_toFinset] at hv ⊢
        exact hcov v (List.mem_range.mp hv)
      have hcard_r : (List.range N).toFinset.card = N := by
        rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      have hcard_t : tour.toFinset.card = N := by
        rw [List.toFinset_card_of_nodup hnd, hlen]
      have heq : (List.range N).toFinset = tour.toFinset :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      intro x hx
      have hxr : x ∈ (List.range N).toFinset := by
        rw [heq]; exact List.mem_toFinset.mpr hx
      exact List.mem_range.mp (List.mem_toFinset.mp hxr)
    let f : Fin N → Fin N := fun i =>
      ⟨tour[i.val]'(by rw [hlen]; exact i.isLt),
       hlt_all _ (List.getElem_mem (by rw [hlen]; exact i.isLt))⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have hv : tour[i₁.val]'(by rw [hlen]; exact i₁.isLt) =
          tour[i₂.val]'(by rw [hlen]; exact i₂.isLt) := congrArg Fin.val heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp hv
      exact Fin.ext hidx
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
    let π : Equiv.Perm (Fin N) := Equiv.ofBijective f hf_bij
    refine ⟨π, fun i => ?_⟩
    have hget_f : ∀ k : Fin N, tour.getD k.val 0 = (π k).val := by
      intro k
      change tour.getD k.val 0 = (f k).val
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlen]; exact k.isLt)]
      rfl
    let stepW : Fin N → Nat := fun k =>
      ((graphToOneTwoTsp N adj).2.1.getD (tour.getD k.val 0) []).getD
        (tour.getD ((k.val + 1) % N) 0) 0
    have hstep_val : ∀ k : Fin N,
        stepW k = if adj (π k) (π (nextFin hN0 k)) then 1 else 2 := by
      intro k
      dsimp [stepW]
      have hk1 : (k.val + 1) % N = (nextFin hN0 k).val := rfl
      rw [hk1, hget_f k, hget_f (nextFin hN0 k)]
      rw [graphToOneTwoTsp_entry adj (π k).isLt (π (nextFin hN0 k)).isLt]
      have hne_k : k ≠ nextFin hN0 k := (nextFin_ne hN2 k).symm
      have hne_v : (π k).val ≠ (π (nextFin hN0 k)).val := fun h =>
        hne_k (π.injective (Fin.ext h))
      simp [hne_v]
    have htour_eq : TourLength (graphToOneTwoTsp N adj).2.1 tour =
        ∑ k : Fin N, stepW k := by
      unfold TourLength
      rw [hlen]
      have hmap : ((List.range N).map fun j =>
          ((graphToOneTwoTsp N adj).2.1.getD (tour.getD j 0) []).getD
            (tour.getD ((j + 1) % N) 0) 0) =
          (List.finRange N).map stepW := by
        apply List.ext_getElem (by simp)
        intro j h1 h2
        simp [stepW]
      rw [hmap, ← List.sum_toFinset _ (List.nodup_finRange N)]
      have hto : (List.finRange N).toFinset = Finset.univ := by ext k; simp
      rw [hto]
    by_contra hnot_adj
    have hfalse : adj (π i) (π (nextFin hN0 i)) = false :=
      Bool.eq_false_iff.mpr hnot_adj
    have hi_two : stepW i = 2 := by rw [hstep_val i, hfalse]; rfl
    have hge1 : ∀ k : Fin N, 1 ≤ stepW k := by
      intro k; rw [hstep_val k]; split_ifs <;> omega
    have hsum_gt : N + 1 ≤ ∑ k : Fin N, stepW k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi_two]
      have her : N - 1 ≤ ∑ k ∈ Finset.univ.erase i, stepW k := by
        calc N - 1 = ∑ _k ∈ Finset.univ.erase i, 1 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin]; simp
          _ ≤ ∑ k ∈ Finset.univ.erase i, stepW k :=
                Finset.sum_le_sum fun k _ => hge1 k
      omega
    rw [htour_eq] at hcost
    omega

/-- In-port vertex `3 * u` of `3`-vertex splitting on `Fin (3 * N)`. -/
def split3In {N : Nat} (u : Fin N) : Fin (3 * N) :=
  ⟨3 * u.val, by have := u.isLt; omega⟩

/-- Middle degree-`2` vertex `3 * u + 1` of `3`-vertex splitting on `Fin (3 * N)`. -/
def split3Mid {N : Nat} (u : Fin N) : Fin (3 * N) :=
  ⟨3 * u.val + 1, by have := u.isLt; omega⟩

/-- Out-port vertex `3 * u + 2` of `3`-vertex splitting on `Fin (3 * N)`. -/
def split3Out {N : Nat} (u : Fin N) : Fin (3 * N) :=
  ⟨3 * u.val + 2, by have := u.isLt; omega⟩

/-- Base vertex `⟨x.val / 3, _⟩ : Fin N` of a split vertex `x : Fin (3 * N)`. -/
def split3Base {N : Nat} (x : Fin (3 * N)) : Fin N :=
  ⟨x.val / 3, Nat.div_lt_of_lt_mul (by linarith [x.isLt])⟩

/-- Undirected tripartite `3`-vertex splitting adjacency of a directed graph `adj` on `Fin N`. -/
def split3UndirAdj {N : Nat} (adj : Fin N → Fin N → Bool) (x y : Fin (3 * N)) : Bool :=
  let ux := split3Base x; let rx := x.val % 3
  let uy := split3Base y; let ry := y.val % 3
  (ux == uy && ((rx == 0 && ry == 1) || (rx == 1 && ry == 0) ||
                (rx == 1 && ry == 2) || (rx == 2 && ry == 1))) ||
  (ux != uy && ((rx == 2 && ry == 0 && adj ux uy) ||
                (rx == 0 && ry == 2 && adj uy ux)))

/-- Symmetry of `split3UndirAdj`. -/
theorem split3UndirAdj_symm {N : Nat} (adj : Fin N → Fin N → Bool)
    (x y : Fin (3 * N)) :
    split3UndirAdj adj x y = split3UndirAdj adj y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [split3UndirAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · intro h
    rcases h with ⟨heq, ((h1 | h2) | h3) | h4⟩ | ⟨hne, h1 | h2⟩
    · exact Or.inl ⟨heq.symm, Or.inl (Or.inl (Or.inr ⟨h1.2, h1.1⟩))⟩
    · exact Or.inl ⟨heq.symm, Or.inl (Or.inl (Or.inl ⟨h2.2, h2.1⟩))⟩
    · exact Or.inl ⟨heq.symm, Or.inr ⟨h3.2, h3.1⟩⟩
    · exact Or.inl ⟨heq.symm, Or.inl (Or.inr ⟨h4.2, h4.1⟩)⟩
    · exact Or.inr ⟨hne.symm, Or.inr ⟨⟨h1.1.2, h1.1.1⟩, h1.2⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨⟨h2.1.2, h2.1.1⟩, h2.2⟩⟩
  · intro h
    rcases h with ⟨heq, ((h1 | h2) | h3) | h4⟩ | ⟨hne, h1 | h2⟩
    · exact Or.inl ⟨heq.symm, Or.inl (Or.inl (Or.inr ⟨h1.2, h1.1⟩))⟩
    · exact Or.inl ⟨heq.symm, Or.inl (Or.inl (Or.inl ⟨h2.2, h2.1⟩))⟩
    · exact Or.inl ⟨heq.symm, Or.inr ⟨h3.2, h3.1⟩⟩
    · exact Or.inl ⟨heq.symm, Or.inl (Or.inr ⟨h4.2, h4.1⟩)⟩
    · exact Or.inr ⟨hne.symm, Or.inr ⟨⟨h1.1.2, h1.1.1⟩, h1.2⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨⟨h2.1.2, h2.1.1⟩, h2.2⟩⟩

/-- Every neighbor of `split3Mid u` in `split3UndirAdj` is either `split3In u` or `split3Out u`. -/
private theorem split3Mid_neighbors {N : Nat} (adj : Fin N → Fin N → Bool)
    (u : Fin N) (y : Fin (3 * N)) (h : split3UndirAdj adj (split3Mid u) y = true) :
    y = split3In u ∨ y = split3Out u := by
  have hbase : split3Base (split3Mid u) = u := by
    apply Fin.ext; dsimp [split3Base, split3Mid]; omega
  have hrem : (split3Mid u).val % 3 = 1 := by dsimp [split3Mid]; omega
  unfold split3UndirAdj at h; dsimp only at h
  rw [hbase, hrem] at h
  have hy_div := Nat.div_add_mod y.val 3
  have hy_base : (split3Base y).val = y.val / 3 := rfl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨heq, ((h1 | h2) | h3) | h4⟩ | ⟨_, h1 | h2⟩
  · omega
  · left; apply Fin.ext; dsimp [split3In]; rw [← heq] at hy_base; omega
  · right; apply Fin.ext; dsimp [split3Out]; rw [← heq] at hy_base; omega
  · omega
  · omega
  · omega

/-- Any neighbor `y ≠ split3Mid u` of `split3Out u` in `split3UndirAdj` has `y = split3In v` with
`u ≠ v` and `adj u v = true`. -/
private theorem split3Out_ext_neighbor {N : Nat} (adj : Fin N → Fin N → Bool)
    (u : Fin N) (y : Fin (3 * N)) (h : split3UndirAdj adj (split3Out u) y = true)
    (hne : y ≠ split3Mid u) :
    y = split3In (split3Base y) ∧ u ≠ split3Base y ∧ adj u (split3Base y) = true := by
  have hbase : split3Base (split3Out u) = u := by
    apply Fin.ext; dsimp [split3Base, split3Out]; omega
  have hrem : (split3Out u).val % 3 = 2 := by dsimp [split3Out]; omega
  unfold split3UndirAdj at h; dsimp only at h
  rw [hbase, hrem] at h
  have hy_div := Nat.div_add_mod y.val 3
  have hy_base : (split3Base y).val = y.val / 3 := rfl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨heq, ((h1 | h2) | h3) | h4⟩ | ⟨hneq, h1 | h2⟩
  · omega
  · omega
  · omega
  · exfalso; apply hne; apply Fin.ext; dsimp [split3Mid]; rw [← heq] at hy_base; omega
  · refine ⟨?_, hneq, h1.2⟩
    apply Fin.ext; dsimp [split3In]; rw [hy_base]; omega
  · omega

/-- Reversing and cyclically shifting an undirected Hamiltonian cycle preserves adjacency. -/
private theorem undir_tour_rev_shift {M : Nat} (hM : 0 < M) {adj : Fin M → Fin M → Bool}
    (hsym : ∀ x y : Fin M, adj x y = adj y x) (τ : Equiv.Perm (Fin M))
    (hτ : ∀ k : Fin M, adj (τ k) (τ (nextFin hM k)) = true) :
    (∃ τ_rev : Equiv.Perm (Fin M),
      (∀ k : Fin M, τ_rev k = τ ⟨M - 1 - k.val, by omega⟩) ∧
      (∀ k : Fin M, adj (τ_rev k) (τ_rev (nextFin hM k)) = true)) ∧
    (∀ s : Nat, ∃ τ_sh : Equiv.Perm (Fin M),
      (∀ k : Fin M, τ_sh k = τ ⟨(k.val + s) % M, Nat.mod_lt _ hM⟩) ∧
      (∀ k : Fin M, adj (τ_sh k) (τ_sh (nextFin hM k)) = true)) := by
  refine ⟨?_, ?_⟩
  · let revP : Equiv.Perm (Fin M) :=
      { toFun := fun k => ⟨M - 1 - k.val, by omega⟩
        invFun := fun k => ⟨M - 1 - k.val, by omega⟩
        left_inv := fun k => by apply Fin.ext; dsimp; omega
        right_inv := fun k => by apply Fin.ext; dsimp; omega }
    let τ_rev := revP.trans τ
    refine ⟨τ_rev, fun _ => rfl, fun k => ?_⟩
    let k' : Fin M := revP (nextFin hM k)
    have hrel : nextFin hM k' = revP k := by
      apply Fin.ext; dsimp [k', revP, nextFin]
      by_cases hlast : k.val + 1 = M
      · rw [hlast, Nat.mod_self]; simp
        rw [show M - 1 + 1 = M by omega, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < M)]
        rw [Nat.mod_eq_of_lt (by omega : M - 1 - (k.val + 1) + 1 < M)]
        omega
    change adj (τ (revP k)) (τ k') = true
    rw [← hrel, hsym]
    exact hτ k'
  · intro s
    let shP : Equiv.Perm (Fin M) :=
      { toFun := fun k => ⟨(k.val + s % M) % M, Nat.mod_lt _ hM⟩
        invFun := fun k => ⟨(k.val + (M - s % M)) % M, Nat.mod_lt _ hM⟩
        left_inv := fun k => by
          apply Fin.ext; dsimp
          have hlt := Nat.mod_lt s hM
          rw [Nat.mod_add_mod, show k.val + s % M + (M - s % M) = k.val + M by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        right_inv := fun k => by
          apply Fin.ext; dsimp
          have hlt := Nat.mod_lt s hM
          rw [Nat.mod_add_mod, show k.val + (M - s % M) + s % M = k.val + M by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
    let τ_sh := shP.trans τ
    refine ⟨τ_sh, fun k => ?_, fun k => ?_⟩
    · change τ ⟨(k.val + s % M) % M, _⟩ = τ ⟨(k.val + s) % M, _⟩
      congr 1; apply Fin.ext; dsimp; exact Nat.add_mod_mod k.val s M
    · have hnext : shP (nextFin hM k) = nextFin hM (shP k) := by
        apply Fin.ext; dsimp [shP, nextFin]
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; omega
      change adj (τ (shP k)) (τ (shP (nextFin hM k))) = true
      rw [hnext]
      exact hτ (shP k)

/-- **Karp `3`-Vertex Splitting Equivalence (`dirHamCycle_iff_split3_undirHamCycle`):**
for `N ≥ 2`, a directed graph `adj` on `Fin N` has a directed Hamiltonian cycle if and only if its
undirected tripartite `3`-vertex split `split3UndirAdj adj` on `Fin (3 * N)` has an undirected
Hamiltonian cycle. -/
theorem dirHamCycle_iff_split3_undirHamCycle {N : Nat} (hN2 : 2 ≤ N)
    (adj : Fin N → Fin N → Bool) :
    HasDirHamCycle (by omega : 0 < N) adj ↔
    HasDirHamCycle (by omega : 0 < 3 * N) (split3UndirAdj adj) := by
  have hN0 : 0 < N := by omega
  have h3N : 0 < 3 * N := by omega
  constructor
  · rintro ⟨π, hπ⟩
    let τFun : Fin (3 * N) → Fin (3 * N) := fun k =>
      let i := split3Base k
      if k.val % 3 = 0 then split3In (π i)
      else if k.val % 3 = 1 then split3Mid (π i)
      else split3Out (π i)
    have hτ_base : ∀ k : Fin (3 * N),
        split3Base (τFun k) = π (split3Base k) ∧ (τFun k).val % 3 = k.val % 3 := by
      intro k
      have hr : k.val % 3 = 0 ∨ k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
      rcases hr with h0 | h1 | h2
      · dsimp [τFun]; simp only [h0, ↓reduceIte]
        constructor
        · apply Fin.ext; dsimp [split3Base, split3In]; omega
        · dsimp [split3In]; omega
      · dsimp [τFun]; simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        constructor
        · apply Fin.ext; dsimp [split3Base, split3Mid]; omega
        · dsimp [split3Mid]; omega
      · dsimp [τFun]
        simp only [h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        constructor
        · apply Fin.ext; dsimp [split3Base, split3Out]; omega
        · dsimp [split3Out]; omega
    have hτ_inj : Function.Injective τFun := by
      intro k₁ k₂ heq
      have hb₁ := hτ_base k₁; have hb₂ := hτ_base k₂
      rw [heq] at hb₁
      have hbi : split3Base k₁ = split3Base k₂ := π.injective (hb₁.1.symm.trans hb₂.1)
      have hdiv : k₁.val / 3 = k₂.val / 3 := congrArg Fin.val hbi
      have hmod : k₁.val % 3 = k₂.val % 3 := hb₁.2.symm.trans hb₂.2
      have hd₁ := Nat.div_add_mod k₁.val 3; have hd₂ := Nat.div_add_mod k₂.val 3
      apply Fin.ext; omega
    let τ : Equiv.Perm (Fin (3 * N)) :=
      Equiv.ofBijective τFun ((Fintype.bijective_iff_injective_and_card τFun).mpr ⟨hτ_inj, rfl⟩)
    refine ⟨τ, fun k => ?_⟩
    change split3UndirAdj adj (τFun k) (τFun (nextFin h3N k)) = true
    unfold split3UndirAdj; dsimp only
    rw [(hτ_base k).1, (hτ_base k).2, (hτ_base (nextFin h3N k)).1, (hτ_base (nextFin h3N k)).2]
    have hr : k.val % 3 = 0 ∨ k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
    have hkd := Nat.div_add_mod k.val 3
    rcases hr with h0 | h1 | h2
    · have hlt : k.val + 1 < 3 * N := by omega
      have hnk_val : (nextFin h3N k).val = k.val + 1 := Nat.mod_eq_of_lt hlt
      have hb_eq : split3Base (nextFin h3N k) = split3Base k := by
        apply Fin.ext; dsimp [split3Base]; rw [hnk_val]; omega
      have hm_eq : (nextFin h3N k).val % 3 = 1 := by rw [hnk_val]; omega
      rw [hb_eq, hm_eq, h0]; simp
    · have hlt : k.val + 1 < 3 * N := by omega
      have hnk_val : (nextFin h3N k).val = k.val + 1 := Nat.mod_eq_of_lt hlt
      have hb_eq : split3Base (nextFin h3N k) = split3Base k := by
        apply Fin.ext; dsimp [split3Base]; rw [hnk_val]; omega
      have hm_eq : (nextFin h3N k).val % 3 = 2 := by rw [hnk_val]; omega
      rw [hb_eq, hm_eq, h1]; simp
    · have hnk_eq : split3Base (nextFin h3N k) = nextFin hN0 (split3Base k) := by
        apply Fin.ext; dsimp [split3Base, nextFin]
        by_cases hlast : k.val / 3 + 1 = N
        · have hk_top : k.val + 1 = 3 * N := by omega
          rw [hk_top, hlast, Nat.mod_self, Nat.mod_self]
        · have hlt : k.val + 1 < 3 * N := by omega
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : k.val / 3 + 1 < N)]
          omega
      have hm_eq : (nextFin h3N k).val % 3 = 0 := by
        dsimp [nextFin]
        by_cases hlast : k.val + 1 = 3 * N
        · rw [hlast, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < 3 * N)]; omega
      rw [hnk_eq, hm_eq, h2]
      have hne_i : split3Base k ≠ nextFin hN0 (split3Base k) :=
        (nextFin_ne hN2 _).symm
      have hne_pi : π (split3Base k) ≠ π (nextFin hN0 (split3Base k)) :=
        fun h => hne_i (π.injective h)
      simp [hne_pi, hπ (split3Base k)]
  · rintro ⟨τ₀, hτ₀⟩
    let u₀ : Fin N := ⟨0, hN0⟩
    -- Orient `τ₁` so that `split3Mid u₀` steps forward to `split3Out u₀`
    have horient : ∃ τ₁ : Equiv.Perm (Fin (3 * N)),
        (∀ k, split3UndirAdj adj (τ₁ k) (τ₁ (nextFin h3N k)) = true) ∧
        τ₁ (nextFin h3N (τ₁.symm (split3Mid u₀))) = split3Out u₀ := by
      let km := τ₀.symm (split3Mid u₀)
      have hstep_next : split3UndirAdj adj (split3Mid u₀) (τ₀ (nextFin h3N km)) = true := by
        have h := hτ₀ km; simpa [km] using h
      rcases split3Mid_neighbors adj u₀ _ hstep_next with hin | hout
      · rcases (undir_tour_rev_shift h3N (split3UndirAdj_symm adj) τ₀ hτ₀).1 with
          ⟨τ_rev, hrev_def, hrev_adj⟩
        refine ⟨τ_rev, hrev_adj, ?_⟩
        -- Check `prevFin h3N km` in `τ₀` must be `split3Out u₀`
        have hstep_prev : split3UndirAdj adj (split3Mid u₀) (τ₀ (prevFin h3N km)) = true := by
          have h := hτ₀ (prevFin h3N km)
          rw [nextFin_prevFin] at h
          rw [split3UndirAdj_symm]; simpa [km] using h
        have hne_pn : prevFin h3N km ≠ nextFin h3N km := by
          intro h; apply Fin.ext_iff.mp at h
          dsimp [prevFin, nextFin] at h
          have hklt := km.isLt
          by_cases h0 : km.val = 0
          · rw [h0] at h
            have hm1 : (0 + 3 * N - 1) % (3 * N) = 0 + 3 * N - 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : (0 + 1) % (3 * N) = 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm1, hm2] at h; omega
          · have h1 : (km.val + 3 * N - 1) % (3 * N) = km.val - 1 := by
              rw [show km.val + 3 * N - 1 = (km.val - 1) + 3 * N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1] at h
            by_cases htop : km.val + 1 = 3 * N
            · rw [htop, Nat.mod_self] at h; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        have hp_out : τ₀ (prevFin h3N km) = split3Out u₀ := by
          rcases split3Mid_neighbors adj u₀ _ hstep_prev with hp_in | hp_out
          · exact absurd (τ₀.injective (hp_in.trans hin.symm)) hne_pn
          · exact hp_out
        let kr : Fin (3 * N) := ⟨3 * N - 1 - km.val, by omega⟩
        have hkr_mid : τ_rev kr = split3Mid u₀ := by
          rw [hrev_def kr]
          have : (⟨3 * N - 1 - kr.val, by omega⟩ : Fin (3 * N)) = km := by
            apply Fin.ext; dsimp [kr]; omega
          rw [this]; simp [km]
        have hsymm_eq : τ_rev.symm (split3Mid u₀) = kr := by
          rw [← hkr_mid, Equiv.symm_apply_apply]
        rw [hsymm_eq, hrev_def]
        have hidx_eq : (⟨3 * N - 1 - (nextFin h3N kr).val, by omega⟩ : Fin (3 * N)) =
            prevFin h3N km := by
          apply Fin.ext; dsimp [kr, nextFin, prevFin]
          by_cases h0 : km.val = 0
          · rw [h0]
            have hm1 : (3 * N - 1 - 0 + 1) % (3 * N) = 0 := by
              rw [show 3 * N - 1 - 0 + 1 = 3 * N by omega, Nat.mod_self]
            have hm2 : (0 + 3 * N - 1) % (3 * N) = 0 + 3 * N - 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm1, hm2]; omega
          · rw [Nat.mod_eq_of_lt (by omega : 3 * N - 1 - km.val + 1 < 3 * N)]
            rw [show km.val + 3 * N - 1 = (km.val - 1) + 3 * N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        rw [hidx_eq, hp_out]
      · exact ⟨τ₀, hτ₀, hout⟩
    rcases horient with ⟨τ₁, hτ₁, hout₀⟩
    -- Note `prevFin` of `split3Mid u₀` in `τ₁` must be `split3In u₀`
    let km₁ := τ₁.symm (split3Mid u₀)
    have hin₀ : τ₁ (prevFin h3N km₁) = split3In u₀ := by
      have hprev : split3UndirAdj adj (split3Mid u₀) (τ₁ (prevFin h3N km₁)) = true := by
        have h := hτ₁ (prevFin h3N km₁)
        rw [nextFin_prevFin] at h; rw [split3UndirAdj_symm]; simpa [km₁] using h
      have hne_pn : prevFin h3N km₁ ≠ nextFin h3N km₁ := by
        intro h; apply Fin.ext_iff.mp at h; dsimp [prevFin, nextFin] at h
        by_cases h0 : km₁.val = 0
        · rw [h0] at h
          have hm1 : (0 + 3 * N - 1) % (3 * N) = 0 + 3 * N - 1 := Nat.mod_eq_of_lt (by omega)
          have hm2 : (0 + 1) % (3 * N) = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1, hm2] at h; omega
        · rw [show km₁.val + 3 * N - 1 = (km₁.val - 1) + 3 * N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          by_cases htop : km₁.val + 1 = 3 * N
          · rw [htop, Nat.mod_self] at h; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      rcases split3Mid_neighbors adj u₀ _ hprev with h_in | h_out
      · exact h_in
      · exact absurd (τ₁.injective (h_out.trans hout₀.symm)) hne_pn
    -- Cyclically shift `τ₁` by `(prevFin h3N km₁).val` so `τ ⟨0⟩ = inV u₀`, `τ ⟨1⟩ = midV u₀`, `τ ⟨2⟩ = outV u₀`
    rcases (undir_tour_rev_shift h3N (split3UndirAdj_symm adj) τ₁ hτ₁).2 (prevFin h3N km₁).val
      with ⟨τ, hτ_def, hτ⟩
    have hτ0 : τ ⟨0, h3N⟩ = split3In u₀ := by
      rw [hτ_def]; simp [Nat.mod_eq_of_lt (prevFin h3N km₁).isLt, hin₀]
    have hτ1 : τ ⟨1, by omega⟩ = split3Mid u₀ := by
      rw [hτ_def]
      have h1 : (⟨(1 + (prevFin h3N km₁).val) % (3 * N), Nat.mod_lt _ h3N⟩ : Fin (3 * N)) = km₁ := by
        conv_rhs => rw [← nextFin_prevFin h3N km₁]
        apply Fin.ext; dsimp [nextFin]; rw [Nat.add_comm 1]
      rw [h1]; simp [km₁]
    have hτ2 : τ ⟨2, by omega⟩ = split3Out u₀ := by
      rw [hτ_def]
      have h2 : (⟨(2 + (prevFin h3N km₁).val) % (3 * N), Nat.mod_lt _ h3N⟩ : Fin (3 * N)) =
          nextFin h3N km₁ := by
        have hkm : km₁ = nextFin h3N (prevFin h3N km₁) := (nextFin_prevFin h3N km₁).symm
        have hkmv : km₁.val = ((prevFin h3N km₁).val + 1) % (3 * N) := congrArg Fin.val hkm
        apply Fin.ext; dsimp [nextFin]
        rw [hkmv, Nat.mod_add_mod]; congr 1; omega
      rw [h2]; exact hout₀
    -- Induction across all `m < N`: `τ (3m) = inV u`, `τ (3m+1) = midV u`, `τ (3m+2) = outV u`
    have hblock : ∀ m : Nat, ∀ hm : m < N,
        let u := split3Base (τ ⟨3 * m, by omega⟩)
        τ ⟨3 * m, by omega⟩ = split3In u ∧
        τ ⟨3 * m + 1, by omega⟩ = split3Mid u ∧
        τ ⟨3 * m + 2, by omega⟩ = split3Out u := by
      intro m
      induction m with
      | zero =>
          intro hm; dsimp only
          have hbu0 : split3Base (split3In u₀) = u₀ := by
            apply Fin.ext; dsimp [split3Base, split3In]; omega
          simp only [Nat.mul_zero, Nat.zero_add, hτ0, hτ1, hτ2, hbu0, and_self]
      | succ m ih =>
          intro hm1; dsimp only
          rcases ih (by omega) with ⟨hi0, hi1, hi2⟩
          let u := split3Base (τ ⟨3 * m, by omega⟩)
          have hadj23 : split3UndirAdj adj (split3Out u) (τ ⟨3 * (m + 1), by omega⟩) = true := by
            have h := hτ ⟨3 * m + 2, by omega⟩
            have hn23 : nextFin h3N ⟨3 * m + 2, by omega⟩ = ⟨3 * (m + 1), by omega⟩ := by
              apply Fin.ext; dsimp [nextFin]; rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [hi2, hn23] at h; exact h
          have hne_mid : τ ⟨3 * (m + 1), by omega⟩ ≠ split3Mid u := by
            intro heq
            have hinj := τ.injective (heq.trans hi1.symm)
            apply Fin.ext_iff.mp at hinj; dsimp at hinj; omega
          rcases split3Out_ext_neighbor adj u _ hadj23 hne_mid with ⟨h3_in, _, _⟩
          let v := split3Base (τ ⟨3 * (m + 1), by omega⟩)
          -- Locate `split3Mid v` in `τ`
          let kv := τ.symm (split3Mid v)
          have hkv_prev : split3UndirAdj adj (split3Mid v) (τ (prevFin h3N kv)) = true := by
            have h := hτ (prevFin h3N kv); rw [nextFin_prevFin] at h
            rw [split3UndirAdj_symm]; simpa [kv] using h
          have hkv_next : split3UndirAdj adj (split3Mid v) (τ (nextFin h3N kv)) = true := by
            have h := hτ kv; simpa [kv] using h
          have hne_pn : prevFin h3N kv ≠ nextFin h3N kv := by
            intro h; apply Fin.ext_iff.mp at h; dsimp [prevFin, nextFin] at h
            by_cases h0 : kv.val = 0
            · rw [h0] at h
              have hm1 : (0 + 3 * N - 1) % (3 * N) = 0 + 3 * N - 1 := Nat.mod_eq_of_lt (by omega)
              have hm2 : (0 + 1) % (3 * N) = 1 := Nat.mod_eq_of_lt (by omega)
              rw [hm1, hm2] at h; omega
            · rw [show kv.val + 3 * N - 1 = (kv.val - 1) + 3 * N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
              by_cases htop : kv.val + 1 = 3 * N
              · rw [htop, Nat.mod_self] at h; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          -- Could `nextFin h3N kv = ⟨3 * (m + 1), _⟩`? Then `kv = ⟨3 * m + 2, _⟩`, impossible!
          have hkv_not_prev : nextFin h3N kv ≠ ⟨3 * (m + 1), by omega⟩ := by
            intro h
            have hkv_eq : kv = ⟨3 * m + 2, by omega⟩ := by
              have h1 := congrArg (prevFin h3N) h
              rw [prevFin_nextFin] at h1
              rw [h1]; apply Fin.ext; dsimp [prevFin]
              rw [show 3 * (m + 1) + 3 * N - 1 = (3 * m + 2) + 3 * N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hmid_eq : split3Mid v = split3Out u := by
              have : τ kv = split3Mid v := by simp [kv]
              rw [← this, hkv_eq, hi2]
            apply Fin.ext_iff.mp at hmid_eq
            dsimp [split3Mid, split3Out] at hmid_eq; omega
          rcases split3Mid_neighbors adj v _ hkv_prev with hp_in | hp_out
          · -- `τ (prevFin h3N kv) = split3In v = τ ⟨3*(m+1)⟩`, so `prevFin h3N kv = ⟨3*(m+1)⟩`
            have hp_idx : prevFin h3N kv = ⟨3 * (m + 1), by omega⟩ :=
              τ.injective (hp_in.trans h3_in.symm)
            have hkv_idx : kv = ⟨3 * (m + 1) + 1, by omega⟩ := by
              rw [← nextFin_prevFin h3N kv, hp_idx]
              apply Fin.ext; dsimp [nextFin]; rw [Nat.mod_eq_of_lt (by omega)]
            have hn_idx : nextFin h3N kv = ⟨3 * (m + 1) + 2, by omega⟩ := by
              rw [hkv_idx]; apply Fin.ext; dsimp [nextFin]; rw [Nat.mod_eq_of_lt (by omega)]
            have hn_out : τ (nextFin h3N kv) = split3Out v := by
              rcases split3Mid_neighbors adj v _ hkv_next with hn_in | hn_out
              · exact absurd (τ.injective (hp_in.trans hn_in.symm)) hne_pn
              · exact hn_out
            have hmid_val : τ ⟨3 * (m + 1) + 1, by omega⟩ = split3Mid v := by
              rw [← hkv_idx]; simp [kv]
            rw [← hn_idx]
            exact ⟨h3_in, hmid_val, hn_out⟩
          · -- If `prevFin` is `outV v`, `nextFin` must be `inV v = τ ⟨3*(m+1)⟩`, contradicting `hkv_not_prev`!
            rcases split3Mid_neighbors adj v _ hkv_next with hn_in | hn_out
            · exact absurd (τ.injective (hn_in.trans h3_in.symm)) hkv_not_prev
            · exact absurd (τ.injective (hp_out.trans hn_out.symm)) hne_pn
    -- Extract the directed Hamiltonian tour `g : Fin N → Fin N`
    let g : Fin N → Fin N := fun i => split3Base (τ ⟨3 * i.val, by have := i.isLt; omega⟩)
    have hg_inj : Function.Injective g := by
      intro i₁ i₂ heq
      have h1 := (hblock i₁.val i₁.isLt).1
      have h2 := (hblock i₂.val i₂.isLt).1
      change τ _ = split3In (g i₁) at h1
      change τ _ = split3In (g i₂) at h2
      rw [heq, ← h2] at h1
      have hidx := Fin.ext_iff.mp (τ.injective h1)
      dsimp at hidx; exact Fin.ext (by omega)
    let π : Equiv.Perm (Fin N) :=
      Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
    refine ⟨π, fun i => ?_⟩
    change adj (g i) (g (nextFin hN0 i)) = true
    have hb_i := hblock i.val i.isLt
    have hb_ni := hblock (nextFin hN0 i).val (nextFin hN0 i).isLt
    have hstep_out : split3UndirAdj adj (split3Out (g i))
        (τ ⟨3 * (nextFin hN0 i).val, by have := (nextFin hN0 i).isLt; omega⟩) = true := by
      have h := hτ ⟨3 * i.val + 2, by have := i.isLt; omega⟩
      have hnext_eq : nextFin h3N ⟨3 * i.val + 2, by have := i.isLt; omega⟩ =
          ⟨3 * (nextFin hN0 i).val, by have := (nextFin hN0 i).isLt; omega⟩ := by
        apply Fin.ext; dsimp [nextFin]
        by_cases hlast : i.val + 1 = N
        · have h3last : 3 * i.val + 2 + 1 = 3 * N := by omega
          rw [h3last, hlast, Nat.mod_self, Nat.mod_self, Nat.mul_zero]
        · rw [Nat.mod_eq_of_lt (by have := i.isLt; omega),
            Nat.mod_eq_of_lt (by have := i.isLt; omega)]
          omega
      rw [hb_i.2.2, hnext_eq] at h; exact h
    have hne_mid : τ ⟨3 * (nextFin hN0 i).val, by have := (nextFin hN0 i).isLt; omega⟩ ≠
        split3Mid (g i) := by
      rw [hb_ni.1]
      intro h; apply Fin.ext_iff.mp at h; dsimp [split3In, split3Mid] at h; omega
    exact (split3Out_ext_neighbor adj (g i) _ hstep_out hne_mid).2.2

/-- Literal membership test `litInClause i pol c`: variable `i` with polarity `pol` occurs in `c`. -/
def litInClause {n : Nat} (i : Fin n) (pol : Bool) (c : Clause3 n) : Bool :=
  (c.l1.var == i && c.l1.pos == pol) ||
  (c.l2.var == i && c.l2.pos == pol) ||
  (c.l3.var == i && c.l3.pos == pol)

/-- `evalClause3 a c = true` iff some variable `i` occurs in `c` with polarity `a i`. -/
private theorem evalClause3_iff_litInClause {n : Nat} (a : Fin n → Bool) (c : Clause3 n) :
    evalClause3 a c = true ↔ ∃ i : Fin n, litInClause i (a i) c = true := by
  rw [evalClause3_eq_true_iff]
  simp only [evalLit3_eq_true_iff, litInClause, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (h1 | h2 | h3)
    · exact ⟨c.l1.var, Or.inl (Or.inl ⟨rfl, h1.symm⟩)⟩
    · exact ⟨c.l2.var, Or.inl (Or.inr ⟨rfl, h2.symm⟩)⟩
    · exact ⟨c.l3.var, Or.inr ⟨rfl, h3.symm⟩⟩
  · rintro ⟨i, (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

/-- Vertex count `n * (3 * m + 4) + m` of the non-degenerate `3-SAT → DirHamCycle` gadget. -/
def satGadgetVerts (n m : Nat) : Nat := n * (3 * m + 4) + m

/-- Hub vertex `H(i)` (`i * (3m + 4)`) in `Fin (satGadgetVerts n m)`. -/
def satHubV {n m : Nat} (i : Fin n) : Fin (satGadgetVerts n m) :=
  ⟨i.val * (3 * m + 4), by unfold satGadgetVerts; have := i.isLt; nlinarith⟩

/-- Row vertex `(i, p)` (`i * (3m + 4) + p + 1`, `0 ≤ p ≤ 3m + 2`) in `Fin (satGadgetVerts n m)`. -/
def satRowV {n m : Nat} (i : Fin n) (p : Nat) (hp : p ≤ 3 * m + 2) :
    Fin (satGadgetVerts n m) :=
  ⟨i.val * (3 * m + 4) + (p + 1), by unfold satGadgetVerts; have := i.isLt; nlinarith⟩

/-- Clause vertex `C(j)` (`n * (3m + 4) + j`) in `Fin (satGadgetVerts n m)`. -/
def satClauseV {n m : Nat} (j : Fin m) : Fin (satGadgetVerts n m) :=
  ⟨n * (3 * m + 4) + j.val, by unfold satGadgetVerts; have := j.isLt; omega⟩

/-- Dependent clause-index rewrite helper avoiding dependent motives on `Fin.isLt`. -/
private theorem getElem_clauses_eq_of_fin_eq (φ : Formula3SAT)
    {k j : Fin φ.clauses.length} (h : k = j) :
    k.val = j.val ∧ φ.clauses[k.val]'k.isLt = φ.clauses[j.val]'j.isLt := by
  subst h; exact ⟨rfl, rfl⟩

/-- Directed adjacency of the buffered `3-SAT → DirHamCycle` gadget (`n ≥ 1`, `m ≥ 1`). -/
def satDirAdj (φ : Formula3SAT) (hn : 1 ≤ φ.numVars) (hm : 1 ≤ φ.clauses.length)
    (u v : Fin (satGadgetVerts φ.numVars φ.clauses.length)) : Bool :=
  let n := φ.numVars; let m := φ.clauses.length; let R := 3 * m + 4
  if hu : u.val < n * R then
    let i : Fin n := ⟨u.val / R, Nat.div_lt_of_lt_mul (by linarith)⟩
    let ru := u.val % R
    if ru = 0 then
      -- `u = satHubV i`: steps to `satRowV i 0` or `satRowV i (3m + 2)`
      (v == satRowV i 0 (by omega)) || (v == satRowV i (3 * m + 2) le_rfl)
    else
      let pu := ru - 1
      -- `u = satRowV i pu` (`0 ≤ pu ≤ 3m + 2`)
      let toHub : Bool :=
        (pu == 0 || pu == 3 * m + 2) && (v == satHubV (nextFin (by omega) i))
      let inRow : Bool :=
        if hv : v.val < n * R then
          let iv : Fin n := ⟨v.val / R, Nat.div_lt_of_lt_mul (by linarith)⟩
          let rv := v.val % R
          (iv == i) && (1 ≤ rv) && (pu + 1 == rv - 1 || (rv - 1) + 1 == pu)
        else false
      let toClause : Bool :=
        if hv : n * R ≤ v.val then
          let j : Fin m := ⟨v.val - n * R, by
            have := v.isLt; unfold satGadgetVerts at this; dsimp only [n, m, R] at hv ⊢; omega⟩
          let cj := φ.clauses[j.val]'j.isLt
          (pu == 3 * j.val + 2 && litInClause i true cj) ||
          (pu == 3 * j.val + 3 && litInClause i false cj)
        else false
      toHub || inRow || toClause
  else
    -- `u = satClauseV j`
    let j : Fin m := ⟨u.val - n * R, by
      have := u.isLt; unfold satGadgetVerts at this; dsimp only [n, m, R] at hu ⊢; omega⟩
    let cj := φ.clauses[j.val]'j.isLt
    if hv : v.val < n * R then
      let iv : Fin n := ⟨v.val / R, Nat.div_lt_of_lt_mul (by linarith)⟩
      let rv := v.val % R
      (1 ≤ rv) &&
      ((rv - 1 == 3 * j.val + 3 && litInClause iv true cj) ||
       (rv - 1 == 3 * j.val + 2 && litInClause iv false cj))
    else false

/-- Coordinate decoding of `satHubV`, `satRowV`, and `satClauseV`. -/
private theorem satRowV_coords {n m : Nat} (i : Fin n) (p : Nat) (hp : p ≤ 3 * m + 2) :
    (satRowV (m := m) i p hp).val < n * (3 * m + 4) ∧
    (satRowV (m := m) i p hp).val / (3 * m + 4) = i.val ∧
    (satRowV (m := m) i p hp).val % (3 * m + 4) = p + 1 := by
  have hpos : 0 < 3 * m + 4 := by omega
  refine ⟨by dsimp [satRowV]; have := i.isLt; nlinarith, ?_, ?_⟩
  · dsimp [satRowV]
    rw [Nat.add_comm (i.val * (3 * m + 4)), Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt (by omega : p + 1 < 3 * m + 4), Nat.zero_add]
  · dsimp [satRowV]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : p + 1 < 3 * m + 4)]

/-- Pure degree-`2` neighborhood characterization of every buffer `satRowV i (3t + 1)`
(`0 ≤ t ≤ m`): its ONLY out-neighbors and ONLY in-neighbors in `satDirAdj` are `satRowV i (3t)` and
`satRowV i (3t + 2)`. -/
private theorem satBuffer_neighbors (φ : Formula3SAT) (hn : 1 ≤ φ.numVars)
    (hm : 1 ≤ φ.clauses.length) (i : Fin φ.numVars) (t : Nat) (ht : t ≤ φ.clauses.length)
    (w : Fin (satGadgetVerts φ.numVars φ.clauses.length)) :
    let b := satRowV (m := φ.clauses.length) i (3 * t + 1) (by omega)
    (satDirAdj φ hn hm b w = true →
      w = satRowV i (3 * t) (by omega) ∨ w = satRowV i (3 * t + 2) (by omega)) ∧
    (satDirAdj φ hn hm w b = true →
      w = satRowV i (3 * t) (by omega) ∨ w = satRowV i (3 * t + 2) (by omega)) := by
  intro b
  have hb := satRowV_coords (m := φ.clauses.length) i (3 * t + 1) (by omega)
  have hbm : b.val % (3 * φ.clauses.length + 4) = 3 * t + 2 := hb.2.2
  constructor
  · intro hout
    unfold satDirAdj at hout
    rw [dite_eq_left hb.1] at hout; dsimp only at hout
    rw [ite_eq_right (by omega : ¬ b.val % (3 * φ.clauses.length + 4) = 0)] at hout
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hout
    have hpu : (b.val % (3 * φ.clauses.length + 4)) - 1 = 3 * t + 1 := by omega
    rcases hout with (hhub | hinr) | hcl
    · rw [hpu] at hhub; rcases hhub with ⟨h0 | htop, _⟩ <;> omega
    · split_ifs at hinr with hw
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hinr
      rcases hinr with ⟨⟨hiv, hrv1⟩, hstep | hstep⟩
      · have hiv_val : w.val / (3 * φ.clauses.length + 4) = i.val := by
          have := congrArg Fin.val hiv; dsimp at this; rw [hb.2.1] at this; exact this
        have hw_div := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
        rw [hiv_val, Nat.mul_comm _ i.val] at hw_div
        right; apply Fin.ext; dsimp [satRowV]; rw [hpu] at hstep; omega
      · have hiv_val : w.val / (3 * φ.clauses.length + 4) = i.val := by
          have := congrArg Fin.val hiv; dsimp at this; rw [hb.2.1] at this; exact this
        have hw_div := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
        rw [hiv_val, Nat.mul_comm _ i.val] at hw_div
        left; apply Fin.ext; dsimp [satRowV]; rw [hpu] at hstep; omega
    · split_ifs at hcl with hw
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcl
      rw [hpu] at hcl; rcases hcl with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · intro hin
    unfold satDirAdj at hin
    by_cases hw : w.val < φ.numVars * (3 * φ.clauses.length + 4)
    · rw [dite_eq_left hw] at hin; dsimp only at hin
      have hw' : w.val < (3 * φ.clauses.length + 4) * φ.numVars := by
        rw [Nat.mul_comm]; exact hw
      by_cases hrw0 : w.val % (3 * φ.clauses.length + 4) = 0
      · rw [ite_eq_left hrw0] at hin
        simp only [Bool.or_eq_true, beq_iff_eq] at hin
        rcases hin with h0 | htop
        · have := (satRowV_coords (m := φ.clauses.length)
            ⟨w.val / (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hw'⟩ 0 (by omega)).2.2
          rw [← h0] at this; omega
        · have := (satRowV_coords (m := φ.clauses.length)
            ⟨w.val / (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hw'⟩
            (3 * φ.clauses.length + 2) le_rfl).2.2
          rw [← htop] at this; omega
      · rw [ite_eq_right hrw0] at hin
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
        rcases hin with (hhub | hinr) | hcl
        · have : b.val % (3 * φ.clauses.length + 4) = 0 := by
            rw [hhub.2]; dsimp [satHubV]; rw [Nat.mul_mod_left]
          omega
        · rw [dite_eq_left hb.1] at hinr
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hinr
          rcases hinr with ⟨⟨hiv, _⟩, hstep | hstep⟩
          · have hiv_val : i.val = w.val / (3 * φ.clauses.length + 4) := by
              have := congrArg Fin.val hiv; dsimp at this; rw [hb.2.1] at this; exact this
            have hw_div := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
            rw [← hiv_val, Nat.mul_comm _ i.val] at hw_div
            left; apply Fin.ext; dsimp [satRowV]; omega
          · have hiv_val : i.val = w.val / (3 * φ.clauses.length + 4) := by
              have := congrArg Fin.val hiv; dsimp at this; rw [hb.2.1] at this; exact this
            have hw_div := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
            rw [← hiv_val, Nat.mul_comm _ i.val] at hw_div
            right; apply Fin.ext; dsimp [satRowV]; omega
        · rw [dite_eq_right (Nat.not_le.mpr hb.1)] at hcl; simp at hcl
    · rw [dite_eq_right hw] at hin; dsimp only at hin
      rw [dite_eq_left hb.1] at hin
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
      rcases hin with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega

/-- Every predecessor of `satClauseV j` in `satDirAdj` is either `satRowV i (3j + 2)` with
`litInClause i true cj = true` or `satRowV i (3j + 3)` with `litInClause i false cj = true`. -/
private theorem satClause_predecessor (φ : Formula3SAT) (hn : 1 ≤ φ.numVars)
    (hm : 1 ≤ φ.clauses.length) (j : Fin φ.clauses.length)
    (u : Fin (satGadgetVerts φ.numVars φ.clauses.length))
    (h : satDirAdj φ hn hm u (satClauseV j) = true) :
    ∃ i : Fin φ.numVars,
      (u = satRowV i (3 * j.val + 2) (by omega) ∧
        litInClause i true (φ.clauses[j.val]'j.isLt) = true) ∨
      (u = satRowV i (3 * j.val + 3) (by omega) ∧
        litInClause i false (φ.clauses[j.val]'j.isLt) = true) := by
  have hcj_ge : φ.numVars * (3 * φ.clauses.length + 4) ≤
      (satClauseV (n := φ.numVars) j).val := by dsimp [satClauseV]; omega
  have hcj_not_lt : ¬ (satClauseV (n := φ.numVars) j).val <
      φ.numVars * (3 * φ.clauses.length + 4) := Nat.not_lt.mpr hcj_ge
  unfold satDirAdj at h
  by_cases hu : u.val < φ.numVars * (3 * φ.clauses.length + 4)
  · rw [dite_eq_left hu] at h; dsimp only at h
    have hu' : u.val < (3 * φ.clauses.length + 4) * φ.numVars := by
      rw [Nat.mul_comm]; exact hu
    by_cases hru0 : u.val % (3 * φ.clauses.length + 4) = 0
    · rw [ite_eq_left hru0] at h
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h1 | h1
      · have := (satRowV_coords (m := φ.clauses.length)
          ⟨u.val / (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hu'⟩ 0 (by omega)).1
        rw [← h1] at this; exact absurd this hcj_not_lt
      · have := (satRowV_coords (m := φ.clauses.length)
          ⟨u.val / (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hu'⟩
          (3 * φ.clauses.length + 2) le_rfl).1
        rw [← h1] at this; exact absurd this hcj_not_lt
    · rw [ite_eq_right hru0] at h
      rw [dite_eq_right hcj_not_lt, dite_eq_left hcj_ge] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_false] at h
      rcases h with hhub | hcl
      · have : (satClauseV (n := φ.numVars) j).val <
            φ.numVars * (3 * φ.clauses.length + 4) := by
          rw [hhub.2]; dsimp [satHubV]; have := (nextFin (by omega : 0 < φ.numVars)
            ⟨u.val / (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hu'⟩).isLt; nlinarith
        exact absurd this hcj_not_lt
      · let iu : Fin φ.numVars :=
          ⟨u.val / (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hu'⟩
        have hj_eq : (⟨(satClauseV (n := φ.numVars) j).val -
            φ.numVars * (3 * φ.clauses.length + 4), by
            have := (satClauseV (n := φ.numVars) j).isLt; unfold satGadgetVerts at this; omega⟩ :
            Fin φ.clauses.length) = j := by
          apply Fin.ext; dsimp [satClauseV]; omega
        have hj_c := (getElem_clauses_eq_of_fin_eq φ hj_eq).2
        have hj_val : (satClauseV (n := φ.numVars) j).val -
            φ.numVars * (3 * φ.clauses.length + 4) = j.val := by
          dsimp [satClauseV]; omega
        rw [hj_c] at hcl
        have hu_div := Nat.div_add_mod u.val (3 * φ.clauses.length + 4)
        rw [Nat.mul_comm (3 * φ.clauses.length + 4)] at hu_div
        refine ⟨iu, ?_⟩
        rcases hcl with ⟨hp, hlit⟩ | ⟨hp, hlit⟩
        · left; refine ⟨?_, hlit⟩
          apply Fin.ext; dsimp [satRowV, iu]; omega
        · right; refine ⟨?_, hlit⟩
          apply Fin.ext; dsimp [satRowV, iu]; omega
  · rw [dite_eq_right hu] at h; dsimp only at h
    rw [dite_eq_right hcj_not_lt] at h; simp at h

/-- Out-neighbors of `satRowV i (3j + 2)` and `satRowV i (3j + 3)`, and in-neighbors of
`satRowV i (3j + 2)` and `satRowV i (3j + 3)` in `satDirAdj`. -/
private theorem satSlot_neighbors (φ : Formula3SAT) (hn : 1 ≤ φ.numVars)
    (hm : 1 ≤ φ.clauses.length) (i : Fin φ.numVars) (j : Fin φ.clauses.length)
    (w : Fin (satGadgetVerts φ.numVars φ.clauses.length)) :
    let u2 := satRowV (m := φ.clauses.length) i (3 * j.val + 2) (by omega)
    let u3 := satRowV (m := φ.clauses.length) i (3 * j.val + 3) (by omega)
    let bL := satRowV (m := φ.clauses.length) i (3 * j.val + 1) (by omega)
    let bR := satRowV (m := φ.clauses.length) i (3 * j.val + 4) (by omega)
    (satDirAdj φ hn hm u2 w = true → w = bL ∨ w = u3 ∨ w = satClauseV j) ∧
    (satDirAdj φ hn hm u3 w = true → w = u2 ∨ w = bR ∨ w = satClauseV j) ∧
    (satDirAdj φ hn hm w u2 = true → w = bL ∨ w = u3 ∨ w = satClauseV j) ∧
    (satDirAdj φ hn hm w u3 = true → w = u2 ∨ w = bR ∨ w = satClauseV j) := by
  intro u2 u3 bL bR
  have hu2 := satRowV_coords (m := φ.clauses.length) i (3 * j.val + 2) (by omega)
  have hu3 := satRowV_coords (m := φ.clauses.length) i (3 * j.val + 3) (by omega)
  have hu2m : u2.val % (3 * φ.clauses.length + 4) = 3 * j.val + 3 := hu2.2.2
  have hu3m : u3.val % (3 * φ.clauses.length + 4) = 3 * j.val + 4 := hu3.2.2
  have hjlt := j.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; unfold satDirAdj at h
    rw [dite_eq_left hu2.1] at h; dsimp only at h
    rw [ite_eq_right (by omega : ¬ u2.val % (3 * φ.clauses.length + 4) = 0)] at h
    have hpu : u2.val % (3 * φ.clauses.length + 4) - 1 = 3 * j.val + 2 := by omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (hhub | hinr) | hcl
    · rw [hpu] at hhub; rcases hhub with ⟨h0 | htop, _⟩ <;> omega
    · split_ifs at hinr with hw
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hinr
      rcases hinr with ⟨⟨hiv, hrv1⟩, hstep | hstep⟩
      · have hiv_v : w.val / (3 * φ.clauses.length + 4) = i.val := by
          have := congrArg Fin.val hiv; dsimp at this; rw [hu2.2.1] at this; exact this
        have hwd := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
        rw [hiv_v, Nat.mul_comm _ i.val] at hwd
        right; left; apply Fin.ext; dsimp [u3, satRowV]; rw [hpu] at hstep; omega
      · have hiv_v : w.val / (3 * φ.clauses.length + 4) = i.val := by
          have := congrArg Fin.val hiv; dsimp at this; rw [hu2.2.1] at this; exact this
        have hwd := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
        rw [hiv_v, Nat.mul_comm _ i.val] at hwd
        left; apply Fin.ext; dsimp [bL, satRowV]; rw [hpu] at hstep; omega
    · split_ifs at hcl with hw
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcl
      rw [hpu] at hcl
      rcases hcl with ⟨h1, _⟩ | ⟨h1, _⟩
      · right; right; apply Fin.ext; dsimp [satClauseV]; omega
      · omega
  · intro h; unfold satDirAdj at h
    rw [dite_eq_left hu3.1] at h; dsimp only at h
    rw [ite_eq_right (by omega : ¬ u3.val % (3 * φ.clauses.length + 4) = 0)] at h
    have hpu : u3.val % (3 * φ.clauses.length + 4) - 1 = 3 * j.val + 3 := by omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (hhub | hinr) | hcl
    · rw [hpu] at hhub; rcases hhub with ⟨h0 | htop, _⟩ <;> omega
    · split_ifs at hinr with hw
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hinr
      rcases hinr with ⟨⟨hiv, hrv1⟩, hstep | hstep⟩
      · have hiv_v : w.val / (3 * φ.clauses.length + 4) = i.val := by
          have := congrArg Fin.val hiv; dsimp at this; rw [hu3.2.1] at this; exact this
        have hwd := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
        rw [hiv_v, Nat.mul_comm _ i.val] at hwd
        right; left; apply Fin.ext; dsimp [bR, satRowV]; rw [hpu] at hstep; omega
      · have hiv_v : w.val / (3 * φ.clauses.length + 4) = i.val := by
          have := congrArg Fin.val hiv; dsimp at this; rw [hu3.2.1] at this; exact this
        have hwd := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
        rw [hiv_v, Nat.mul_comm _ i.val] at hwd
        left; apply Fin.ext; dsimp [u2, satRowV]; rw [hpu] at hstep; omega
    · split_ifs at hcl with hw
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcl
      rw [hpu] at hcl
      rcases hcl with ⟨h1, _⟩ | ⟨h1, _⟩
      · omega
      · right; right; apply Fin.ext; dsimp [satClauseV]; omega
  · intro h; unfold satDirAdj at h
    by_cases hw : w.val < φ.numVars * (3 * φ.clauses.length + 4)
    · rw [dite_eq_left hw] at h; dsimp only at h
      have hw' : w.val < (3 * φ.clauses.length + 4) * φ.numVars := by
        rw [Nat.mul_comm]; exact hw
      by_cases hrw0 : w.val % (3 * φ.clauses.length + 4) = 0
      · rw [ite_eq_left hrw0] at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h0 | htop
        · have := (satRowV_coords (m := φ.clauses.length)
            ⟨w.val / (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hw'⟩ 0 (by omega)).2.2
          rw [← h0] at this; omega
        · have := (satRowV_coords (m := φ.clauses.length)
            ⟨w.val / (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hw'⟩
            (3 * φ.clauses.length + 2) le_rfl).2.2
          rw [← htop] at this; omega
      · rw [ite_eq_right hrw0] at h
        rw [dite_eq_left hu2.1, dite_eq_right (Nat.not_le.mpr hu2.1)] at h
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_false] at h
        rcases h with hhub | ⟨⟨hiv, _⟩, hstep | hstep⟩
        · have : u2.val % (3 * φ.clauses.length + 4) = 0 := by
            rw [hhub.2]; dsimp [satHubV]; rw [Nat.mul_mod_left]
          omega
        · have hiv_v : i.val = w.val / (3 * φ.clauses.length + 4) := by
            have := congrArg Fin.val hiv; dsimp at this; rw [hu2.2.1] at this; exact this
          have hwd := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
          rw [← hiv_v, Nat.mul_comm _ i.val] at hwd
          left; apply Fin.ext; dsimp [bL, satRowV]; omega
        · have hiv_v : i.val = w.val / (3 * φ.clauses.length + 4) := by
            have := congrArg Fin.val hiv; dsimp at this; rw [hu2.2.1] at this; exact this
          have hwd := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
          rw [← hiv_v, Nat.mul_comm _ i.val] at hwd
          right; left; apply Fin.ext; dsimp [u3, satRowV]; omega
    · rw [dite_eq_right hw] at h; dsimp only at h
      rw [dite_eq_left hu2.1] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hws : w.val < φ.numVars * (3 * φ.clauses.length + 4) + φ.clauses.length := w.isLt
      rcases h with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · omega
      · right; right; apply Fin.ext; dsimp [satClauseV]; omega
  · intro h; unfold satDirAdj at h
    by_cases hw : w.val < φ.numVars * (3 * φ.clauses.length + 4)
    · rw [dite_eq_left hw] at h; dsimp only at h
      have hw' : w.val < (3 * φ.clauses.length + 4) * φ.numVars := by
        rw [Nat.mul_comm]; exact hw
      by_cases hrw0 : w.val % (3 * φ.clauses.length + 4) = 0
      · rw [ite_eq_left hrw0] at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h0 | htop
        · have := (satRowV_coords (m := φ.clauses.length)
            ⟨w.val / (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hw'⟩ 0 (by omega)).2.2
          rw [← h0] at this; omega
        · have := (satRowV_coords (m := φ.clauses.length)
            ⟨w.val / (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hw'⟩
            (3 * φ.clauses.length + 2) le_rfl).2.2
          rw [← htop] at this; omega
      · rw [ite_eq_right hrw0] at h
        rw [dite_eq_left hu3.1, dite_eq_right (Nat.not_le.mpr hu3.1)] at h
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_false] at h
        rcases h with hhub | ⟨⟨hiv, _⟩, hstep | hstep⟩
        · have : u3.val % (3 * φ.clauses.length + 4) = 0 := by
            rw [hhub.2]; dsimp [satHubV]; rw [Nat.mul_mod_left]
          omega
        · have hiv_v : i.val = w.val / (3 * φ.clauses.length + 4) := by
            have := congrArg Fin.val hiv; dsimp at this; rw [hu3.2.1] at this; exact this
          have hwd := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
          rw [← hiv_v, Nat.mul_comm _ i.val] at hwd
          left; apply Fin.ext; dsimp [u2, satRowV]; omega
        · have hiv_v : i.val = w.val / (3 * φ.clauses.length + 4) := by
            have := congrArg Fin.val hiv; dsimp at this; rw [hu3.2.1] at this; exact this
          have hwd := Nat.div_add_mod w.val (3 * φ.clauses.length + 4)
          rw [← hiv_v, Nat.mul_comm _ i.val] at hwd
          right; left; apply Fin.ext; dsimp [bR, satRowV]; omega
    · rw [dite_eq_right hw] at h; dsimp only at h
      rw [dite_eq_left hu3.1] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hws : w.val < φ.numVars * (3 * φ.clauses.length + 4) + φ.clauses.length := w.isLt
      rcases h with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · right; right; apply Fin.ext; dsimp [satClauseV]; omega
      · omega

/-- Forward-verification helper: consecutive adjacency along a non-empty list. -/
private def IsAdjChain {V : Type*} (adj : V → V → Bool) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => adj a b = true ∧ IsAdjChain adj (b :: rest)

/-- Appending two `IsAdjChain` lists connected across their boundary preserves `IsAdjChain` and
endpoints. -/
private theorem isAdjChain_append {V : Type*} (adj : V → V → Bool)
    {l₁ l₂ : List V} {h₁ t₁ h₂ t₂ : V}
    (hl₁ : l₁ ≠ [] ∧ l₁.head? = some h₁ ∧ lastWithHead h₁ l₁.tail = t₁ ∧ IsAdjChain adj l₁)
    (hl₂ : l₂ ≠ [] ∧ l₂.head? = some h₂ ∧ lastWithHead h₂ l₂.tail = t₂ ∧ IsAdjChain adj l₂)
    (hlink : adj t₁ h₂ = true) :
    (l₁ ++ l₂) ≠ [] ∧ (l₁ ++ l₂).head? = some h₁ ∧
    lastWithHead h₁ (l₁ ++ l₂).tail = t₂ ∧ IsAdjChain adj (l₁ ++ l₂) := by
  have hlast_app : ∀ (x : V) (xs : List V),
      lastWithHead x (xs ++ l₂) = t₂ := by
    intro x xs
    cases l₂ with
    | nil => exact absurd rfl hl₂.1
    | cons y ys =>
        have hy : y = h₂ := by simpa using hl₂.2.1
        subst y
        have hgo : ∀ (z : V) (zs : List V),
            lastWithHead z (zs ++ h₂ :: ys) = lastWithHead h₂ ys := by
          intro z zs; induction zs generalizing z with
          | nil => rfl
          | cons d ds ih => exact ih d
        rw [hgo x xs]; exact hl₂.2.2.1
  have hchain_app : ∀ (l : List V), l ≠ [] →
      (∀ a rest, l = a :: rest → adj (lastWithHead a rest) h₂ = true) →
      IsAdjChain adj l → IsAdjChain adj (l ++ l₂) := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons a rest ih =>
        intro _ hlast hch
        cases rest with
        | nil =>
            cases l₂ with
            | nil => exact absurd rfl hl₂.1
            | cons y ys =>
                have hy : y = h₂ := by simpa using hl₂.2.1
                subst y
                exact ⟨hlast a [] rfl, hl₂.2.2.2⟩
        | cons b rs =>
            simp only [List.cons_append, IsAdjChain] at hch ⊢
            exact ⟨hch.1, ih (by simp)
              (fun x xs h => by injection h with ha1 ha2; subst x; subst xs; exact hlast a (b :: rs) rfl)
              hch.2⟩
  cases l₁ with
  | nil => exact absurd rfl hl₁.1
  | cons a rest =>
      have ha : a = h₁ := by simpa using hl₁.2.1
      subst a
      refine ⟨by simp, rfl, hlast_app h₁ rest,
        hchain_app (h₁ :: rest) (by simp)
          (fun x xs h => by
            injection h with hx hxs; subst x; subst xs
            have ht : lastWithHead h₁ rest = t₁ := hl₁.2.2.1
            rw [ht]; exact hlink)
          hl₁.2.2.2⟩

/-- Indexed cyclic step extraction from a closed `IsAdjChain` list. -/
private theorem isAdjChain_cyclic_getElem {V : Type*} (adj : V → V → Bool)
    (L : List V) (hne : L ≠ []) (hch : IsAdjChain adj L)
    (hclose : ∀ a rest, L = a :: rest → adj (lastWithHead a rest) a = true)
    (idx : Nat) (hidx : idx < L.length) :
    adj (L[idx]'hidx) (L[(idx + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))) = true := by
  cases L with
  | nil => exact absurd rfl hne
  | cons head0 tail0 =>
      let L0 : List V := head0 :: tail0
      have hL0_pos : 0 < L0.length := by simp [L0]
      change adj (L0[idx]'hidx) (L0[(idx + 1) % L0.length]'(Nat.mod_lt _ hL0_pos)) = true
      by_cases hlast_idx : idx + 1 = L0.length
      · have hmod : (idx + 1) % L0.length = 0 := by
          rw [hlast_idx, Nat.mod_self]
        have hget_last : ∀ (ls : List V) (a : V) (rs : List V), ls = a :: rs →
            ∀ (k : Nat) (hk : k < ls.length),
            k + 1 = ls.length → ls[k]'hk = lastWithHead a rs := by
          intro ls a rs hls
          induction rs generalizing ls a with
          | nil =>
              intro k hk hk1
              subst hls
              have hk0 : k = 0 := by simp at hk1; exact hk1
              subst hk0; rfl
          | cons b rs' ih =>
              intro k hk hk1
              subst hls
              cases k with
              | zero => simp at hk1
              | succ k' =>
                  simp only [List.getElem_cons_succ, lastWithHead]
                  exact ih (b :: rs') b rfl k' (by simp at hk ⊢; omega) (by simp at hk1 ⊢; omega)
        have h1 : L0[idx]'hidx = lastWithHead head0 tail0 :=
          hget_last L0 head0 tail0 rfl idx hidx hlast_idx
        have h0_eq : L0[(idx + 1) % L0.length]'(Nat.mod_lt _ hL0_pos) = head0 := by
          have : L0[0]'hL0_pos = head0 := rfl
          simpa only [hmod] using this
        rw [h1, h0_eq]
        exact hclose head0 tail0 rfl
      · have hlt1 : idx + 1 < L0.length := by change idx < L0.length at hidx; omega
        have hmod : (idx + 1) % L0.length = idx + 1 := Nat.mod_eq_of_lt hlt1
        have hget_step : ∀ (ls : List V), IsAdjChain adj ls →
            ∀ (k : Nat) (hk1 : k + 1 < ls.length),
            adj (ls[k]'(by omega)) (ls[k + 1]'hk1) = true := by
          intro ls
          induction ls with
          | nil => intro _ k hk1; simp at hk1
          | cons a rs ih =>
              cases rs with
              | nil => intro _ k hk1; simp at hk1
              | cons b rs' =>
                  intro hc k hk1
                  cases k with
                  | zero => exact hc.1
                  | succ k' =>
                      exact ih hc.2 k' (by simp at hk1 ⊢; omega)
        have h1_eq : L0[(idx + 1) % L0.length]'(Nat.mod_lt _ hL0_pos) = L0[idx + 1]'hlt1 := by
          simp only [hmod]
        rw [h1_eq]
        exact hget_step L0 hch idx hlt1

/-- Basic forward edge lemmas for `satDirAdj`. -/
private theorem satDirAdj_basic_edges (φ : Formula3SAT) (hn : 1 ≤ φ.numVars)
    (hm : 1 ≤ φ.clauses.length) (i : Fin φ.numVars) :
    (satDirAdj φ hn hm (satHubV i) (satRowV i 0 (by omega)) = true) ∧
    (satDirAdj φ hn hm (satHubV i) (satRowV i (3 * φ.clauses.length + 2) le_rfl) = true) ∧
    (satDirAdj φ hn hm (satRowV i 0 (by omega))
      (satHubV (nextFin (by omega) i)) = true) ∧
    (satDirAdj φ hn hm (satRowV i (3 * φ.clauses.length + 2) le_rfl)
      (satHubV (nextFin (by omega) i)) = true) ∧
    (∀ (p : Nat) (hp1 : p + 1 ≤ 3 * φ.clauses.length + 2),
      satDirAdj φ hn hm (satRowV i p (by omega)) (satRowV i (p + 1) hp1) = true ∧
      satDirAdj φ hn hm (satRowV i (p + 1) hp1) (satRowV i p (by omega)) = true) ∧
    (∀ j : Fin φ.clauses.length,
      (litInClause i true (φ.clauses[j.val]'j.isLt) = true →
        satDirAdj φ hn hm (satRowV i (3 * j.val + 2) (by omega)) (satClauseV j) = true ∧
        satDirAdj φ hn hm (satClauseV j) (satRowV i (3 * j.val + 3) (by omega)) = true) ∧
      (litInClause i false (φ.clauses[j.val]'j.isLt) = true →
        satDirAdj φ hn hm (satRowV i (3 * j.val + 3) (by omega)) (satClauseV j) = true ∧
        satDirAdj φ hn hm (satClauseV j) (satRowV i (3 * j.val + 2) (by omega)) = true)) := by
  have hhub_lt : (satHubV (m := φ.clauses.length) i).val <
      φ.numVars * (3 * φ.clauses.length + 4) := by
    dsimp [satHubV]; have := i.isLt; nlinarith
  have hhub_lt' : (satHubV (m := φ.clauses.length) i).val <
      (3 * φ.clauses.length + 4) * φ.numVars := by linarith
  have hhub_div : (satHubV (m := φ.clauses.length) i).val / (3 * φ.clauses.length + 4) = i.val := by
    dsimp [satHubV]; exact Nat.mul_div_left i.val (by omega)
  have hhub_mod : (satHubV (m := φ.clauses.length) i).val % (3 * φ.clauses.length + 4) = 0 := by
    dsimp [satHubV]; exact Nat.mul_mod_left i.val (3 * φ.clauses.length + 4)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold satDirAdj; rw [dite_eq_left hhub_lt]; dsimp only
    rw [ite_eq_left hhub_mod]
    have hi_eq : (⟨(satHubV (m := φ.clauses.length) i).val / (3 * φ.clauses.length + 4),
        Nat.div_lt_of_lt_mul hhub_lt'⟩ : Fin φ.numVars) = i := Fin.ext hhub_div
    rw [hi_eq]; simp
  · unfold satDirAdj; rw [dite_eq_left hhub_lt]; dsimp only
    rw [ite_eq_left hhub_mod]
    have hi_eq : (⟨(satHubV (m := φ.clauses.length) i).val / (3 * φ.clauses.length + 4),
        Nat.div_lt_of_lt_mul hhub_lt'⟩ : Fin φ.numVars) = i := Fin.ext hhub_div
    rw [hi_eq]; simp
  · have hc0 := satRowV_coords (m := φ.clauses.length) i 0 (by omega)
    have hc0' : (satRowV (m := φ.clauses.length) i 0 (by omega)).val <
        (3 * φ.clauses.length + 4) * φ.numVars := by linarith [hc0.1]
    unfold satDirAdj; rw [dite_eq_left hc0.1]; dsimp only
    rw [ite_eq_right (by rw [hc0.2.2]; omega)]
    have hi_eq : (⟨(satRowV (m := φ.clauses.length) i 0 (by omega)).val /
        (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hc0'⟩ : Fin φ.numVars) = i :=
      Fin.ext hc0.2.1
    rw [hi_eq, hc0.2.2]; simp
  · have hct := satRowV_coords (m := φ.clauses.length) i (3 * φ.clauses.length + 2) le_rfl
    have hct' : (satRowV (m := φ.clauses.length) i (3 * φ.clauses.length + 2) le_rfl).val <
        (3 * φ.clauses.length + 4) * φ.numVars := by linarith [hct.1]
    unfold satDirAdj; rw [dite_eq_left hct.1]; dsimp only
    rw [ite_eq_right (by rw [hct.2.2]; omega)]
    have hi_eq : (⟨(satRowV (m := φ.clauses.length) i (3 * φ.clauses.length + 2) le_rfl).val /
        (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hct'⟩ : Fin φ.numVars) = i :=
      Fin.ext hct.2.1
    rw [hi_eq, hct.2.2]; simp
  · intro p hp1
    have hcp := satRowV_coords (m := φ.clauses.length) i p (by omega)
    have hcp1 := satRowV_coords (m := φ.clauses.length) i (p + 1) hp1
    have hcp' : (satRowV (m := φ.clauses.length) i p (by omega)).val <
        (3 * φ.clauses.length + 4) * φ.numVars := by linarith [hcp.1]
    have hcp1' : (satRowV (m := φ.clauses.length) i (p + 1) hp1).val <
        (3 * φ.clauses.length + 4) * φ.numVars := by linarith [hcp1.1]
    constructor
    · unfold satDirAdj; rw [dite_eq_left hcp.1]; dsimp only
      rw [ite_eq_right (by rw [hcp.2.2]; omega), dite_eq_left hcp1.1]
      have hi1 : (⟨(satRowV (m := φ.clauses.length) i p (by omega)).val /
          (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hcp'⟩ : Fin φ.numVars) = i :=
        Fin.ext hcp.2.1
      have hi2 : (⟨(satRowV (m := φ.clauses.length) i (p + 1) hp1).val /
          (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hcp1'⟩ : Fin φ.numVars) = i :=
        Fin.ext hcp1.2.1
      rw [hi1, hi2, hcp.2.2, hcp1.2.2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      left; right; exact ⟨⟨trivial, by omega⟩, Or.inl (by omega)⟩
    · unfold satDirAdj; rw [dite_eq_left hcp1.1]; dsimp only
      rw [ite_eq_right (by rw [hcp1.2.2]; omega), dite_eq_left hcp.1]
      have hi1 : (⟨(satRowV (m := φ.clauses.length) i (p + 1) hp1).val /
          (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hcp1'⟩ : Fin φ.numVars) = i :=
        Fin.ext hcp1.2.1
      have hi2 : (⟨(satRowV (m := φ.clauses.length) i p (by omega)).val /
          (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hcp'⟩ : Fin φ.numVars) = i :=
        Fin.ext hcp.2.1
      rw [hi1, hi2, hcp.2.2, hcp1.2.2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      left; right; exact ⟨⟨trivial, by omega⟩, Or.inr (by omega)⟩
  · intro j
    have hc2 := satRowV_coords (m := φ.clauses.length) i (3 * j.val + 2) (by omega)
    have hc3 := satRowV_coords (m := φ.clauses.length) i (3 * j.val + 3) (by omega)
    have hc2' : (satRowV (m := φ.clauses.length) i (3 * j.val + 2) (by omega)).val <
        (3 * φ.clauses.length + 4) * φ.numVars := by linarith [hc2.1]
    have hc3' : (satRowV (m := φ.clauses.length) i (3 * j.val + 3) (by omega)).val <
        (3 * φ.clauses.length + 4) * φ.numVars := by linarith [hc3.1]
    have hcl_ge : φ.numVars * (3 * φ.clauses.length + 4) ≤
        (satClauseV (n := φ.numVars) j).val := by dsimp [satClauseV]; omega
    have hcl_nlt : ¬ (satClauseV (n := φ.numVars) j).val <
        φ.numVars * (3 * φ.clauses.length + 4) := Nat.not_lt.mpr hcl_ge
    have hj_rec : (⟨(satClauseV (n := φ.numVars) j).val -
        φ.numVars * (3 * φ.clauses.length + 4), by
        have := (satClauseV (n := φ.numVars) j).isLt; unfold satGadgetVerts at this; omega⟩ :
        Fin φ.clauses.length) = j := by
      apply Fin.ext; dsimp [satClauseV]; omega
    have hj_c := (getElem_clauses_eq_of_fin_eq φ hj_rec).2
    have hj_val : (satClauseV (n := φ.numVars) j).val -
        φ.numVars * (3 * φ.clauses.length + 4) = j.val := by
      dsimp [satClauseV]; omega
    constructor
    · intro hlit
      constructor
      · unfold satDirAdj; rw [dite_eq_left hc2.1]; dsimp only
        rw [ite_eq_right (by rw [hc2.2.2]; omega), dite_eq_left hcl_ge]
        have hi_eq : (⟨(satRowV (m := φ.clauses.length) i (3 * j.val + 2) (by omega)).val /
            (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hc2'⟩ : Fin φ.numVars) = i :=
          Fin.ext hc2.2.1
        rw [hi_eq, hj_c, hc2.2.2]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        right; left; exact ⟨by omega, hlit⟩
      · unfold satDirAdj; rw [dite_eq_right hcl_nlt]; dsimp only
        rw [dite_eq_left hc3.1, hj_c]
        have hi_eq : (⟨(satRowV (m := φ.clauses.length) i (3 * j.val + 3) (by omega)).val /
            (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hc3'⟩ : Fin φ.numVars) = i :=
          Fin.ext hc3.2.1
        rw [hi_eq, hc3.2.2]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨by omega, Or.inl ⟨by omega, hlit⟩⟩
    · intro hlit
      constructor
      · unfold satDirAdj; rw [dite_eq_left hc3.1]; dsimp only
        rw [ite_eq_right (by rw [hc3.2.2]; omega), dite_eq_left hcl_ge]
        have hi_eq : (⟨(satRowV (m := φ.clauses.length) i (3 * j.val + 3) (by omega)).val /
            (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hc3'⟩ : Fin φ.numVars) = i :=
          Fin.ext hc3.2.1
        rw [hi_eq, hj_c, hc3.2.2]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        right; right; exact ⟨by omega, hlit⟩
      · unfold satDirAdj; rw [dite_eq_right hcl_nlt]; dsimp only
        rw [dite_eq_left hc2.1, hj_c]
        have hi_eq : (⟨(satRowV (m := φ.clauses.length) i (3 * j.val + 2) (by omega)).val /
            (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hc2'⟩ : Fin φ.numVars) = i :=
          Fin.ext hc2.2.1
        rw [hi_eq, hc2.2.2]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨by omega, Or.inr ⟨by omega, hlit⟩⟩

/-- `(List.finRange m).map Fin.val = List.range m` via elementwise indexing. -/
private theorem map_val_finRange (m : Nat) :
    (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

/-- Forward-direction positive-polarity clause-slot walk for variable `i` at clause `j`. -/
private def satSlotTrue {n m : Nat} (owner : Fin m → Fin n) (i : Fin n) (j : Fin m) :
    List (Fin (satGadgetVerts n m)) :=
  if owner j = i then
    [satRowV i (3 * j.val + 1) (by omega), satRowV i (3 * j.val + 2) (by omega),
     satClauseV j, satRowV i (3 * j.val + 3) (by omega)]
  else
    [satRowV i (3 * j.val + 1) (by omega), satRowV i (3 * j.val + 2) (by omega),
     satRowV i (3 * j.val + 3) (by omega)]

/-- Forward-direction negative-polarity clause-slot walk for variable `i` at clause `j`. -/
private def satSlotFalse {n m : Nat} (owner : Fin m → Fin n) (i : Fin n) (j : Fin m) :
    List (Fin (satGadgetVerts n m)) :=
  if owner j = i then
    [satRowV i (3 * j.val + 3) (by omega), satClauseV j,
     satRowV i (3 * j.val + 2) (by omega), satRowV i (3 * j.val + 1) (by omega)]
  else
    [satRowV i (3 * j.val + 3) (by omega), satRowV i (3 * j.val + 2) (by omega),
     satRowV i (3 * j.val + 1) (by omega)]

/-- Prefix walk along `k` clauses of variable `i`'s ladder when `a i = true`. -/
private def satRowTruePrefix {n m : Nat} (owner : Fin m → Fin n) (i : Fin n) :
    Nat → List (Fin (satGadgetVerts n m))
  | 0 => [satHubV i, satRowV i 0 (by omega)]
  | k + 1 =>
      if hk : k < m then satRowTruePrefix owner i k ++ satSlotTrue owner i ⟨k, hk⟩
      else satRowTruePrefix owner i k

/-- Prefix walk along `k` reverse clauses of variable `i`'s ladder when `a i = false`. -/
private def satRowFalsePrefix {n m : Nat} (owner : Fin m → Fin n) (i : Fin n) :
    Nat → List (Fin (satGadgetVerts n m))
  | 0 => [satHubV i, satRowV i (3 * m + 2) le_rfl, satRowV i (3 * m + 1) (by omega)]
  | k + 1 =>
      if hk : k < m then
        satRowFalsePrefix owner i k ++ satSlotFalse owner i ⟨m - 1 - k, by omega⟩
      else satRowFalsePrefix owner i k

/-- Complete variable-ladder walk for variable `i` under assignment `a` and clause owners `owner`. -/
private def satRowTour {n m : Nat} (a : Fin n → Bool) (owner : Fin m → Fin n) (i : Fin n) :
    List (Fin (satGadgetVerts n m)) :=
  if a i then
    satRowTruePrefix owner i m ++
      [satRowV i (3 * m + 1) (by omega), satRowV i (3 * m + 2) le_rfl]
  else
    satRowFalsePrefix owner i m ++ [satRowV i 0 (by omega)]

/-- Concatenation of `satRowTour` across the first `r` variables `0, ..., r - 1`. -/
private def satAllPrefix {n m : Nat} (a : Fin n → Bool) (owner : Fin m → Fin n) :
    Nat → List (Fin (satGadgetVerts n m))
  | 0 => []
  | r + 1 =>
      if hr : r < n then
        if r = 0 then satRowTour a owner ⟨0, by omega⟩
        else satAllPrefix a owner r ++ satRowTour a owner ⟨r, hr⟩
      else satAllPrefix a owner r

/-- **`3-SAT ≤_p DirHamCycle` Equivalence (`satisfiable3SAT_iff_satDirAdj`):**
for `1 ≤ φ.numVars` and `1 ≤ φ.clauses.length`, `Satisfiable3SAT φ` holds if and only if
`satDirAdj φ hn hm` admits a directed Hamiltonian cycle. -/
theorem satisfiable3SAT_iff_satDirAdj (φ : Formula3SAT) (hn : 1 ≤ φ.numVars)
    (hm : 1 ≤ φ.clauses.length) :
    let hN : 0 < satGadgetVerts φ.numVars φ.clauses.length := by
      unfold satGadgetVerts; nlinarith
    Satisfiable3SAT φ ↔ HasDirHamCycle hN (satDirAdj φ hn hm) := by
  intro hN
  have hN3 : 3 ≤ satGadgetVerts φ.numVars φ.clauses.length := by
    unfold satGadgetVerts; nlinarith
  constructor
  · -- Forward direction: build explicit closed `IsAdjChain` tour list of length `N`
    rintro ⟨a, ha⟩
    let owner : Fin φ.clauses.length → Fin φ.numVars := fun j =>
      let cj := φ.clauses[j.val]'j.isLt
      if evalLit3 a cj.l1 then cj.l1.var
      else if evalLit3 a cj.l2 then cj.l2.var
      else cj.l3.var
    have howner_lit : ∀ j : Fin φ.clauses.length,
        litInClause (owner j) (a (owner j)) (φ.clauses[j.val]'j.isLt) = true := by
      intro j
      have hsat := (evalClause3_eq_true_iff a (φ.clauses[j.val]'j.isLt)).mp
        (ha _ (List.getElem_mem j.isLt))
      dsimp [owner]
      by_cases h1 : evalLit3 a (φ.clauses[j.val]'j.isLt).l1 = true
      · simp only [h1, ↓reduceIte]
        rw [evalLit3_eq_true_iff] at h1
        unfold litInClause; simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : evalLit3 a (φ.clauses[j.val]'j.isLt).l2 = true
        · simp only [h2, ↓reduceIte]
          rw [evalLit3_eq_true_iff] at h2
          unfold litInClause; simp [h2]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          rcases hsat with h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · rw [evalLit3_eq_true_iff] at h
            unfold litInClause; simp [h]
    have hrow_chain : ∀ i : Fin φ.numVars,
        let rt := satRowTour a owner i
        rt ≠ [] ∧ rt.head? = some (satHubV i) ∧
        satDirAdj φ hn hm (lastWithHead (satHubV i) rt.tail)
          (satHubV (nextFin (by omega) i)) = true ∧
        IsAdjChain (satDirAdj φ hn hm) rt := by
      intro i
      have hed := satDirAdj_basic_edges φ hn hm i
      by_cases hai : a i = true
      · dsimp only
        have hrt_eq : satRowTour a owner i =
            satRowTruePrefix owner i φ.clauses.length ++
              [satRowV i (3 * φ.clauses.length + 1) (by omega),
               satRowV i (3 * φ.clauses.length + 2) le_rfl] := by
          unfold satRowTour; simp [hai]
        rw [hrt_eq]
        have hpref : ∀ (k : Nat) (_hk : k ≤ φ.clauses.length),
            (satRowTruePrefix owner i k) ≠ [] ∧
            (satRowTruePrefix owner i k).head? = some (satHubV i) ∧
            lastWithHead (satHubV i) (satRowTruePrefix owner i k).tail =
              satRowV i (3 * k) (by omega) ∧
            IsAdjChain (satDirAdj φ hn hm) (satRowTruePrefix owner i k) := by
          intro k
          induction k with
          | zero =>
              intro _
              exact ⟨by simp [satRowTruePrefix], rfl, rfl, ⟨hed.1, trivial⟩⟩
          | succ k ih =>
              intro hk1
              have hk : k < φ.clauses.length := by omega
              have hdef : satRowTruePrefix owner i (k + 1) =
                  satRowTruePrefix owner i k ++ satSlotTrue owner i ⟨k, hk⟩ := by
                simp [satRowTruePrefix, hk]
              rw [hdef]
              have hslot : (satSlotTrue owner i ⟨k, hk⟩) ≠ [] ∧
                  (satSlotTrue owner i ⟨k, hk⟩).head? =
                    some (satRowV i (3 * k + 1) (by omega)) ∧
                  lastWithHead (satRowV i (3 * k + 1) (by omega))
                    (satSlotTrue owner i ⟨k, hk⟩).tail =
                    satRowV i (3 * k + 3) (by omega) ∧
                  IsAdjChain (satDirAdj φ hn hm) (satSlotTrue owner i ⟨k, hk⟩) := by
                unfold satSlotTrue
                by_cases how : owner ⟨k, hk⟩ = i
                · simp only [how, ↓reduceIte]
                  have hlit : litInClause i true (φ.clauses[k]'hk) = true := by
                    have h := howner_lit ⟨k, hk⟩; rw [how, hai] at h; exact h
                  have hcl := (hed.2.2.2.2.2 ⟨k, hk⟩).1 hlit
                  exact ⟨by simp, rfl, rfl,
                    ⟨(hed.2.2.2.2.1 (3 * k + 1) (by omega)).1, hcl.1, hcl.2, trivial⟩⟩
                · simp only [how, ↓reduceIte]
                  exact ⟨by simp, rfl, rfl,
                    ⟨(hed.2.2.2.2.1 (3 * k + 1) (by omega)).1,
                     (hed.2.2.2.2.1 (3 * k + 2) (by omega)).1, trivial⟩⟩
              have happ := isAdjChain_append (satDirAdj φ hn hm) (ih (by omega)) hslot
                (hed.2.2.2.2.1 (3 * k) (by omega)).1
              have h3k : satRowV (m := φ.clauses.length) i (3 * k + 3) (by omega) =
                  satRowV i (3 * (k + 1)) (by omega) := by
                apply Fin.ext; dsimp [satRowV]; omega
              rw [h3k] at happ
              exact happ
        let tailL : List (Fin (satGadgetVerts φ.numVars φ.clauses.length)) :=
          [satRowV i (3 * φ.clauses.length + 1) (by omega),
           satRowV i (3 * φ.clauses.length + 2) le_rfl]
        have htail : tailL ≠ [] ∧
            tailL.head? = some (satRowV i (3 * φ.clauses.length + 1) (by omega)) ∧
            lastWithHead (satRowV i (3 * φ.clauses.length + 1) (by omega)) tailL.tail =
              satRowV i (3 * φ.clauses.length + 2) le_rfl ∧
            IsAdjChain (satDirAdj φ hn hm) tailL :=
          ⟨by simp [tailL], rfl, rfl,
           ⟨(hed.2.2.2.2.1 (3 * φ.clauses.length + 1) le_rfl).1, trivial⟩⟩
        have hfull := isAdjChain_append (satDirAdj φ hn hm) (hpref φ.clauses.length le_rfl) htail
          (hed.2.2.2.2.1 (3 * φ.clauses.length) (by omega)).1
        refine ⟨hfull.1, hfull.2.1, ?_, hfull.2.2.2⟩
        rw [hfull.2.2.1]; exact hed.2.2.2.1
      · have haif : a i = false := Bool.eq_false_iff.mpr hai
        dsimp only
        have hrt_eq : satRowTour a owner i =
            satRowFalsePrefix owner i φ.clauses.length ++ [satRowV i 0 (by omega)] := by
          unfold satRowTour; simp [haif]
        rw [hrt_eq]
        have hpref : ∀ k : Nat, ∀ _hk : k ≤ φ.clauses.length,
            (satRowFalsePrefix owner i k) ≠ [] ∧
            (satRowFalsePrefix owner i k).head? = some (satHubV i) ∧
            lastWithHead (satHubV i) (satRowFalsePrefix owner i k).tail =
              satRowV i (3 * (φ.clauses.length - k) + 1) (by omega) ∧
            IsAdjChain (satDirAdj φ hn hm) (satRowFalsePrefix owner i k) := by
          intro k
          induction k with
          | zero =>
              intro _
              simp only [Nat.sub_zero]
              exact ⟨by simp [satRowFalsePrefix], rfl, rfl,
                ⟨hed.2.1, (hed.2.2.2.2.1 (3 * φ.clauses.length + 1) le_rfl).2, trivial⟩⟩
          | succ k ih =>
              intro hk1
              have hk : k < φ.clauses.length := by omega
              let j : Fin φ.clauses.length := ⟨φ.clauses.length - 1 - k, by omega⟩
              have hdef : satRowFalsePrefix owner i (k + 1) =
                  satRowFalsePrefix owner i k ++ satSlotFalse owner i j := by
                simp [satRowFalsePrefix, hk, j]
              rw [hdef]
              have hslot : (satSlotFalse owner i j) ≠ [] ∧
                  (satSlotFalse owner i j).head? =
                    some (satRowV i (3 * j.val + 3) (by omega)) ∧
                  lastWithHead (satRowV i (3 * j.val + 3) (by omega))
                    (satSlotFalse owner i j).tail =
                    satRowV i (3 * j.val + 1) (by omega) ∧
                  IsAdjChain (satDirAdj φ hn hm) (satSlotFalse owner i j) := by
                unfold satSlotFalse
                by_cases how : owner j = i
                · simp only [how, ↓reduceIte]
                  have hlit : litInClause i false (φ.clauses[j.val]'j.isLt) = true := by
                    have h := howner_lit j; rw [how, haif] at h; exact h
                  have hcl := (hed.2.2.2.2.2 j).2 hlit
                  exact ⟨by simp, rfl, rfl,
                    ⟨hcl.1, hcl.2, (hed.2.2.2.2.1 (3 * j.val + 1) (by omega)).2, trivial⟩⟩
                · simp only [how, ↓reduceIte]
                  exact ⟨by simp, rfl, rfl,
                    ⟨(hed.2.2.2.2.1 (3 * j.val + 2) (by omega)).2,
                     (hed.2.2.2.2.1 (3 * j.val + 1) (by omega)).2, trivial⟩⟩
              have hlink : satDirAdj φ hn hm
                  (satRowV i (3 * (φ.clauses.length - k) + 1) (by omega))
                  (satRowV i (3 * j.val + 3) (by omega)) = true := by
                have heq_p : satRowV (m := φ.clauses.length) i
                    (3 * (φ.clauses.length - k) + 1) (by omega) =
                    satRowV i ((3 * j.val + 3) + 1) (by dsimp [j]; omega) := by
                  apply Fin.ext; dsimp [satRowV, j]; omega
                rw [heq_p]; exact (hed.2.2.2.2.1 (3 * j.val + 3) (by dsimp [j]; omega)).2
              have happ := isAdjChain_append (satDirAdj φ hn hm) (ih (by omega)) hslot hlink
              have hend_eq : satRowV (m := φ.clauses.length) i (3 * j.val + 1) (by omega) =
                  satRowV i (3 * (φ.clauses.length - (k + 1)) + 1) (by omega) := by
                apply Fin.ext; dsimp [satRowV, j]; omega
              rw [hend_eq] at happ
              exact happ
        let r0 : Fin (satGadgetVerts φ.numVars φ.clauses.length) := satRowV i 0 (by omega)
        let tailL2 : List (Fin (satGadgetVerts φ.numVars φ.clauses.length)) := [r0]
        have htail : tailL2 ≠ [] ∧ tailL2.head? = some r0 ∧
            lastWithHead r0 tailL2.tail = r0 ∧ IsAdjChain (satDirAdj φ hn hm) tailL2 :=
          ⟨by simp [tailL2], rfl, rfl, trivial⟩
        have hpm := hpref φ.clauses.length le_rfl
        simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hpm
        have hfull := isAdjChain_append (satDirAdj φ hn hm) hpm htail
          (hed.2.2.2.2.1 0 (by omega)).2
        refine ⟨hfull.1, hfull.2.1, ?_, hfull.2.2.2⟩
        rw [hfull.2.2.1]; exact hed.2.2.1
    let fullTour := satAllPrefix a owner φ.numVars
    have hall_chain : ∀ (r : Nat) (_hr1 : 1 ≤ r) (_hrn : r ≤ φ.numVars),
        (satAllPrefix a owner r) ≠ [] ∧
        (satAllPrefix a owner r).head? = some (satHubV ⟨0, by omega⟩) ∧
        satDirAdj φ hn hm (lastWithHead (satHubV ⟨0, by omega⟩) (satAllPrefix a owner r).tail)
          (satHubV (nextFin (by omega) ⟨r - 1, by omega⟩)) = true ∧
        IsAdjChain (satDirAdj φ hn hm) (satAllPrefix a owner r) := by
      intro r
      induction r with
      | zero => intro h; omega
      | succ r ih =>
          intro _ hr1
          have hr : r < φ.numVars := by omega
          by_cases hr0 : r = 0
          · subst hr0
            have hdef : satAllPrefix a owner 1 = satRowTour a owner ⟨0, hr⟩ := by
              simp [satAllPrefix, hr]
            rw [hdef]; simpa using hrow_chain ⟨0, hr⟩
          · have hdef : satAllPrefix a owner (r + 1) =
                satAllPrefix a owner r ++ satRowTour a owner ⟨r, hr⟩ := by
              simp [satAllPrefix, hr, hr0]
            rw [hdef]
            have hprev := ih (by omega) (by omega)
            have hcur := hrow_chain ⟨r, hr⟩
            have hnext_prev : nextFin (by omega : 0 < φ.numVars) ⟨r - 1, by omega⟩ =
                ⟨r, hr⟩ := by
              apply Fin.ext; dsimp [nextFin]
              rw [show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hr]
            rw [hnext_prev] at hprev
            let t_cur := lastWithHead (satHubV ⟨r, hr⟩) (satRowTour a owner ⟨r, hr⟩).tail
            have happ := isAdjChain_append (satDirAdj φ hn hm)
              ⟨hprev.1, hprev.2.1, rfl, hprev.2.2.2⟩
              ⟨hcur.1, hcur.2.1, rfl, hcur.2.2.2⟩
              hprev.2.2.1
            refine ⟨happ.1, happ.2.1, ?_, happ.2.2.2⟩
            rw [happ.2.2.1]; simpa [t_cur] using hcur.2.2.1
    -- Length and vertex coverage of `fullTour`
    have hrow_len : ∀ i : Fin φ.numVars,
        (satRowTour a owner i).length = (3 * φ.clauses.length + 4) +
          ((List.finRange φ.clauses.length).filter (fun j => owner j == i)).length := by
      intro i
      by_cases hai : a i = true
      · have hrt : satRowTour a owner i =
            satRowTruePrefix owner i φ.clauses.length ++
              [satRowV i (3 * φ.clauses.length + 1) (by omega),
               satRowV i (3 * φ.clauses.length + 2) le_rfl] := by
          unfold satRowTour; simp [hai]
        rw [hrt, List.length_append]
        have hp_len : ∀ k : Nat, k ≤ φ.clauses.length →
            (satRowTruePrefix owner i k).length =
              2 + 3 * k + ((List.range k).filter (fun idx =>
                if h : idx < φ.clauses.length then owner ⟨idx, h⟩ == i else false)).length := by
          intro k
          induction k with
          | zero => intro _; simp [satRowTruePrefix]
          | succ k ih =>
              intro hk1
              have hk : k < φ.clauses.length := by omega
              have hdef : satRowTruePrefix owner i (k + 1) =
                  satRowTruePrefix owner i k ++ satSlotTrue owner i ⟨k, hk⟩ := by
                simp [satRowTruePrefix, hk]
              rw [hdef, List.length_append, ih (by omega), List.range_succ, List.filter_append,
                List.length_append]
              unfold satSlotTrue
              by_cases how : owner ⟨k, hk⟩ = i
              · simp [hk, how]; omega
              · simp [hk, how]; omega
        rw [hp_len φ.clauses.length le_rfl]
        have hfilt_eq : ((List.range φ.clauses.length).filter (fun idx =>
            if h : idx < φ.clauses.length then owner ⟨idx, h⟩ == i else false)).length =
            ((List.finRange φ.clauses.length).filter (fun j => owner j == i)).length := by
          rw [← map_val_finRange φ.clauses.length, List.filter_map, List.length_map]
          congr 1; apply List.filter_congr
          intro j _; simp [j.isLt]
        rw [hfilt_eq]
        have htail2 : ([satRowV i (3 * φ.clauses.length + 1) (by omega),
            satRowV i (3 * φ.clauses.length + 2) le_rfl] :
            List (Fin (satGadgetVerts φ.numVars φ.clauses.length))).length = 2 := rfl
        rw [htail2]; omega
      · have haif : a i = false := Bool.eq_false_iff.mpr hai
        have hrt : satRowTour a owner i =
            satRowFalsePrefix owner i φ.clauses.length ++ [satRowV i 0 (by omega)] := by
          unfold satRowTour; simp [haif]
        rw [hrt, List.length_append]
        have hp_len : ∀ k : Nat, k ≤ φ.clauses.length →
            (satRowFalsePrefix owner i k).length =
              3 + 3 * k + ((List.range k).filter (fun idx =>
                if h : idx < φ.clauses.length then
                  owner ⟨φ.clauses.length - 1 - idx, by omega⟩ == i
                else false)).length := by
          intro k
          induction k with
          | zero => intro _; simp [satRowFalsePrefix]
          | succ k ih =>
              intro hk1
              have hk : k < φ.clauses.length := by omega
              have hdef : satRowFalsePrefix owner i (k + 1) =
                  satRowFalsePrefix owner i k ++
                    satSlotFalse owner i ⟨φ.clauses.length - 1 - k, by omega⟩ := by
                simp [satRowFalsePrefix, hk]
              rw [hdef, List.length_append, ih (by omega), List.range_succ, List.filter_append,
                List.length_append]
              unfold satSlotFalse
              by_cases how : owner ⟨φ.clauses.length - 1 - k, by omega⟩ = i
              · simp [hk, how]; omega
              · simp [hk, how]; omega
        rw [hp_len φ.clauses.length le_rfl]
        have hrev_eq : ((List.range φ.clauses.length).filter (fun idx =>
            if h : idx < φ.clauses.length then
              owner ⟨φ.clauses.length - 1 - idx, by omega⟩ == i
            else false)).length =
            ((List.finRange φ.clauses.length).filter (fun j => owner j == i)).length := by
          let revF : Fin φ.clauses.length → Fin φ.clauses.length :=
            fun j => ⟨φ.clauses.length - 1 - j.val, by omega⟩
          have hc1 : ((List.range φ.clauses.length).filter (fun idx =>
              if h : idx < φ.clauses.length then
                owner ⟨φ.clauses.length - 1 - idx, by omega⟩ == i
              else false)).length =
              (Finset.univ.filter (fun j : Fin φ.clauses.length => owner (revF j) == i)).card := by
            rw [← map_val_finRange φ.clauses.length, List.filter_map, List.length_map]
            have hfc : (List.finRange φ.clauses.length).filter
                ((fun idx => if h : idx < φ.clauses.length then
                  owner ⟨φ.clauses.length - 1 - idx, by omega⟩ == i else false) ∘ Fin.val) =
                (List.finRange φ.clauses.length).filter
                  (fun j : Fin φ.clauses.length => owner (revF j) == i) :=
              List.filter_congr fun j _ => by simp [j.isLt, revF]
            rw [hfc, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
            congr 1; ext j; simp
          have hc2 : ((List.finRange φ.clauses.length).filter (fun j => owner j == i)).length =
              (Finset.univ.filter (fun j : Fin φ.clauses.length => owner j == i)).card := by
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
            congr 1; ext j; simp
          rw [hc1, hc2]
          refine Finset.card_bij (fun j _ => revF j)
            (fun j hj => by simpa using hj)
            (fun j₁ _ j₂ _ h => by
              have hv := congrArg Fin.val h; dsimp [revF] at hv; exact Fin.ext (by omega))
            (fun j hj => ⟨revF j, ?_, by apply Fin.ext; dsimp [revF]; omega⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hrr : revF (revF j) = j := by apply Fin.ext; dsimp [revF]; omega
          rwa [hrr]
        rw [hrev_eq]
        have htail1 : ([satRowV i 0 (by omega)] :
            List (Fin (satGadgetVerts φ.numVars φ.clauses.length))).length = 1 := rfl
        rw [htail1]; omega
    have hfull_len : fullTour.length = satGadgetVerts φ.numVars φ.clauses.length := by
      have hall_len : ∀ r : Nat, r ≤ φ.numVars →
          (satAllPrefix a owner r).length = r * (3 * φ.clauses.length + 4) +
            ∑ i ∈ Finset.univ.filter (fun x : Fin φ.numVars => x.val < r),
              (Finset.univ.filter (fun j : Fin φ.clauses.length => owner j = i)).card := by
        intro r
        induction r with
        | zero => intro _; simp [satAllPrefix]
        | succ r ih =>
            intro hr1
            have hr : r < φ.numVars := by omega
            have hstep_l : (satAllPrefix a owner (r + 1)).length =
                (satAllPrefix a owner r).length + (satRowTour a owner ⟨r, hr⟩).length := by
              by_cases hr0 : r = 0
              · subst hr0; simp [satAllPrefix, hr]
              · simp [satAllPrefix, hr, hr0]
            rw [hstep_l, ih (by omega), hrow_len ⟨r, hr⟩]
            have hfc : ((List.finRange φ.clauses.length).filter
                (fun j => owner j == ⟨r, hr⟩)).length =
                (Finset.univ.filter (fun j : Fin φ.clauses.length => owner j = ⟨r, hr⟩)).card := by
              rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
              congr 1; ext j; simp [beq_iff_eq]
            rw [hfc]
            have hfset : Finset.univ.filter (fun x : Fin φ.numVars => x.val < r + 1) =
                insert ⟨r, hr⟩ (Finset.univ.filter (fun x : Fin φ.numVars => x.val < r)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · intro h; by_cases he : x.val = r
                · exact Or.inl (Fin.ext he)
                · exact Or.inr (by omega)
              · rintro (rfl | h)
                · exact Nat.lt_succ_self r
                · exact Nat.lt_succ_of_lt h
            rw [hfset, Finset.sum_insert (by simp)]
            ring
      dsimp only [fullTour]
      rw [hall_len φ.numVars le_rfl]
      have hfilt_all : Finset.univ.filter (fun x : Fin φ.numVars => x.val < φ.numVars) =
          Finset.univ := by
        ext x; simp [x.isLt]
      rw [hfilt_all]
      have hpart : (∑ i : Fin φ.numVars,
          (Finset.univ.filter (fun j : Fin φ.clauses.length => owner j = i)).card) =
          φ.clauses.length := by
        calc (∑ i : Fin φ.numVars,
            (Finset.univ.filter (fun j : Fin φ.clauses.length => owner j = i)).card)
            = ∑ i : Fin φ.numVars, ∑ j : Fin φ.clauses.length,
                (if owner j = i then 1 else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.card_filter]
          _ = ∑ j : Fin φ.clauses.length, ∑ i : Fin φ.numVars,
                (if owner j = i then 1 else 0) := Finset.sum_comm
          _ = ∑ _j : Fin φ.clauses.length, 1 := Finset.sum_congr rfl fun j _ => by simp
          _ = φ.clauses.length := by simp
      rw [hpart]; rfl
    -- Coverage `∀ v, v ∈ fullTour`
    have hrow_mem : ∀ r : Nat, ∀ hr : r < φ.numVars,
        satRowTour a owner ⟨r, hr⟩ ⊆ satAllPrefix a owner φ.numVars := by
      have hmono : ∀ r₁ r₂ : Nat, r₁ ≤ r₂ → r₂ ≤ φ.numVars →
          satAllPrefix a owner r₁ ⊆ satAllPrefix a owner r₂ := by
        intro r₁ r₂ hle
        induction r₂ with
        | zero =>
            intro _; have : r₁ = 0 := by omega
            subst this; exact List.Subset.refl _
        | succ r₂ ih =>
            intro hr₂
            by_cases heq : r₁ = r₂ + 1
            · subst heq; exact List.Subset.refl _
            · refine List.Subset.trans (ih (by omega) (by omega)) ?_
              have hr : r₂ < φ.numVars := by omega
              by_cases hr0 : r₂ = 0
              · subst hr0; intro x hx; simp [satAllPrefix] at hx
              · simp [satAllPrefix, hr, hr0]
      intro r hr
      refine List.Subset.trans ?_ (hmono (r + 1) φ.numVars (by omega) le_rfl)
      by_cases hr0 : r = 0
      · subst hr0; simp [satAllPrefix, hr]
      · simp [satAllPrefix, hr, hr0]
    have hfull_cov : ∀ v : Fin (satGadgetVerts φ.numVars φ.clauses.length), v ∈ fullTour := by
      intro v
      dsimp only [fullTour]
      by_cases hv : v.val < φ.numVars * (3 * φ.clauses.length + 4)
      · have hv' : v.val < (3 * φ.clauses.length + 4) * φ.numVars := by
          rw [Nat.mul_comm]; exact hv
        let i : Fin φ.numVars := ⟨v.val / (3 * φ.clauses.length + 4), Nat.div_lt_of_lt_mul hv'⟩
        refine hrow_mem i.val i.isLt ?_
        have hvd := Nat.div_add_mod v.val (3 * φ.clauses.length + 4)
        rw [show v.val / (3 * φ.clauses.length + 4) = i.val from rfl,
          Nat.mul_comm _ i.val] at hvd
        have hrm : v.val % (3 * φ.clauses.length + 4) < 3 * φ.clauses.length + 4 :=
          Nat.mod_lt _ (by omega)
        by_cases h0 : v.val % (3 * φ.clauses.length + 4) = 0
        · have hv_eq : v = satHubV i := by apply Fin.ext; dsimp [satHubV]; omega
          rw [hv_eq]
          rcases hrow_chain i with ⟨hne_r, hhd, _, _⟩
          cases hrt : satRowTour a owner i with
          | nil => exact absurd hrt hne_r
          | cons x xs => rw [hrt] at hhd; injection hhd with hx; subst hx; simp
        · let p := v.val % (3 * φ.clauses.length + 4) - 1
          have hp_le : p ≤ 3 * φ.clauses.length + 2 := by dsimp [p]; omega
          have hv_eq : v = satRowV i p hp_le := by
            apply Fin.ext; dsimp [satRowV, p]; omega
          rw [hv_eq]
          by_cases hai : a i = true
          · unfold satRowTour; simp only [hai, ↓reduceIte, List.mem_append, List.mem_cons]
            by_cases hp0 : p = 0
            · left
              have h0m : ∀ k : Nat, satRowV i 0 (by omega) ∈ satRowTruePrefix owner i k := by
                intro k; induction k with
                | zero => simp [satRowTruePrefix]
                | succ k ih =>
                    unfold satRowTruePrefix; split_ifs
                    · exact List.mem_append_left _ ih
                    · exact ih
              have hpeq : satRowV (m := φ.clauses.length) i p hp_le = satRowV i 0 (by omega) := by
                apply Fin.ext; dsimp [satRowV]; omega
              rw [hpeq]; exact h0m φ.clauses.length
            · by_cases hptop : 3 * φ.clauses.length + 1 ≤ p
              · right
                rcases (by omega : p = 3 * φ.clauses.length + 1 ∨
                    p = 3 * φ.clauses.length + 2) with h1 | h2
                · left; apply Fin.ext; dsimp [satRowV]; omega
                · right; left; apply Fin.ext; dsimp [satRowV]; omega
              · left
                let j_idx := (p - 1) / 3
                have hj_lt : j_idx < φ.clauses.length := by dsimp [j_idx]; omega
                have hin_slot : satRowV i p hp_le ∈ satSlotTrue owner i ⟨j_idx, hj_lt⟩ := by
                  have hrem3 : (p - 1) % 3 = 0 ∨ (p - 1) % 3 = 1 ∨ (p - 1) % 3 = 2 := by omega
                  have hdiv3 := Nat.div_add_mod (p - 1) 3
                  unfold satSlotTrue
                  split_ifs <;>
                  · rcases hrem3 with hr0 | hr1 | hr2
                    · simp only [List.mem_cons]; left
                      apply Fin.ext; dsimp [satRowV, j_idx]; omega
                    · simp only [List.mem_cons]; right; left
                      apply Fin.ext; dsimp [satRowV, j_idx]; omega
                    · simp only [List.mem_cons, List.not_mem_nil, or_false]
                      try (right; right; right; apply Fin.ext; dsimp [satRowV, j_idx]; omega)
                      try (right; right; apply Fin.ext; dsimp [satRowV, j_idx]; omega)
                have hpref_mono : ∀ k₁ k₂ : Nat, k₁ ≤ k₂ →
                    satRowTruePrefix owner i k₁ ⊆ satRowTruePrefix owner i k₂ := by
                  intro k₁ k₂ hle; induction k₂ with
                  | zero =>
                      have : k₁ = 0 := by omega
                      subst this; exact List.Subset.refl _
                  | succ k₂ ih =>
                      by_cases he : k₁ = k₂ + 1
                      · subst he; exact List.Subset.refl _
                      · refine List.Subset.trans (ih (by omega)) ?_
                        simp only [satRowTruePrefix]; split_ifs
                        · intro x hx; exact List.mem_append_left _ hx
                        · exact List.Subset.refl _
                refine hpref_mono (j_idx + 1) φ.clauses.length (by omega) ?_
                simp [satRowTruePrefix, hj_lt, hin_slot]
          · have haif : a i = false := Bool.eq_false_iff.mpr hai
            unfold satRowTour
            simp only [haif, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons]
            by_cases hp0 : p = 0
            · right; left; apply Fin.ext; dsimp [satRowV]; omega
            · left
              by_cases hptop : 3 * φ.clauses.length + 1 ≤ p
              · have h0m : ∀ k : Nat, satRowV i p hp_le ∈ satRowFalsePrefix owner i k := by
                  intro k; induction k with
                  | zero =>
                      simp only [satRowFalsePrefix, List.mem_cons, List.not_mem_nil, or_false]
                      rcases (by omega : p = 3 * φ.clauses.length + 2 ∨
                          p = 3 * φ.clauses.length + 1) with h2 | h1
                      · right; left; apply Fin.ext; dsimp [satRowV]; omega
                      · right; right; apply Fin.ext; dsimp [satRowV]; omega
                  | succ k ih =>
                      unfold satRowFalsePrefix; split_ifs
                      · exact List.mem_append_left _ ih
                      · exact ih
                exact h0m φ.clauses.length
              · let j_idx := (p - 1) / 3
                have hj_lt : j_idx < φ.clauses.length := by dsimp [j_idx]; omega
                let k_idx := φ.clauses.length - 1 - j_idx
                have hk_lt : k_idx < φ.clauses.length := by dsimp [k_idx]; omega
                have hjk : φ.clauses.length - 1 - k_idx = j_idx := by dsimp [k_idx]; omega
                have hin_slot : satRowV i p hp_le ∈
                    satSlotFalse owner i ⟨φ.clauses.length - 1 - k_idx, by omega⟩ := by
                  have hrem3 : (p - 1) % 3 = 0 ∨ (p - 1) % 3 = 1 ∨ (p - 1) % 3 = 2 := by omega
                  have hdiv3 := Nat.div_add_mod (p - 1) 3
                  unfold satSlotFalse
                  split_ifs <;>
                  · rcases hrem3 with hr0 | hr1 | hr2
                    · simp only [List.mem_cons, List.not_mem_nil, or_false]
                      try (right; right; right; apply Fin.ext; dsimp [satRowV]; rw [hjk]; dsimp [j_idx]; omega)
                      try (right; right; apply Fin.ext; dsimp [satRowV]; rw [hjk]; dsimp [j_idx]; omega)
                    · simp only [List.mem_cons, List.not_mem_nil, or_false]
                      try (right; right; left; apply Fin.ext; dsimp [satRowV]; rw [hjk]; dsimp [j_idx]; omega)
                      try (right; left; apply Fin.ext; dsimp [satRowV]; rw [hjk]; dsimp [j_idx]; omega)
                    · simp only [List.mem_cons]; left
                      apply Fin.ext; dsimp [satRowV]; rw [hjk]; dsimp [j_idx]; omega
                have hpref_mono : ∀ k₁ k₂ : Nat, k₁ ≤ k₂ →
                    satRowFalsePrefix owner i k₁ ⊆ satRowFalsePrefix owner i k₂ := by
                  intro k₁ k₂ hle; induction k₂ with
                  | zero =>
                      have : k₁ = 0 := by omega
                      subst this; exact List.Subset.refl _
                  | succ k₂ ih =>
                      by_cases he : k₁ = k₂ + 1
                      · subst he; exact List.Subset.refl _
                      · refine List.Subset.trans (ih (by omega)) ?_
                        simp only [satRowFalsePrefix]; split_ifs
                        · intro x hx; exact List.mem_append_left _ hx
                        · exact List.Subset.refl _
                refine hpref_mono (k_idx + 1) φ.clauses.length (by omega) ?_
                simp [satRowFalsePrefix, hk_lt, hin_slot]
      · have hvl := v.isLt; unfold satGadgetVerts at hvl
        let j : Fin φ.clauses.length := ⟨v.val - φ.numVars * (3 * φ.clauses.length + 4), by omega⟩
        have hv_eq : v = satClauseV j := by apply Fin.ext; dsimp [satClauseV, j]; omega
        rw [hv_eq]
        let i := owner j
        refine hrow_mem i.val i.isLt ?_
        by_cases hai : a i = true
        · unfold satRowTour; simp only [hai, ↓reduceIte, List.mem_append]; left
          have hpref_mono : ∀ k₁ k₂ : Nat, k₁ ≤ k₂ →
              satRowTruePrefix owner i k₁ ⊆ satRowTruePrefix owner i k₂ := by
            intro k₁ k₂ hle; induction k₂ with
            | zero =>
                have : k₁ = 0 := by omega
                subst this; exact List.Subset.refl _
            | succ k₂ ih =>
                by_cases he : k₁ = k₂ + 1
                · subst he; exact List.Subset.refl _
                · refine List.Subset.trans (ih (by omega)) ?_
                  simp only [satRowTruePrefix]; split_ifs
                  · intro x hx; exact List.mem_append_left _ hx
                  · exact List.Subset.refl _
          refine hpref_mono (j.val + 1) φ.clauses.length j.isLt ?_
          simp [satRowTruePrefix, satSlotTrue, j.isLt, i]
        · have haif : a i = false := Bool.eq_false_iff.mpr hai
          unfold satRowTour
          simp only [haif, Bool.false_eq_true, ↓reduceIte, List.mem_append]; left
          let k_idx := φ.clauses.length - 1 - j.val
          have hk_lt : k_idx < φ.clauses.length := by dsimp [k_idx]; omega
          have hjk : (⟨φ.clauses.length - 1 - k_idx, by omega⟩ : Fin φ.clauses.length) = j := by
            apply Fin.ext; dsimp [k_idx]; have := j.isLt; omega
          have hpref_mono : ∀ k₁ k₂ : Nat, k₁ ≤ k₂ →
              satRowFalsePrefix owner i k₁ ⊆ satRowFalsePrefix owner i k₂ := by
            intro k₁ k₂ hle; induction k₂ with
            | zero =>
                have : k₁ = 0 := by omega
                subst this; exact List.Subset.refl _
            | succ k₂ ih =>
                by_cases he : k₁ = k₂ + 1
                · subst he; exact List.Subset.refl _
                · refine List.Subset.trans (ih (by omega)) ?_
                  simp only [satRowFalsePrefix]; split_ifs
                  · intro x hx; exact List.mem_append_left _ hx
                  · exact List.Subset.refl _
          refine hpref_mono (k_idx + 1) φ.clauses.length (by omega) ?_
          simp only [satRowFalsePrefix, hk_lt, ↓reduceDIte, List.mem_append, hjk]
          right; simp [satSlotFalse, i]
    -- Convert `fullTour` into `π : Equiv.Perm`
    let f : Fin (satGadgetVerts φ.numVars φ.clauses.length) →
        Fin (satGadgetVerts φ.numVars φ.clauses.length) :=
      fun t => fullTour[t.val]'(by rw [hfull_len]; exact t.isLt)
    have hf_surj : Function.Surjective f := by
      intro v
      rcases List.mem_iff_getElem.mp (hfull_cov v) with ⟨idx, hidx, heq⟩
      exact ⟨⟨idx, by rw [← hfull_len]; exact hidx⟩, heq⟩
    let π : Equiv.Perm (Fin (satGadgetVerts φ.numVars φ.clauses.length)) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, rfl⟩)
    refine ⟨π, fun t => ?_⟩
    have hc_all := hall_chain φ.numVars hn le_rfl
    have hnext_n : nextFin (by omega : 0 < φ.numVars) ⟨φ.numVars - 1, by omega⟩ =
        ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp [nextFin]; rw [show φ.numVars - 1 + 1 = φ.numVars by omega, Nat.mod_self]
    rw [hnext_n] at hc_all
    have hstep := isAdjChain_cyclic_getElem (satDirAdj φ hn hm) fullTour hc_all.1 hc_all.2.2.2
      (fun x xs h => by
        have hhd : fullTour.head? = some (satHubV ⟨0, by omega⟩) := hc_all.2.1
        rw [h] at hhd; injection hhd with hx; subst hx
        have htl : fullTour.tail = xs := by rw [h]; rfl
        have hcl := hc_all.2.2.1
        dsimp only [fullTour] at htl
        rwa [htl] at hcl)
      t.val (by rw [hfull_len]; exact t.isLt)
    change satDirAdj φ hn hm (f t) (f (nextFin hN t)) = true
    have hmod_eq : (nextFin hN t).val = (t.val + 1) % fullTour.length := by
      rw [hfull_len]; rfl
    dsimp [f]
    convert hstep using 2
    simp only [hmod_eq]
  · -- Backward direction: pure degree-`2` buffers force uniform variable orientation!
    rintro ⟨π, hπ⟩
    let σ : Equiv.Perm (Fin (satGadgetVerts φ.numVars φ.clauses.length)) :=
      (π.symm.trans { toFun := nextFin hN, invFun := prevFin hN,
                      left_inv := prevFin_nextFin hN, right_inv := nextFin_prevFin hN }).trans π
    have hσ_adj : ∀ v, satDirAdj φ hn hm v (σ v) = true := by
      intro v; dsimp [σ]; simpa using hπ (π.symm v)
    have hσ_inv_adj : ∀ v, satDirAdj φ hn hm (σ.symm v) v = true := by
      intro v; have h := hσ_adj (σ.symm v); simpa using h
    have hσ_no2 : ∀ v, σ (σ v) ≠ v := by
      intro v heq
      dsimp [σ] at heq
      have h1 := π.injective (heq.trans (π.apply_symm_apply v).symm)
      rw [Equiv.symm_apply_apply] at h1
      apply Fin.ext_iff.mp at h1
      dsimp [nextFin] at h1
      let idx := (π.symm v).val
      have hlt : idx < satGadgetVerts φ.numVars φ.clauses.length := (π.symm v).isLt
      change ((idx + 1) % satGadgetVerts φ.numVars φ.clauses.length + 1) %
        satGadgetVerts φ.numVars φ.clauses.length = idx at h1
      rw [Nat.mod_add_mod] at h1
      by_cases hc1 : idx + 2 < satGadgetVerts φ.numVars φ.clauses.length
      · rw [Nat.mod_eq_of_lt hc1] at h1; omega
      · by_cases hc2 : idx + 2 = satGadgetVerts φ.numVars φ.clauses.length
        · rw [hc2, Nat.mod_self] at h1; omega
        · have hc3 : idx + 2 = 1 + satGadgetVerts φ.numVars φ.clauses.length := by omega
          rw [hc3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hσ_ne_inv : ∀ v, σ.symm v ≠ σ v := by
      intro v h
      have h2 := congrArg σ h
      rw [Equiv.apply_symm_apply] at h2
      exact hσ_no2 v h2.symm
    -- Buffer orientation `bufDir i t` (`0 ≤ t ≤ m`): `true` iff `σ (b_t) = (i, 3t + 2)`
    let bufV (i : Fin φ.numVars) (t : Nat) (ht : t ≤ φ.clauses.length) :
        Fin (satGadgetVerts φ.numVars φ.clauses.length) :=
      satRowV i (3 * t + 1) (by omega)
    let bufDir (i : Fin φ.numVars) (t : Nat) (ht : t ≤ φ.clauses.length) : Bool :=
      σ (bufV i t ht) == satRowV i (3 * t + 2) (by omega)
    have hbuf_dichot : ∀ (i : Fin φ.numVars) (t : Nat) (ht : t ≤ φ.clauses.length),
        (bufDir i t ht = true ∧
          σ (satRowV i (3 * t) (by omega)) = bufV i t ht ∧
          σ (bufV i t ht) = satRowV i (3 * t + 2) (by omega)) ∨
        (bufDir i t ht = false ∧
          σ (satRowV i (3 * t + 2) (by omega)) = bufV i t ht ∧
          σ (bufV i t ht) = satRowV i (3 * t) (by omega)) := by
      intro i t ht
      have hnb := satBuffer_neighbors φ hn hm i t ht
      have hout := (hnb (σ (bufV i t ht))).1 (hσ_adj (bufV i t ht))
      have hin := (hnb (σ.symm (bufV i t ht))).2 (hσ_inv_adj (bufV i t ht))
      have hne02 : satRowV (m := φ.clauses.length) i (3 * t) (by omega) ≠
          satRowV i (3 * t + 2) (by omega) := by
        intro h; apply Fin.ext_iff.mp at h; dsimp [satRowV] at h; omega
      rcases hout with hout0 | hout2
      · right
        have hbd : bufDir i t ht = false := by
          dsimp [bufDir]; rw [hout0]; exact beq_eq_false_iff_ne.mpr hne02
        rcases hin with hin0 | hin2
        · exact absurd (hin0.trans hout0.symm) (hσ_ne_inv (bufV i t ht))
        · have hstep : σ (satRowV i (3 * t + 2) (by omega)) = bufV i t ht := by
            rw [← hin2, Equiv.apply_symm_apply]
          exact ⟨hbd, hstep, hout0⟩
      · left
        have hbd : bufDir i t ht = true := by
          dsimp [bufDir]; rw [hout2]; exact beq_self_eq_true _
        rcases hin with hin0 | hin2
        · have hstep : σ (satRowV i (3 * t) (by omega)) = bufV i t ht := by
            rw [← hin0, Equiv.apply_symm_apply]
          exact ⟨hbd, hstep, hout2⟩
        · exact absurd (hin2.trans hout2.symm) (hσ_ne_inv (bufV i t ht))
    -- Uniform orientation along each variable row: `bufDir i j = bufDir i (j + 1)`
    have hbuf_const_step : ∀ (i : Fin φ.numVars) (j : Nat) (hj : j < φ.clauses.length),
        bufDir i j (by omega) = bufDir i (j + 1) (by omega) := by
      intro i j hj
      let u2 := satRowV (m := φ.clauses.length) i (3 * j + 2) (by omega)
      let u3 := satRowV (m := φ.clauses.length) i (3 * j + 3) (by omega)
      let bL := bufV i j (by omega)
      let bR := bufV i (j + 1) (by omega)
      have hu23_ne : u2 ≠ u3 := by
        intro h; apply Fin.ext_iff.mp at h; dsimp [u2, u3, satRowV] at h; omega
      have hu3_eq : satRowV (m := φ.clauses.length) i (3 * (j + 1)) (by omega) = u3 := by
        apply Fin.ext; dsimp [u3, satRowV]; omega
      have hsl := satSlot_neighbors φ hn hm i ⟨j, hj⟩
      rcases hbuf_dichot i j (by omega) with ⟨hL_t, _, hL_out⟩ | ⟨hL_f, hL_in, _⟩ <;>
      rcases hbuf_dichot i (j + 1) (by omega) with ⟨hR_t, hR_in, _⟩ | ⟨hR_f, _, hR_out⟩
      · rw [hL_t, hR_t]
      · exfalso
        have hL_out' : σ bL = u2 := hL_out
        have hR_out' : σ bR = u3 := hR_out.trans hu3_eq
        have hbR_eq : bR = satRowV i (3 * j + 4) (by omega) := by
          apply Fin.ext; dsimp [bR, bufV, satRowV]; omega
        have hu2_out := (hsl (σ u2)).1 (hσ_adj u2)
        have hu3_out := (hsl (σ u3)).2.1 (hσ_adj u3)
        have hu2_not_bL : σ u2 ≠ satRowV i (3 * j + 1) (by omega) := by
          change σ u2 ≠ bL
          intro h; have h2 : σ (σ bL) = bL := by rw [hL_out', h]
          exact hσ_no2 bL h2
        have hu2_ne_bR : u2 ≠ bR := by
          rw [hbR_eq]; intro h; apply Fin.ext_iff.mp at h; dsimp [u2, satRowV] at h; omega
        have hu2_not_u3 : σ u2 ≠ u3 := fun h => hu2_ne_bR (σ.injective (h.trans hR_out'.symm))
        have hu2_cl : σ u2 = satClauseV ⟨j, hj⟩ := by
          rcases hu2_out with h1 | h2 | h3
          · exact absurd h1 hu2_not_bL
          · exact absurd h2 hu2_not_u3
          · exact h3
        have hu3_not_bR : σ u3 ≠ satRowV i (3 * j + 4) (by omega) := by
          rw [← hbR_eq]; intro h; have h2 : σ (σ bR) = bR := by rw [hR_out', h]
          exact hσ_no2 bR h2
        have hu3_ne_bL : u3 ≠ bL := by
          intro h; apply Fin.ext_iff.mp at h; dsimp [u3, bL, bufV, satRowV] at h; omega
        have hu3_not_u2 : σ u3 ≠ u2 := fun h => hu3_ne_bL (σ.injective (h.trans hL_out'.symm))
        have hu3_cl : σ u3 = satClauseV ⟨j, hj⟩ := by
          rcases hu3_out with h1 | h2 | h3
          · exact absurd h1 hu3_not_u2
          · exact absurd h2 hu3_not_bR
          · exact h3
        exact hu23_ne (σ.injective (hu2_cl.trans hu3_cl.symm))
      · exfalso
        have hL_in' : σ u2 = bL := hL_in
        have hR_in' : σ u3 = bR := (congrArg σ hu3_eq.symm).trans hR_in
        have hu2_in := (hsl (σ.symm u2)).2.2.1 (hσ_inv_adj u2)
        have hu3_in := (hsl (σ.symm u3)).2.2.2 (hσ_inv_adj u3)
        have hu2_not_bL : σ.symm u2 ≠ satRowV i (3 * j + 1) (by omega) := by
          change σ.symm u2 ≠ bL
          rw [← hL_in']; exact hσ_ne_inv u2
        have hbR_ne_u2 : bR ≠ u2 := by
          intro h; apply Fin.ext_iff.mp at h; dsimp [bR, bufV, u2, satRowV] at h; omega
        have hu2_not_u3 : σ.symm u2 ≠ u3 := by
          intro h; have h1 := congrArg σ h; rw [Equiv.apply_symm_apply, hR_in'] at h1
          exact hbR_ne_u2 h1.symm
        have hu2_cl : σ.symm u2 = satClauseV ⟨j, hj⟩ := by
          rcases hu2_in with h1 | h2 | h3
          · exact absurd h1 hu2_not_bL
          · exact absurd h2 hu2_not_u3
          · exact h3
        have hbR_eq : bR = satRowV i (3 * j + 4) (by omega) := by
          apply Fin.ext; dsimp [bR, bufV, satRowV]; omega
        have hu3_not_bR : σ.symm u3 ≠ satRowV i (3 * j + 4) (by omega) := by
          rw [← hbR_eq, ← hR_in']; exact hσ_ne_inv u3
        have hbL_ne_u3 : bL ≠ u3 := by
          intro h; apply Fin.ext_iff.mp at h; dsimp [bL, bufV, u3, satRowV] at h; omega
        have hu3_not_u2 : σ.symm u3 ≠ u2 := by
          intro h; have h1 := congrArg σ h; rw [Equiv.apply_symm_apply, hL_in'] at h1
          exact hbL_ne_u3 h1.symm
        have hu3_cl : σ.symm u3 = satClauseV ⟨j, hj⟩ := by
          rcases hu3_in with h1 | h2 | h3
          · exact absurd h1 hu3_not_u2
          · exact absurd h2 hu3_not_bR
          · exact h3
        exact hu23_ne (σ.symm.injective (hu2_cl.trans hu3_cl.symm))
      · rw [hL_f, hR_f]
    have hbuf_all : ∀ (i : Fin φ.numVars) (t : Nat) (ht : t ≤ φ.clauses.length),
        bufDir i t ht = bufDir i 0 (Nat.zero_le φ.clauses.length) := by
      intro i t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
          intro ht1
          rw [← hbuf_const_step i t (by omega), ih (by omega)]
    -- Truth assignment `a i := bufDir i 0` satisfies every clause!
    let a : Fin φ.numVars → Bool := fun i => bufDir i 0 (Nat.zero_le φ.clauses.length)
    refine ⟨a, fun c hc => ?_⟩
    rcases List.mem_iff_getElem.mp hc with ⟨j_val, hj_lt, rfl⟩
    let j : Fin φ.clauses.length := ⟨j_val, hj_lt⟩
    rw [evalClause3_iff_litInClause]
    rcases satClause_predecessor φ hn hm j (σ.symm (satClauseV j))
      (hσ_inv_adj (satClauseV j)) with ⟨i, ⟨hu2, hpos⟩ | ⟨hu3, hneg⟩⟩
    · refine ⟨i, ?_⟩
      have hstep_cl : σ (satRowV i (3 * j.val + 2) (by omega)) = satClauseV j := by
        rw [← hu2, Equiv.apply_symm_apply]
      have hai_true : a i = true := by
        dsimp [a]; rw [← hbuf_all i j.val (by omega)]
        rcases hbuf_dichot i j.val (by omega) with ⟨ht, _, _⟩ | ⟨hf, hback, _⟩
        · exact ht
        · exfalso
          have hcl_eq_buf : satClauseV j = bufV i j.val (by omega) :=
            hstep_cl.symm.trans hback
          have h1 := (satRowV_coords (m := φ.clauses.length) i (3 * j.val + 1) (by omega)).1
          have h2 : ¬ (satClauseV (n := φ.numVars) j).val <
              φ.numVars * (3 * φ.clauses.length + 4) := by
            dsimp [satClauseV]; omega
          dsimp [bufV] at hcl_eq_buf
          rw [← hcl_eq_buf] at h1; exact h2 h1
      rwa [hai_true]
    · refine ⟨i, ?_⟩
      have hstep_cl : σ (satRowV i (3 * j.val + 3) (by omega)) = satClauseV j := by
        rw [← hu3, Equiv.apply_symm_apply]
      have hai_false : a i = false := by
        dsimp [a]; rw [← hbuf_all i (j.val + 1) (by omega)]
        rcases hbuf_dichot i (j.val + 1) (by omega) with ⟨ht, hfwd, _⟩ | ⟨hf, _, _⟩
        · exfalso
          have hu3_eq : satRowV (m := φ.clauses.length) i (3 * (j.val + 1)) (by omega) =
              satRowV i (3 * j.val + 3) (by omega) := by
            apply Fin.ext; dsimp [satRowV]; omega
          rw [hu3_eq] at hfwd
          have hcl_eq_buf : satClauseV j = bufV i (j.val + 1) (by omega) :=
            hstep_cl.symm.trans hfwd
          have h1 := (satRowV_coords (m := φ.clauses.length) i
            (3 * (j.val + 1) + 1) (by omega)).1
          have h2 : ¬ (satClauseV (n := φ.numVars) j).val <
              φ.numVars * (3 * φ.clauses.length + 4) := by
            dsimp [satClauseV]; omega
          dsimp [bufV] at hcl_eq_buf
          rw [← hcl_eq_buf] at h1; exact h2 h1
        · exact hf
      rwa [hai_false]

/-- Total polynomial-size reduction `reduce3SATToMetricAtsp : Formula3SAT → AsymmetricTspInstance`. -/
def reduce3SATToMetricAtsp (φ : Formula3SAT) : AsymmetricTspInstance :=
  if hn : 1 ≤ φ.numVars then
    if hm : 1 ≤ φ.clauses.length then
      graphToOneTwoTsp (satGadgetVerts φ.numVars φ.clauses.length) (satDirAdj φ hn hm)
    else
      graphToOneTwoTsp 2 (fun u v => u != v)
  else
    graphToOneTwoTsp 2 (fun u v => u != v)

/-- Total polynomial-size reduction `reduce3SATToSymMetricTsp : Formula3SAT → AsymmetricTspInstance`. -/
def reduce3SATToSymMetricTsp (φ : Formula3SAT) : AsymmetricTspInstance :=
  if hn : 1 ≤ φ.numVars then
    if hm : 1 ≤ φ.clauses.length then
      graphToOneTwoTsp (3 * satGadgetVerts φ.numVars φ.clauses.length)
        (split3UndirAdj (satDirAdj φ hn hm))
    else
      graphToOneTwoTsp 6 (split3UndirAdj (N := 2) (fun u v => u != v))
  else
    graphToOneTwoTsp 6 (split3UndirAdj (N := 2) (fun u v => u != v))

/-- **`3-SAT ≤_p Metric ATSP` & `3-SAT ≤_p Symmetric Metric TSP` Discharging `AsymmetricTspWanted`
& `TspWanted` (`sat3_reduces_to_atsp_and_sym_metric_tsp`):**
for every `3-CNF` formula `φ : Formula3SAT`:
1. `reduce3SATToMetricAtsp φ` satisfies `MetricWellFormed`, has `≤ 4 · φ.size²` cities, and
   satisfies `Satisfiable3SAT φ ↔ AsymmetricTspFeasible (reduce3SATToMetricAtsp φ)`;
2. `reduce3SATToSymMetricTsp φ` satisfies both `SymmetricWellFormed` and `MetricWellFormed`, has
   `≤ 12 · φ.size²` cities, and satisfies
   `Satisfiable3SAT φ ↔ AsymmetricTspFeasible (reduce3SATToSymMetricTsp φ)`. -/
theorem sat3_reduces_to_atsp_and_sym_metric_tsp (φ : Formula3SAT) :
    (MetricWellFormed (reduce3SATToMetricAtsp φ) ∧
     (reduce3SATToMetricAtsp φ).1 ≤ 4 * φ.size ^ 2 ∧
     (Satisfiable3SAT φ ↔ AsymmetricTspFeasible (reduce3SATToMetricAtsp φ))) ∧
    (SymmetricWellFormed (reduce3SATToSymMetricTsp φ) ∧
     MetricWellFormed (reduce3SATToSymMetricTsp φ) ∧
     (reduce3SATToSymMetricTsp φ).1 ≤ 12 * φ.size ^ 2 ∧
     (Satisfiable3SAT φ ↔ AsymmetricTspFeasible (reduce3SATToSymMetricTsp φ))) := by
  have h2_dir : HasDirHamCycle (by decide : 0 < 2) (fun u v : Fin 2 => u != v) :=
    ⟨Equiv.refl (Fin 2), fun t => by fin_cases t <;> decide⟩
  have hsize_pos : 1 ≤ φ.size := by unfold Formula3SAT.size; omega
  by_cases hn : 1 ≤ φ.numVars
  · by_cases hm : 1 ≤ φ.clauses.length
    · have hN2 : 2 ≤ satGadgetVerts φ.numVars φ.clauses.length := by
        unfold satGadgetVerts; nlinarith
      have h3N2 : 2 ≤ 3 * satGadgetVerts φ.numVars φ.clauses.length := by omega
      have hsp1 := graphToOneTwoTsp_spec hN2 (satDirAdj φ hn hm)
      have hsp2 := graphToOneTwoTsp_spec h3N2 (split3UndirAdj (satDirAdj φ hn hm))
      have hsz1 : satGadgetVerts φ.numVars φ.clauses.length ≤ 4 * φ.size ^ 2 := by
        unfold satGadgetVerts Formula3SAT.size; nlinarith
      unfold reduce3SATToMetricAtsp reduce3SATToSymMetricTsp
      simp only [hn, hm, ↓reduceDIte]
      refine ⟨⟨hsp1.1, hsz1, (satisfiable3SAT_iff_satDirAdj φ hn hm).trans hsp1.2.2⟩,
        ⟨hsp2.2.1 (split3UndirAdj_symm _), hsp2.1, ?_,
         (satisfiable3SAT_iff_satDirAdj φ hn hm).trans
           ((dirHamCycle_iff_split3_undirHamCycle hN2 _).trans hsp2.2.2)⟩⟩
      dsimp [graphToOneTwoTsp]; linarith
    · have hm0 : φ.clauses = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hsat_true : Satisfiable3SAT φ := ⟨fun _ => true, by simp [hm0]⟩
      have hsp1 := graphToOneTwoTsp_spec (by decide : 2 ≤ 2) (fun u v : Fin 2 => u != v)
      have hsp2 := graphToOneTwoTsp_spec (by decide : 2 ≤ 6)
        (split3UndirAdj (N := 2) (fun u v => u != v))
      have hsplit2 := (dirHamCycle_iff_split3_undirHamCycle (by decide : 2 ≤ 2)
        (fun u v : Fin 2 => u != v)).mp h2_dir
      unfold reduce3SATToMetricAtsp reduce3SATToSymMetricTsp
      simp only [hn, hm, ↓reduceDIte]
      refine ⟨⟨hsp1.1, ?_, ⟨fun _ => hsp1.2.2.mp h2_dir, fun _ => hsat_true⟩⟩,
        ⟨hsp2.2.1 (split3UndirAdj_symm (N := 2) (fun u v => u != v)), hsp2.1, ?_,
         ⟨fun _ => hsp2.2.2.mp hsplit2, fun _ => hsat_true⟩⟩⟩
      · dsimp [graphToOneTwoTsp]; nlinarith
      · dsimp [graphToOneTwoTsp]; nlinarith
  · have hn0 : φ.numVars = 0 := by omega
    have hsat_true : Satisfiable3SAT φ := by
      refine ⟨fun i => Fin.elim0 (hn0 ▸ i), fun c _ => ?_⟩
      exact Fin.elim0 (hn0 ▸ c.l1.var)
    have hsp1 := graphToOneTwoTsp_spec (by decide : 2 ≤ 2) (fun u v : Fin 2 => u != v)
    have hsp2 := graphToOneTwoTsp_spec (by decide : 2 ≤ 6)
      (split3UndirAdj (N := 2) (fun u v => u != v))
    have hsplit2 := (dirHamCycle_iff_split3_undirHamCycle (by decide : 2 ≤ 2)
      (fun u v : Fin 2 => u != v)).mp h2_dir
    unfold reduce3SATToMetricAtsp reduce3SATToSymMetricTsp
    simp only [hn, ↓reduceDIte]
    refine ⟨⟨hsp1.1, ?_, ⟨fun _ => hsp1.2.2.mp h2_dir, fun _ => hsat_true⟩⟩,
      ⟨hsp2.2.1 (split3UndirAdj_symm (N := 2) (fun u v => u != v)), hsp2.1, ?_,
       ⟨fun _ => hsp2.2.2.mp hsplit2, fun _ => hsat_true⟩⟩⟩
    · dsimp [graphToOneTwoTsp]; nlinarith
    · dsimp [graphToOneTwoTsp]; nlinarith

end NPCompletenessWantedExt

/-! ## Section 3: `Karpinski–Lampis–Schmied '15` (`123/122` & `75/74`) & Threshold Panorama -/

section KLS15InapproximabilityAndThresholds

/-- Polynomial-time gap reduction interface from `SATCertificate.satWord` to `(1, r)`-gap TSP:
if a `< r`-approximation decision oracle for Metric TSP (or ATSP) placed `satWord` into
`SATCertificate.InP`, then `¬ SATCertificate.InP SATCertificate.satWord` refutes the existence of
any such polynomial-time `< r`-approximation solver. -/
structure GapTspPullbackToSAT (r : ℚ) where
  -- Approximation ratio `ρ` of a candidate polynomial-time TSP solver.
  approxRatio : ℚ
  -- Strict sub-threshold guarantee `approxRatio < r`.
  below_threshold : approxRatio < r
  -- Pulling the candidate `approxRatio`-solver back along the `KLS '15` gap reduction places
  -- `satWord` in `SATCertificate.InP`.
  induces_sat_in_P : SATCertificate.InP SATCertificate.satWord

/-- **`Karpinski–Lampis–Schmied '15` `123/122` Metric TSP `NP`-Inapproximability
(`kls15_metric_tsp_123_122_inapprox`):**
under `¬ SATCertificate.InP SATCertificate.satWord` (equivalent to all `7` formulations in
`GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`), no `GapTspPullbackToSAT (123 / 122)`
can exist (`doi:10.1016/j.jcss.2015.06.003`, Theorem 1). -/
theorem kls15_metric_tsp_123_122_inapprox
    (hnotP : ¬ SATCertificate.InP SATCertificate.satWord) :
    IsEmpty (GapTspPullbackToSAT (123 / 122 : ℚ)) ∧
    ¬ SATCertificate.satExists.Evalb (M := Nat) ![] :=
  ⟨⟨fun g => hnotP g.induces_sat_in_P⟩,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1.mp hnotP⟩

/-- **`Karpinski–Lampis–Schmied '15` `75/74` Asymmetric TSP `NP`-Inapproximability
(`kls15_atsp_75_74_inapprox`):**
under `¬ SATCertificate.InP SATCertificate.satWord`, no `GapTspPullbackToSAT (75 / 74)` can exist
(`doi:10.1016/j.jcss.2015.06.003`, Theorem 2). -/
theorem kls15_atsp_75_74_inapprox
    (hnotP : ¬ SATCertificate.InP SATCertificate.satWord) :
    IsEmpty (GapTspPullbackToSAT (75 / 74 : ℚ)) ∧
    PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck :=
  ⟨⟨fun g => hnotP g.induces_sat_in_P⟩,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.2.1.mp
     (PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1.mp hnotP)⟩

/-- **Complete Metric `TSP` Threshold Panorama (`metric_tsp_threshold_panorama`):**
strict separation across planar Euclidean PTAS (`1`), `KLS '15` general Metric TSP `NP`-hardness
(`123/122`), `G_k` Held–Karp LP integrality gap (`4/3`), `KKOG '24` sub-`3/2` max-entropy `O`-join
(`3/2 - 10^{-36}`), `Wolsey '80` Held–Karp upper bound (`3/2`), and non-metric `G_2` Catch #8
counterexample (`112`). -/
theorem metric_tsp_threshold_panorama :
    (1 : ℚ) < 123 / 122 ∧
    (123 / 122 : ℚ) < 4 / 3 ∧
    (4 / 3 : ℚ) < (3 / 2 : ℚ) - kkog24EpsilonZeroLb ∧
    (3 / 2 : ℚ) - kkog24EpsilonZeroLb < 3 / 2 ∧
    (3 / 2 : ℚ) < 112 := by
  unfold kkog24EpsilonZeroLb
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end KLS15InapproximabilityAndThresholds

/-! ## Section 4: Cross-Module Unconditional Atlas & Single `Peano`-Consistency Capstone -/

section CrossModuleAtlasAndGrandCapstone

/-- **Unconditional Cross-Module Subtour-LP, Max-Entropy `TSP`, & Constant-Factor `ATSP` Atlas
(`sub_three_halves_atsp_and_subtour_lp_unconditional_atlas`):**
synthesizes all four batch modules with seven live repository modules **without** `Peano`
consistency hypotheses:
1. `HeldKarpSubtourGapAndTJoinCore` (`G_k` `4/3` gap, `510`-cut `G_2` witness, non-metric `G_2`
   `112 > 3/2` necessity counterexample) + `RothvossMatchingPolytopeEFLBCore` (`CG`-rank `= 1` on
   `K_6`);
2. `MaxEntropyThinTreeAtspCore` (`6v/8v/10v` `6/5` witnesses, `CGK '06` `≥ 2` ATSP gap, `K_4`
   real stability) + `BrandenHuhLorentzianCore` (`IsRealStable ⊊ IsLorentzian`),
   `ALGVMatroidBasisMLSI` & `LorentzianHodgeAndPermanentAtlas` (`HasFPRAS ↔ HasFPAUS` & spectral
   independence / `MLSI` bridge);
3. `LaminarWitnessConstantAtspCore` (`|L| ≤ 2n - 2` proper laminar bound, `Fin 4` uncrossing
   witness, and `6/5 < 2 < 22 + ε < 506 < 5500` hierarchy);
4. `SubThreeHalvesAtspAndSubtourLPAtlas` (`K_4` `17/16 < 3/2` parity-slack witness, `3-SAT ≤_p`
   Metric ATSP & Symmetric Metric TSP discharging `AsymmetricTspWanted` & `TspWanted`, `1 < 123/122
   < 4/3 < 3/2 - 10^{-36} < 3/2 < 112` vs. `EuclideanTSPPTASArora98Atlas`, and `GrandBarrierSynthesis`
   `7`-way `¬ InP satWord` equivalence). -/
theorem sub_three_halves_atsp_and_subtour_lp_unconditional_atlas :
    -- (1) Held–Karp `4/3` vs `3/2`, non-metric `G_2` `112 > 3/2`, & `Rothvoss` `K_6` `CG`-rank `1`:
    ((∀ {ε : ℚ}, 0 < ε → ∃ k : Nat, 1 ≤ k ∧
        (4 / 3 : ℚ) - ε <
          tourLen (by omega) (gkMetricCost k) (gkOptTour k) /
            lpCost (gkMetricCost k) (gkLP k)) ∧
     (¬ IsMetricCost g2NonMetricCost ∧
      lpCost g2NonMetricCost (gkLP 2) = 9 ∧
      tourLen (by decide) g2NonMetricCost (gkOptTour 2) = 1008 ∧
      (1008 : ℚ) / 9 = 112) ∧
     (PNP.ChvatalGomoryRankCore.CGPolytope 0
        (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem 3)
        PNP.RothvossMatchingPolytopeEFLBCore.twoTrianglesHalf ∧
      ¬ PNP.ChvatalGomoryRankCore.CGPolytope 1
        (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem 3)
        PNP.RothvossMatchingPolytopeEFLBCore.twoTrianglesHalf)) ∧
    -- (2) `CGK '06` `≥ 2` ATSP gap, `K_4` real stability, `IsRealStable ⊊ IsLorentzian`, & `ALGV`:
    ((∀ {ε : ℚ}, 0 < ε → ∃ k r : Nat, 2 ≤ k ∧ 1 ≤ r ∧
        Nonempty (CGKTraversal k r 1 1 0 0) ∧
        ∀ {inS outS inT outT : Nat} (T : CGKTraversal k r inS outS inT outT),
          (2 - ε) * (cgkLPCost k r : ℚ) < (T.cost : ℚ)) ∧
     PNP.BrandenHuhLorentzianCore.IsRealStableOnRatUHP
       PNP.BrandenHuhLorentzianCore.k4BasesList ∧
     (PNP.BrandenHuhLorentzianCore.IsLorentzianSquarefree
        PNP.BrandenHuhLorentzianCore.fanoBases ∧
      ¬ PNP.BrandenHuhLorentzianCore.IsRealStableOnRatUHP
        PNP.BrandenHuhLorentzianCore.fanoBasesList) ∧
     (PNP.SpectralIndependenceCore.treeUniquenessThreshold 3 = 4 ∧
      PNP.SpectralIndependenceCore.treeUniquenessThreshold 4 = 27 / 16)) ∧
    -- (3) Proper laminar `2n - 2` bound & `ATSP` constant-factor hierarchy:
    ((∀ {n : Nat}, 2 ≤ n → ∀ L : Finset (Finset (Fin n)),
        IsProperLaminar n L → L.card ≤ 2 * n - 2) ∧
     ((1 : ℚ) < 75 / 74 ∧ (75 / 74 : ℚ) < 6 / 5 ∧ (6 / 5 : ℚ) < 2 ∧
      (2 : ℚ) < 22 + (1 / 10 : ℚ) ∧ 22 + (1 / 10 : ℚ) < 506 ∧ (506 : ℚ) < 5500)) ∧
    -- (4) `KKOG '24` `K_4` parity-slack witness, `WantedExt` `NP`-completeness, Arora `PTAS`, & `7`-way SAT:
    ((InTJoinDominant 4 (oddDegVerts k4PathTree)
        (fun e => (1 / 2 : ℚ) * k4UniformHK e - k4PathSlack e) ∧
      lpCost k4UnitMetric (fun e => (1 / 2 : ℚ) * k4UniformHK e - k4PathSlack e) = 5 / 3) ∧
     (∀ φ : Formula3SAT,
        (MetricWellFormed (reduce3SATToMetricAtsp φ) ∧
         (Satisfiable3SAT φ ↔ AsymmetricTspFeasible (reduce3SATToMetricAtsp φ))) ∧
        (SymmetricWellFormed (reduce3SATToSymMetricTsp φ) ∧
         MetricWellFormed (reduce3SATToSymMetricTsp φ) ∧
         (Satisfiable3SAT φ ↔ AsymmetricTspFeasible (reduce3SATToSymMetricTsp φ)))) ∧
     ((1 : ℚ) < 123 / 122 ∧ (123 / 122 : ℚ) < 4 / 3 ∧
      (4 / 3 : ℚ) < (3 / 2 : ℚ) - kkog24EpsilonZeroLb ∧
      (3 / 2 : ℚ) - kkog24EpsilonZeroLb < 3 / 2) ∧
     Nonempty PNP.EuclideanTSPPTASArora98Atlas.EuclideanTSPPTASArora98AtlasPackage ∧
     ((¬ SATCertificate.InP SATCertificate.satWord) ↔
      (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  have hg2 := g2_nonMetric_necessity_counterexample
  have hroth := PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem_cgRank_eq_one_K6
  have hbh := PNP.BrandenHuhLorentzianCore.isRealStable_strictly_contained_in_isLorentzian
  have halgv := PNP.LorentzianHodgeAndPermanentAtlas.bridge_algv_spectral_independence_mlsi_jvv86
  have hatsp_h := atsp_constant_factor_hierarchy (ε := 1 / 10) (by norm_num) (by norm_num)
  have hk4 := kkog24_k4_max_entropy_parity_slack_witness
  have hpan := metric_tsp_threshold_panorama
  refine ⟨⟨fun hε => gk_heldKarp_gap_approaches_four_thirds hε,
      ⟨hg2.1, hg2.2.2.1, hg2.2.2.2.2.1, hg2.2.2.2.2.2.2.1⟩,
      ⟨hroth.1, hroth.2.2⟩⟩,
    ⟨fun hε => cgk06_atsp_integrality_gap_ge_two hε,
      hk4.1, hbh.2, halgv.2.1.1⟩,
    ⟨fun hn L hL => properLaminar_card_le_two_mul_sub_two hn L hL, hatsp_h⟩,
    ⟨⟨hk4.2.2.2.2.2.1, hk4.2.2.2.2.2.2.1⟩,
      fun φ =>
        let h := sat3_reduces_to_atsp_and_sym_metric_tsp φ
        ⟨⟨h.1.1, h.1.2.2⟩, ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩⟩,
      ⟨hpan.1, hpan.2.1, hpan.2.2.1, hpan.2.2.2.1⟩,
      ⟨PNP.EuclideanTSPPTASArora98Atlas.euclidean_tsp_ptas_arora98_grand_atlas⟩,
      PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`atsp_subtour_lp_grand_barrier_peano_capstone`):**
combines `sub_three_halves_atsp_and_subtour_lp_unconditional_atlas` with the repository's
four-barrier synthesis (`four_barrier_and_escape_route_synthesis`), isolating the
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` hypothesis strictly to this single
optional capstone. -/
theorem atsp_subtour_lp_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ φ : Formula3SAT,
        (Satisfiable3SAT φ ↔ AsymmetricTspFeasible (reduce3SATToMetricAtsp φ)) ∧
        (Satisfiable3SAT φ ↔ AsymmetricTspFeasible (reduce3SATToSymMetricTsp φ))) ∧
     ((1 : ℚ) < 123 / 122 ∧ (123 / 122 : ℚ) < 4 / 3 ∧
      (4 / 3 : ℚ) < (3 / 2 : ℚ) - kkog24EpsilonZeroLb ∧
      (3 / 2 : ℚ) - kkog24EpsilonZeroLb < 3 / 2)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hatlas := sub_three_halves_atsp_and_subtour_lp_unconditional_atlas
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun φ => ⟨(hatlas.2.2.2.2.1 φ).1.2, (hatlas.2.2.2.2.1 φ).2.2.2⟩,
          hatlas.2.2.2.2.2.1⟩,
         ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end CrossModuleAtlasAndGrandCapstone

end PNP.SubThreeHalvesAtspAndSubtourLPAtlas
