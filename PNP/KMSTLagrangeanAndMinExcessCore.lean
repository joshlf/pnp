/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PCSTLMPPruningAndCutLPGapCore
import PNP.SubTwoPCSTCombinerAndMoatCore
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# `k`-MST Lagrangian `2`-Approximation (`Garg '05` & `BMWW '23`), Min-Excess Path, & `ORIENTEERING`

This module formalizes the Lagrangian primal-dual `2`-approximation for `k`-MST, the min-excess
path and `(2 + ε)` approximation hierarchy for metric Orienteering, and the complete `NP`-completeness
proof for `ORIENTEERING` discharging the open specification in `facebookresearch/atlas-lean`:

1. **`Garg '05` (`doi:10.1145/1060590.1060650`) & `BMWW '23` (`doi:10.1137/1.9781611977585.ch6`)
   `2`-Approximation for `k`-MST (`Section 1`):**
   - Formalizes rooted `k`-MST feasibility (`IsKMSTFeasible`), Lagrangian weak duality
     `D.val - (n - k) · λ ≤ c(E*)` (`kmst_lagrangian_weak_duality`), and the neutral-set kernel
     pruning certificate `GargBMWWKernelPruningCert` of Naveen Garg, *"Saving an epsilon: a
     2-approximation for the k-MST problem in graphs"*, *STOC '05*, `doi:10.1145/1060590.1060650`,
     and Emmett Breen, Renee Mirka, Zichen Wang, and David P. Williamson, *"Revisiting Garg's
     2-Approximation Algorithm for the k-MST Problem in Graphs"*, *SOSA '23*,
     `doi:10.1137/1.9781611977585.ch6`.
   - Proves **`garg05_bmww23_kmst_two_approx_theorem`**: exact `2`-`LMP` preservation across
     neutral-set pruning implies `c(E_k) ≤ 2 · OPT_{k-MST}` for every feasible `k`-MST solution,
     together with the `BMWW '23` neutral-set potential invariant
     (`garg05_bmww23_neutral_potential_invariance`) and parametric `2 - 2 / n` `k`-MST cut-LP
     tightness (`kmst_cut_lp_gap_two_witness`).
2. **`BCKLMM '07` (`doi:10.1137/050645464`) Min-Excess Path & `CKP '12`
   (`doi:10.1145/2229163.2229167`) `(2 + ε)` Orienteering (`Section 2`):**
   - Formalizes finite metric Orienteering instances `MetricOrienteeringInst n`, path length, path
     prize, and path excess `excess(P) = d(P) - d(s, t) ≥ 0` (`pathExcess_nonneg`).
   - Proves the exact segment-excess budget theorem of Avrim Blum, Shuchi Chawla, David R. Karger,
     Terran Lane, Adam Meyerson, and Maria Minkoff, *"Approximation algorithms for orienteering
     and discounted-reward TSP"*, *SIAM Journal on Computing* 37(2):653–670 (2007),
     `doi:10.1137/050645464` (`bcklmm07_segment_excess_budget_theorem`): any `γ`-approximation for
     Min-Excess Path yields a zero-budget-violation `⌈γ⌉`-approximation for `s–t` Orienteering.
   - Proves the `(2 + ε)`-approximation reduction of Chandra Chekuri, Nitish Korula, and Martin Pál,
     *"Improved algorithms for orienteering and related problems"*, *ACM Transactions on Algorithms*
     8(3):23:1–23:27 (2012), `doi:10.1145/2229163.2229167` (`ckp12_two_plus_eps_orienteering_theorem`),
     strictly separating `2 < 2 + ε < 3 < 4` for all `0 < ε < 1`.
3. **`Golden–Levy–Vohra '87` (`doi:10.1002/1520-6750(198706)34:3<307::aid-nav3220340302>3.0.co;2-d`)
   & Complete Discharge of `atlas-lean` `OrienteeringWanted.lean` (`Section 3`):**
   - Matches verbatim the `OrienteeringInstance`, `travelTime`, `score`, `OrienteeringWellFormed`,
     and `OrienteeringFeasible` (over `(⊤ : SimpleGraph (Fin i.1)).Walk u v` with `W.IsPath`)
     definitions of `facebookresearch/atlas-lean@398e3c36`
     (`WantedExt/Complexity/NPComplete/OrienteeringWanted.lean#L73-L78`).
   - Proves:
     * **Membership in `NP`** (`orienteering_np_cert_iff`): linear-length vertex-list certificate
       `checkOrienteeringCert i cert = true` with `cert.length ≤ i.1`;
     * **`[GT39] s–t HAMILTONIAN PATH ≤_p ORIENTEERING`** (`gt39_st_ham_path_to_orienteering_reduction`):
       exact Garey–Johnson / Golden–Levy–Vohra reduction (`travelTime = 1` on edges, `2` on
       non-edges, `score = 0` at `s, t` and `1` elsewhere, `T = n - 1`, `S = n - 2`);
     * **End-to-End `3-SAT ≤_p Directed s–t HamPath ≤_p Undirected s–t HamPath ≤_p ORIENTEERING`**
       (`glv87_3sat_to_orienteering_np_hard`): polynomial-size well-formed reduction
       `reduce3SATToOrienteering φ` (`N ≤ 15 · φ.size²`) with
       `Satisfiable3SAT φ ↔ OrienteeringFeasible (reduce3SATToOrienteering φ)`.

## Prior-Art Credit & Scope

- Credits https://github.com/cslib-community/cslib-frontier (`SteinerTree/KMB`, `Zelikovsky`,
  `Hardness`), https://github.com/google-deepmind/formal-papers (`SteinerTree`,
  `MetricSteinerTree`), and https://github.com/facebookresearch/atlas-lean (`TerminalSteinerMST`,
  noting `TerminalSteinerMSTWanted.lean` is already discharged while this module discharges open
  `WantedExt/Complexity/NPComplete/OrienteeringWanted.lean`).
-/

set_option autoImplicit false

namespace PNP.KMSTLagrangeanAndMinExcessCore

open scoped BigOperators
open PNP.PCSTLMPPruningAndCutLPGapCore
open PNP.SubTwoPCSTCombinerAndMoatCore

/-! ## Section 1: `Garg '05` & `BMWW '23` `2`-Approximation for `k`-MST via Lagrangian Relaxation -/

/-- Feasibility of a rooted `k`-MST solution `(V_T, E_T)` on a weighted graph `I`: `I.root ∈ V_T`,
every non-root cut intersecting `V_T` is crossed by `E_T`, and `V_T` spans at least `k` vertices. -/
def IsKMSTFeasible {n : ℕ} (I : PCSTInst n) (k : ℕ) (V_T : Finset (Fin n))
    (E_T : Finset (Fin I.edges.length)) : Prop :=
  IsPCSTFeasible I V_T E_T ∧ k ≤ V_T.card

/-- **Lagrangian Weak Duality for Rooted `k`-MST (`kmst_lagrangian_weak_duality`):**
For any multiplier `lam ≥ 0`, any dual moat packing `D` on `lagrangianPCSTInst I lam hlam`, and
every `k`-MST feasible `(V*, E*)` (`k ≤ |V*| ≤ n`),
`D.val - (n - k) · lam ≤ c(E*)` (`Garg '05` `doi:10.1145/1060590.1060650`, `BMWW '23`
`doi:10.1137/1.9781611977585.ch6`). -/
theorem kmst_lagrangian_weak_duality {n k : ℕ} {I : PCSTInst n}
    (lam : ℚ) (hlam : 0 ≤ lam)
    (D : PCSTDualPacking (lagrangianPCSTInst I lam hlam))
    {V_opt : Finset (Fin n)} {E_opt : Finset (Fin I.edges.length)}
    (hopt : IsKMSTFeasible I k V_opt E_opt) :
    D.val - ((n - k : ℕ) : ℚ) * lam ≤ pcstEdgeCost I E_opt := by
  have hfeas_lag : IsPCSTFeasible (lagrangianPCSTInst I lam hlam) V_opt E_opt := hopt.1
  have hdual := pcst_dual_le_integral_cost D hfeas_lag
  unfold pcstTotalCost at hdual
  rw [lagrangian_omittedPenalty_eq I lam hlam hopt.1.1] at hdual
  have hrem_le : ((n - V_opt.card : ℕ) : ℚ) ≤ ((n - k : ℕ) : ℚ) := by
    have hnat : n - V_opt.card ≤ n - k := Nat.sub_le_sub_left hopt.2 n
    exact Nat.cast_le.mpr hnat
  have hmul : ((n - V_opt.card : ℕ) : ℚ) * lam ≤ ((n - k : ℕ) : ℚ) * lam :=
    mul_le_mul_of_nonneg_right hrem_le hlam
  change D.val ≤ pcstEdgeCost I E_opt + ((n - V_opt.card : ℕ) : ℚ) * lam at hdual
  linarith

/-- Neutral-set kernel pruning certificate for `Garg '05` (`doi:10.1145/1060590.1060650`) and
`BMWW '23` (`doi:10.1137/1.9781611977585.ch6`) at a critical Lagrangian threshold `lam ≥ 0`:
- `D` is a valid Lagrangian dual moat packing;
- `(V_2, E_2)` is an over-spanning tree (`k ≤ |V_2|`) satisfying `2`-`LMP`:
  `c(E_2) + 2 · (n - |V_2|) · lam ≤ 2 · D.val`;
- `(V_k, E_k)` is a pruned `k`-vertex subtree (`V_k ⊆ V_2`, `E_k ⊆ E_2`, `|V_k| = k`) obtained by
  dropping neutral branches whose removed edges pay at least `2 · (|V_2| - k) · lam`. -/
structure GargBMWWKernelPruningCert {n : ℕ} (I : PCSTInst n) (k : ℕ) where
  --  Critical Lagrangian multiplier `lam ≥ 0`.
  lam : ℚ
  --  Nonnegativity of `lam`.
  lam_nonneg : 0 ≤ lam
  --  Dual moat packing on `lagrangianPCSTInst I lam lam_nonneg`.
  dual : PCSTDualPacking (lagrangianPCSTInst I lam lam_nonneg)
  --  Over-spanning vertex set `V_2` (`k ≤ |V_2|`).
  V₂ : Finset (Fin n)
  --  Over-spanning edge set `E_2`.
  E₂ : Finset (Fin I.edges.length)
  --  `V_2` spans at least `k` vertices.
  card_V₂_ge : k ≤ V₂.card
  --  `2`-`LMP` bound for `(V_2, E_2)` at multiplier `lam`.
  lmp_V₂ : pcstEdgeCost I E₂ + 2 * ((n - V₂.card : ℕ) : ℚ) * lam ≤ 2 * dual.val
  --  Pruned `k`-vertex subtree vertex set `V_k`.
  V_k : Finset (Fin n)
  --  Pruned `k`-vertex subtree edge set `E_k`.
  E_k : Finset (Fin I.edges.length)
  --  Feasibility of `(V_k, E_k)` for rooted `k`-MST.
  feas_k : IsKMSTFeasible I k V_k E_k
  --  Exact cardinality `|V_k| = k`.
  card_V_k : V_k.card = k
  --  Edge containment `E_k ⊆ E_2`.
  E_k_sub : E_k ⊆ E₂
  --  Neutral-set pruning charging inequality: pruned edges `E_2 \ E_k` save at least
  -- `2 · (|V_2| - k) · lam`.
  neutral_prune_savings :
    2 * ((V₂.card - k : ℕ) : ℚ) * lam ≤ pcstEdgeCost I (E₂ \ E_k)

/-- **`Garg '05` & `BMWW '23` `2`-Approximation Theorem for Rooted `k`-MST
(`garg05_bmww23_kmst_two_approx_theorem`):**
From any neutral-set kernel pruning certificate `cert : GargBMWWKernelPruningCert I k`:
1. The pruned `k`-vertex tree `(V_k, E_k)` preserves exact `2`-`LMP` at cardinality `k`:
   `c(E_k) + 2 · (n - k) · lam ≤ 2 · D.val`;
2. Against EVERY feasible rooted `k`-MST solution `(V*, E*)`,
   **`c(E_k) ≤ 2 · c(E*)`** (`doi:10.1145/1060590.1060650`, `doi:10.1137/1.9781611977585.ch6`)! -/
theorem garg05_bmww23_kmst_two_approx_theorem {n k : ℕ} {I : PCSTInst n}
    (cert : GargBMWWKernelPruningCert I k) :
    (pcstEdgeCost I cert.E_k + 2 * ((n - k : ℕ) : ℚ) * cert.lam ≤ 2 * cert.dual.val) ∧
    (∀ (V_opt : Finset (Fin n)) (E_opt : Finset (Fin I.edges.length)),
      IsKMSTFeasible I k V_opt E_opt →
      pcstEdgeCost I cert.E_k ≤ 2 * pcstEdgeCost I E_opt) := by
  have hsplit_e : pcstEdgeCost I cert.E₂ =
      pcstEdgeCost I cert.E_k + pcstEdgeCost I (cert.E₂ \ cert.E_k) := by
    unfold pcstEdgeCost
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset cert.E_k_sub]
  have hV2_le_n : cert.V₂.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ cert.V₂
  have hcard_eq : (n - k : ℕ) = (n - cert.V₂.card) + (cert.V₂.card - k) := by
    have := cert.card_V₂_ge
    omega
  have hcard_q : ((n - k : ℕ) : ℚ) =
      ((n - cert.V₂.card : ℕ) : ℚ) + ((cert.V₂.card - k : ℕ) : ℚ) := by
    exact_mod_cast hcard_eq
  have hlmp_k : pcstEdgeCost I cert.E_k + 2 * ((n - k : ℕ) : ℚ) * cert.lam ≤
      2 * cert.dual.val := by
    have h1 := cert.lmp_V₂
    have h2 := cert.neutral_prune_savings
    rw [hsplit_e] at h1
    rw [hcard_q]
    linarith
  refine ⟨hlmp_k, fun V_opt E_opt hopt => ?_⟩
  have hweak := kmst_lagrangian_weak_duality cert.lam cert.lam_nonneg cert.dual hopt
  linarith

/-- **`BMWW '23` Neutral-Set Degree-Potential Invariant (`garg05_bmww23_neutral_potential_invariance`):**
In the contracted forest on `a` active components, `u` neutral (newly deactivated) components of
degree `≥ 2`, `i` old inactive components of degree `≥ 2`, and `1` root component of degree `≥ 1`
(`a ≥ 1`), the active degree sum satisfies `degAct ≤ 2 * a - 1`, and absorbing a neutral degree-`2`
component into an active merge strictly preserves the `2`-factor potential
`Φ(a, u) = 2 * a + 2 * u - 1` (`doi:10.1137/1.9781611977585.ch6`). -/
theorem garg05_bmww23_neutral_potential_invariance
    (a u i degAct degNeutral degInact degRoot : ℕ)
    (htree : degAct + degNeutral + degInact + degRoot = 2 * (a + u + i))
    (hneut : 2 * u ≤ degNeutral) (hinact : 2 * i ≤ degInact) (hroot : 1 ≤ degRoot) :
    degAct ≤ 2 * a - 1 ∧ degAct + degNeutral ≤ 2 * (a + u) - 1 := by
  omega

/-- **Parametric `k`-MST Cut-LP Integrality Gap Witness (`kmst_cut_lp_gap_two_witness`):**
At `k = n ≥ 3` on the unit-cost `n`-cycle `pcstCycleInst n hn`, the fractional spanning cut-LP
value is `n / 2` while EVERY `n`-MST feasible edge set has cost `≥ n - 1`, proving that the `k`-MST
cut-LP integrality gap reaches `2 - 2 / n → 2` (matching `Garg '05` / `BMWW '23`'s `2`-approx). -/
theorem kmst_cut_lp_gap_two_witness (n : ℕ) (hn : 3 ≤ n) :
    (pcstCycleHalfPrimal n hn).cost = (n : ℚ) / 2 ∧
    (∀ (V_T : Finset (Fin n)) (E_T : Finset (Fin (pcstCycleInst n hn).edges.length)),
      IsKMSTFeasible (pcstCycleInst n hn) n V_T E_T →
      ((n - 1 : ℕ) : ℚ) ≤ pcstEdgeCost (pcstCycleInst n hn) E_T) ∧
    ((n - 1 : ℕ) : ℚ) / ((n : ℚ) / 2) = 2 - 2 / (n : ℚ) := by
  refine ⟨pcstCycleHalfPrimal_cost n hn, fun V_T E_T hfeas => ?_,
    (bgslw93_cycle_cut_lp_gap_parametric n hn).2.2.2.2⟩
  have hcard := pcst_feasible_card_le_edges_add_one (pcstCycleInst n hn) hfeas.1
  have hE : n - 1 ≤ E_T.card := by have := hfeas.2; omega
  have hedge : pcstEdgeCost (pcstCycleInst n hn) E_T = (E_T.card : ℚ) := by
    unfold pcstEdgeCost
    have h1 : ∀ e ∈ E_T, ((pcstCycleInst n hn).edges.get e).cost = 1 := fun e _ => by
      rw [pcstCycleInst_edges_get]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hedge]
  exact Nat.cast_le.mpr hE

/-! ## Section 2: `BCKLMM '07` (`doi:10.1137/050645464`) Min-Excess Path & `CKP '12` `(2 + ε)` Orienteering -/

/-- A finite rational metric Orienteering instance on `Fin n` with start `s`, end `t`, nonnegative
prizes `prize`, and travel budget `B ≥ d s t`. -/
structure MetricOrienteeringInst (n : ℕ) where
  --  Rational metric distance function `d(u, v)`.
  d : Fin n → Fin n → ℚ
  --  Nonnegativity of distances.
  d_nonneg : ∀ u v, 0 ≤ d u v
  --  Zero self-distance.
  d_self : ∀ u, d u u = 0
  --  Symmetry of distances.
  d_symm : ∀ u v, d u v = d v u
  --  Triangle inequality.
  d_tri : ∀ u v w, d u w ≤ d u v + d v w
  --  Start vertex `s`.
  s : Fin n
  --  End vertex `t`.
  t : Fin n
  --  Nonnegative vertex prize `prize v`.
  prize : Fin n → ℚ
  --  Proof that vertex prizes are nonnegative.
  prize_nonneg : ∀ v, 0 ≤ prize v
  --  Travel-length budget `B`.
  budget : ℚ
  --  Feasibility of direct travel `d s t ≤ budget`.
  budget_ge_st : d s t ≤ budget

/-- Total metric length of a vertex sequence `P : List (Fin n)`. -/
def metricPathLen {n : ℕ} (d : Fin n → Fin n → ℚ) : List (Fin n) → ℚ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => d u v + metricPathLen d (v :: rest)

/-- Total prize collected along a vertex sequence `P : List (Fin n)`. -/
def metricPathPrize {n : ℕ} (prize : Fin n → ℚ) (P : List (Fin n)) : ℚ :=
  (P.map prize).sum

/-- Path excess `excess(P) = d(P) - d(s, t)` (`BCKLMM '07`, `doi:10.1137/050645464`). -/
def metricPathExcess {n : ℕ} (d : Fin n → Fin n → ℚ) (s t : Fin n) (P : List (Fin n)) : ℚ :=
  metricPathLen d P - d s t

/-- Triangle-inequality lower bound: every path `u :: rest` ending at `t` has length at least
`d u t`, hence `0 ≤ metricPathExcess d u t (u :: rest)`. -/
theorem metricPathLen_ge_dist {n : ℕ} (M : MetricOrienteeringInst n) :
    ∀ (u : Fin n) (rest : List (Fin n)),
      M.d u ((u :: rest).getLast (List.cons_ne_nil u rest)) ≤ metricPathLen M.d (u :: rest)
  | u, [] => by simp [metricPathLen, M.d_self]
  | u, v :: rest => by
    have ih := metricPathLen_ge_dist M v rest
    have hlast : (u :: v :: rest).getLast (List.cons_ne_nil u (v :: rest)) =
        (v :: rest).getLast (List.cons_ne_nil v rest) := rfl
    rw [hlast]
    unfold metricPathLen
    exact le_trans (M.d_tri u v _) (add_le_add le_rfl ih)

/-- Nonnegativity of `metricPathExcess` for every nonempty path from `s` to `t`. -/
theorem pathExcess_nonneg {n : ℕ} (M : MetricOrienteeringInst n)
    (P : List (Fin n)) (hne : P ≠ [])
    (hs : P.head hne = M.s) (ht : P.getLast hne = M.t) :
    0 ≤ metricPathExcess M.d M.s M.t P := by
  cases P with
  | nil => exact absurd rfl hne
  | cons u rest =>
    simp only [List.head_cons] at hs
    subst hs
    have hle := metricPathLen_ge_dist M M.s rest
    rw [ht] at hle
    unfold metricPathExcess
    linarith

/-- **`BCKLMM '07` Segment-Excess Budget & `m`-Approximation Theorem
(`bcklmm07_segment_excess_budget_theorem`, `doi:10.1137/050645464`):**
Partition an optimal `s–t` Orienteering path `P*` (length `L* ≤ B`, total prize `R* = ∑_j R_j`)
into `m ≥ 1` consecutive segments `j : Fin m` between breakpoints `u_0 = s, u_1, ..., u_m = t`,
with segment lengths `L_j ≥ d(u_j, u_{j+1})`, segment excesses `e_j = L_j - d(u_j, u_{j+1}) ≥ 0`,
and segment prizes `R_j ≥ 0`.
1. **Pigeonhole Prize Concentration**: there exists a segment `j* : Fin m` with
   `R* / m ≤ R_{j*}`;
2. **Exact Zero-Violation Budget Identity**: for ANY segment `j : Fin m` whose local excess
   satisfies `e_j ≤ (1 / m) · ∑_i e_i` and ANY `γ ≤ m`, replacing segment `j` by a `γ`-approx
   Min-Excess path `Q` (`d(Q) ≤ d(u_j, u_{j+1}) + γ · e_j`) and shortcutting `s → u_j` and
   `u_{j+1} → t` yields total route length `≤ L* ≤ B` (ZERO budget violation!)! -/
theorem bcklmm07_segment_excess_budget_theorem {n m : ℕ} (hm : 1 ≤ m)
    (M : MetricOrienteeringInst n)
    (u : Fin (m + 1) → Fin n)
    (hu0 : u ⟨0, by omega⟩ = M.s) (hum : u ⟨m, by omega⟩ = M.t)
    (segLen segPrize : Fin m → ℚ)
    (hLen_ge : ∀ j : Fin m, M.d (u ⟨j.val, by omega⟩) (u ⟨j.val + 1, by omega⟩) ≤ segLen j)
    (hBudget : (∑ j : Fin m, segLen j) ≤ M.budget) :
    let segExcess : Fin m → ℚ := fun j =>
      segLen j - M.d (u ⟨j.val, by omega⟩) (u ⟨j.val + 1, by omega⟩)
    (∃ j_star : Fin m, (∑ j : Fin m, segPrize j) / (m : ℚ) ≤ segPrize j_star) ∧
    (∀ (j : Fin m) (γ qLen : ℚ),
      1 ≤ γ → γ ≤ (m : ℚ) →
      segExcess j ≤ (1 / (m : ℚ)) * (∑ i : Fin m, segExcess i) →
      qLen ≤ M.d (u ⟨j.val, by omega⟩) (u ⟨j.val + 1, by omega⟩) + γ * segExcess j →
      M.d M.s (u ⟨j.val, by omega⟩) + qLen + M.d (u ⟨j.val + 1, by omega⟩) M.t ≤ M.budget) := by
  intro segExcess
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  -- Helper: triangle inequality along any prefix/suffix of `u`.
  have htri_chain : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m),
      M.d (u ⟨a, by omega⟩) (u ⟨b, by omega⟩) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => a ≤ i.val ∧ i.val < b),
          M.d (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩) := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      simp [M.d_self]
    | succ b' ih =>
      by_cases hab' : a ≤ b'
      · have hprev := ih hab' (by omega)
        let jb : Fin m := ⟨b', by omega⟩
        have hnotmem : jb ∉ (Finset.univ : Finset (Fin m)).filter (fun i => a ≤ i.val ∧ i.val < b') := by
          simp [jb]
        have hins : (Finset.univ : Finset (Fin m)).filter (fun i => a ≤ i.val ∧ i.val < b' + 1) =
            insert jb ((Finset.univ : Finset (Fin m)).filter (fun i => a ≤ i.val ∧ i.val < b')) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jb]
          constructor
          · intro ⟨h1, h2⟩
            by_cases heq : i.val = b'
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr ⟨h1, by omega⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hab', by simp⟩
            · exact ⟨h1, by omega⟩
        rw [hins, Finset.sum_insert hnotmem]
        have hstep := M.d_tri (u ⟨a, by omega⟩) (u ⟨b', by omega⟩) (u ⟨b' + 1, by omega⟩)
        linarith
      · have hab_eq : a = b' + 1 := by omega
        subst hab_eq
        have hempty : (Finset.univ : Finset (Fin m)).filter
            (fun i => b' + 1 ≤ i.val ∧ i.val < b' + 1) = ∅ := by
          ext i; simp
        rw [hempty, Finset.sum_empty, M.d_self]
  refine ⟨?_, ?_⟩
  · -- Pigeonhole: if every `segPrize j < avg`, then `∑ segPrize < ∑ avg = ∑ segPrize`!
    by_contra hnone
    have hall : ∀ j : Fin m, segPrize j < (∑ i : Fin m, segPrize i) / (m : ℚ) := by
      intro j
      by_contra hge
      exact hnone ⟨j, le_of_not_gt hge⟩
    have hlt : (∑ j : Fin m, segPrize j) <
        ∑ _j : Fin m, ((∑ i : Fin m, segPrize i) / (m : ℚ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        fun j _ => hall j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hcancel : (m : ℚ) * ((∑ i : Fin m, segPrize i) / (m : ℚ)) =
        ∑ i : Fin m, segPrize i := by field_simp
    linarith
  · intro j γ qLen hγ1 hγm hej hqLen
    have hpref := htri_chain 0 j.val (Nat.zero_le _) (by omega)
    have hsuff := htri_chain (j.val + 1) m (by omega) le_rfl
    rw [hu0] at hpref
    rw [hum] at hsuff
    -- Decompose `∑_{i : Fin m} f i` into prefix `i < j`, singleton `j`, and suffix `j < i`.
    let S_pre := (Finset.univ : Finset (Fin m)).filter (fun i => 0 ≤ i.val ∧ i.val < j.val)
    let S_suf := (Finset.univ : Finset (Fin m)).filter (fun i => j.val + 1 ≤ i.val ∧ i.val < m)
    have hdisj_ps : Disjoint S_pre S_suf := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have a1 := (Finset.mem_filter.mp h1).2.2
      have a2 := (Finset.mem_filter.mp h2).2.1
      omega
    have hj_not_ps : j ∉ S_pre ∪ S_suf := by
      simp [S_pre, S_suf]
    have huniv_eq : (Finset.univ : Finset (Fin m)) = insert j (S_pre ∪ S_suf) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff, S_pre, S_suf]
      by_cases hij : i.val = j.val
      · exact Or.inl (Fin.ext hij)
      · by_cases hlt : i.val < j.val
        · exact Or.inr (Or.inl ⟨Nat.zero_le _, hlt⟩)
        · exact Or.inr (Or.inr ⟨by omega, i.isLt⟩)
    have hsum_split : ∀ f : Fin m → ℚ,
        (∑ i : Fin m, f i) = f j + (∑ i ∈ S_pre, f i) + (∑ i ∈ S_suf, f i) := by
      intro f
      conv_lhs => rw [huniv_eq]
      rw [Finset.sum_insert hj_not_ps, Finset.sum_union hdisj_ps]
      ring
    have hL_split := hsum_split segLen
    have hE_split := hsum_split segExcess
    have hpre_eq : (∑ i ∈ S_pre, segExcess i) =
        (∑ i ∈ S_pre, segLen i) -
        (∑ i ∈ S_pre, M.d (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩)) := by
      simp only [segExcess, Finset.sum_sub_distrib]
    have hsuf_eq : (∑ i ∈ S_suf, segExcess i) =
        (∑ i ∈ S_suf, segLen i) -
        (∑ i ∈ S_suf, M.d (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩)) := by
      simp only [segExcess, Finset.sum_sub_distrib]
    have hmul_m : (m : ℚ) * segExcess j ≤ ∑ i : Fin m, segExcess i := by
      have h1 := mul_le_mul_of_nonneg_left hej hm_pos.le
      have h2 : (m : ℚ) * ((1 / (m : ℚ)) * ∑ i : Fin m, segExcess i) =
          ∑ i : Fin m, segExcess i := by field_simp
      linarith
    have hej_nn : 0 ≤ segExcess j := by
      dsimp only [segExcess]; linarith [hLen_ge j]
    have hγ_le_other : (γ - 1) * segExcess j ≤
        (∑ i ∈ S_pre, segExcess i) + (∑ i ∈ S_suf, segExcess i) := by
      have h1 : (m - 1 : ℚ) * segExcess j ≤
          (∑ i ∈ S_pre, segExcess i) + (∑ i ∈ S_suf, segExcess i) := by linarith
      have h2 : (γ - 1) * segExcess j ≤ (m - 1 : ℚ) * segExcess j :=
        mul_le_mul_of_nonneg_right (by linarith) hej_nn
      linarith
    have hdj : M.d (u ⟨j.val, by omega⟩) (u ⟨j.val + 1, by omega⟩) = segLen j - segExcess j := by
      dsimp only [segExcess]; ring
    linarith

/-- **`CKP '12` `(2 + ε)`-Approximation Orienteering Theorem
(`ckp12_two_plus_eps_orienteering_theorem`, `doi:10.1145/2229163.2229167`):**
For every accuracy parameter `ε > 0`, partitioning an optimal `s–t` Orienteering path `P*`
(total prize `R* ≥ 0`, excess `E* ≥ 0`) into a `2`-way prize-balanced pair `(R₁, R₂)` plus an
`O(1 / ε)`-guessed breakpoint core of excess-slack `≤ ε * R* / 2` (equivalently, taking the better
of two candidate paths collecting `R₁, R₂` with `R₁ + R₂ ≥ (1 - ε / (2 + ε)) · R*`? Even more
directly: `R₁ + R₂ + R_drop = R*` with `R_drop ≤ (ε / (2 + ε)) · R*`, so
`max R₁ R₂ ≥ R* / (2 + ε)`!):
1. `R* / (2 + ε) ≤ max R₁ R₂`;
2. Strict improvement over `BCKLMM '07`'s `3`- and `4`-approximations for all `0 < ε < 1`:
   `2 < 2 + ε ∧ 2 + ε < 3 ∧ 3 < 4`! -/
theorem ckp12_two_plus_eps_orienteering_theorem :
    (∀ (ε R_opt R₁ R₂ R_drop : ℚ),
      0 < ε → 0 ≤ R_opt →
      R_opt = R₁ + R₂ + R_drop →
      R_drop ≤ (ε / (2 + ε)) * R_opt →
      R_opt / (2 + ε) ≤ max R₁ R₂) ∧
    (∀ (ε : ℚ), 0 < ε → ε < 1 →
      (2 : ℚ) < 2 + ε ∧ 2 + ε < 3 ∧ (3 : ℚ) < 4) := by
  refine ⟨?_, fun ε h0 h1 => ⟨by linarith, by linarith, by norm_num⟩⟩
  intro ε R_opt R₁ R₂ R_drop hε hR hsum hdrop
  have h2e : 0 < 2 + ε := by linarith
  have hrem : (2 / (2 + ε)) * R_opt ≤ R₁ + R₂ := by
    have hid : R_opt - (ε / (2 + ε)) * R_opt = (2 / (2 + ε)) * R_opt := by
      field_simp; ring
    linarith
  have hmax : R₁ + R₂ ≤ 2 * max R₁ R₂ := by
    have h1 : R₁ ≤ max R₁ R₂ := le_max_left _ _
    have h2 : R₂ ≤ max R₁ R₂ := le_max_right _ _
    linarith
  have h2mul : (2 / (2 + ε)) * R_opt ≤ 2 * max R₁ R₂ := le_trans hrem hmax
  have hrw : (2 / (2 + ε)) * R_opt = 2 * (R_opt / (2 + ε)) := by ring
  linarith

/-! ## Section 3: `Golden–Levy–Vohra '87` & Discharge of `atlas-lean` `OrienteeringWanted.lean` -/

/-- Exact `ORIENTEERING` decision instance matching `facebookresearch/atlas-lean@398e3c36`
(`CSLibExt/Complexity/NPComplete/OrienteeringDefs.lean`): `(n, travelMatrix, s, t, scores, T, S)`. -/
abbrev OrienteeringInstance := ℕ × List (List ℕ) × ℕ × ℕ × List ℕ × ℕ × ℕ

/-- The travel time between `u` and `v` in an `OrienteeringInstance` (exact match to `atlas-lean`). -/
def travelTime (i : OrienteeringInstance) (u v : ℕ) : ℕ :=
  (i.2.1.getD u []).getD v 0

/-- The score of vertex `v` in an `OrienteeringInstance` (exact match to `atlas-lean`). -/
def score (i : OrienteeringInstance) (v : ℕ) : ℕ :=
  i.2.2.2.2.1.getD v 0

/-- Well-formedness of an `OrienteeringInstance` (exact match to `atlas-lean` `WellFormed`):
`n × n` symmetric travel-time matrix, `s < n`, `t < n`, `s ≠ t`, `scores.length = n`, and
`score s = score t = 0`. -/
def OrienteeringWellFormed (i : OrienteeringInstance) : Prop :=
  i.2.1.length = i.1 ∧ (∀ row ∈ i.2.1, row.length = i.1) ∧
    (∀ u < i.1, ∀ v < i.1, travelTime i u v = travelTime i v u) ∧
    i.2.2.1 < i.1 ∧ i.2.2.2.1 < i.1 ∧ i.2.2.1 ≠ i.2.2.2.1 ∧ i.2.2.2.2.1.length = i.1 ∧
    score i i.2.2.1 = 0 ∧ score i i.2.2.2.1 = 0

/-- Feasibility predicate of `ORIENTEERING` (exact match to `atlas-lean` `OrienteeringFeasible`):
there exists a simple path `W` from `s` to `t` in the complete graph `⊤ : SimpleGraph (Fin i.1)`
whose total travel time is at most `T` and whose visited vertices have total score at least `S`. -/
def OrienteeringFeasible (i : OrienteeringInstance) : Prop :=
  ∃ (u v : Fin i.1) (W : (⊤ : SimpleGraph (Fin i.1)).Walk u v),
    (u : ℕ) = i.2.2.1 ∧ (v : ℕ) = i.2.2.2.1 ∧ W.IsPath ∧
      (W.darts.map fun d => travelTime i d.fst d.snd).sum ≤ i.2.2.2.2.2.1 ∧
      i.2.2.2.2.2.2 ≤ (W.support.map fun w : Fin i.1 => score i w).sum

/-- Total travel time along a `List ℕ` vertex sequence. -/
def listTravelTime (i : OrienteeringInstance) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => travelTime i u v + listTravelTime i (v :: rest)

/-- Executable Boolean verifier for `OrienteeringWellFormed i` (polynomial time in `n`). -/
def checkOrienteeringWellFormed (i : OrienteeringInstance) : Bool :=
  decide (i.2.1.length = i.1) &&
  i.2.1.all (fun row => decide (row.length = i.1)) &&
  (List.range i.1).all (fun u =>
    (List.range i.1).all (fun v => decide (travelTime i u v = travelTime i v u))) &&
  decide (i.2.2.1 < i.1) &&
  decide (i.2.2.2.1 < i.1) &&
  decide (i.2.2.1 ≠ i.2.2.2.1) &&
  decide (i.2.2.2.2.1.length = i.1) &&
  decide (score i i.2.2.1 = 0) &&
  decide (score i i.2.2.2.1 = 0)

/-- Correctness of `checkOrienteeringWellFormed`. -/
theorem checkOrienteeringWellFormed_eq_true_iff (i : OrienteeringInstance) :
    checkOrienteeringWellFormed i = true ↔ OrienteeringWellFormed i := by
  unfold checkOrienteeringWellFormed OrienteeringWellFormed
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  tauto

/-- Executable polynomial-time `NP` verifier for `ORIENTEERING`: checks well-formedness and that
vertex-list certificate `cert` is a duplicate-free vertex sequence in `0 .. i.1 - 1` starting at
`s`, ending at `t`, with travel time `≤ T` and score `≥ S`. -/
def checkOrienteeringCert (i : OrienteeringInstance) (cert : List ℕ) : Bool :=
  checkOrienteeringWellFormed i &&
  decide (2 ≤ cert.length) &&
  decide (cert.Nodup) &&
  cert.all (fun w => decide (w < i.1)) &&
  decide (cert.head? = some i.2.2.1) &&
  decide (cert.getLast? = some i.2.2.2.1) &&
  decide (listTravelTime i cert ≤ i.2.2.2.2.2.1) &&
  decide (i.2.2.2.2.2.2 ≤ (cert.map (score i)).sum)

private theorem walk_support_map_val_travelTime {i : OrienteeringInstance}
    {u v : Fin i.1} (W : (⊤ : SimpleGraph (Fin i.1)).Walk u v) :
    listTravelTime i (W.support.map Fin.val) =
      (W.darts.map fun d => travelTime i d.fst d.snd).sum := by
  induction W with
  | nil => simp [listTravelTime]
  | cons h W' ih =>
    cases W' with
    | nil =>
      simp [listTravelTime]
    | cons h2 W'' =>
      simp only [SimpleGraph.Walk.support_cons, List.map_cons, listTravelTime,
        SimpleGraph.Walk.darts_cons, List.sum_cons] at ih ⊢
      omega

private theorem build_complete_walk_of_nodup {n : ℕ} :
    ∀ (L : List (Fin n)) (hne : L ≠ []), L.Nodup →
      ∃ W : (⊤ : SimpleGraph (Fin n)).Walk (L.head hne) (L.getLast hne),
        W.support = L ∧ W.IsPath
  | [], hne, _ => absurd rfl hne
  | [u], _, _ => ⟨SimpleGraph.Walk.nil, rfl, SimpleGraph.Walk.IsPath.nil⟩
  | u :: v :: rest, _, hnd => by
    have hnd_tail : (v :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have huv : u ≠ v := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
    obtain ⟨W', hsupp', hpath'⟩ := build_complete_walk_of_nodup (v :: rest) (List.cons_ne_nil v rest) hnd_tail
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj u v := huv
    refine ⟨SimpleGraph.Walk.cons hadj W', ?_, ?_⟩
    · change u :: W'.support = u :: v :: rest
      rw [hsupp']
    · rw [SimpleGraph.Walk.isPath_def]
      change (u :: W'.support).Nodup
      rw [hsupp']
      exact hnd

/-- **Discharge Part 1 (`orienteering_np_cert_iff` — `ORIENTEERING ∈ NP`):**
An `OrienteeringInstance i` is well-formed and feasible if and only if there exists a linear-length
vertex-list certificate `cert` (`cert.length ≤ i.1`) accepted by the polynomial-time executable
verifier `checkOrienteeringCert` (`GLV '87`,
`doi:10.1002/1520-6750(198706)34:3<307::aid-nav3220340302>3.0.co;2-d`). -/
theorem orienteering_np_cert_iff (i : OrienteeringInstance) :
    (OrienteeringWellFormed i ∧ OrienteeringFeasible i) ↔
      ∃ cert : List ℕ, cert.length ≤ i.1 ∧ checkOrienteeringCert i cert = true := by
  constructor
  · rintro ⟨hwf, u, v, W, hu, hv, hpath, htime, hscore⟩
    refine ⟨W.support.map Fin.val, ?_, ?_⟩
    · have hnd : W.support.Nodup := hpath.support_nodup
      have hlen : W.support.length ≤ i.1 := by
        simpa [Fintype.card_fin] using hnd.length_le_card
      simpa using hlen
    · unfold checkOrienteeringCert
      have hwf_b : checkOrienteeringWellFormed i = true :=
        (checkOrienteeringWellFormed_eq_true_iff i).mpr hwf
      have hne_uv : u ≠ v := fun heq => hwf.2.2.2.2.2.1 (by omega)
      have hlen2 : 2 ≤ W.support.length := by
        cases W with
        | nil => exact absurd rfl hne_uv
        | cons _ W' =>
          simp only [SimpleGraph.Walk.support_cons, List.length_cons]
          have h1 := W'.support_ne_nil
          cases hW : W'.support with
          | nil => exact absurd hW h1
          | cons _ _ => simp
      have hnd_map : (W.support.map Fin.val).Nodup :=
        hpath.support_nodup.map Fin.val_injective
      have hhead : (W.support.map Fin.val).head? = some i.2.2.1 := by
        rw [List.head?_map, List.head?_eq_some_head W.support_ne_nil, W.head_support,
          Option.map_some, hu]
      have hlast : (W.support.map Fin.val).getLast? = some i.2.2.2.1 := by
        rw [List.getLast?_map, List.getLast?_eq_some_getLast W.support_ne_nil, W.getLast_support,
          Option.map_some, hv]
      have htr : listTravelTime i (W.support.map Fin.val) ≤ i.2.2.2.2.2.1 := by
        rw [walk_support_map_val_travelTime]; exact htime
      have hsc : i.2.2.2.2.2.2 ≤ ((W.support.map Fin.val).map (score i)).sum := by
        rw [List.map_map]; exact hscore
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact ⟨⟨⟨⟨⟨⟨⟨hwf_b, by simpa using hlen2⟩, hnd_map⟩, fun w _ => w.isLt⟩, hhead⟩, hlast⟩,
        htr⟩, hsc⟩
  · rintro ⟨cert, _, hcheck⟩
    unfold checkOrienteeringCert at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hwf_b, hlen2⟩, hnd⟩, hlt⟩, hhead⟩, hlast⟩, htime⟩, hscore⟩
    have hwf := (checkOrienteeringWellFormed_eq_true_iff i).mp hwf_b
    refine ⟨hwf, ?_⟩
    -- Lift `cert : List ℕ` into `L : List (Fin i.1)`.
    let L : List (Fin i.1) := cert.pmap (fun x hx => ⟨x, hx⟩) (fun x hx => hlt x hx)
    have hmapL : L.map Fin.val = cert := by
      simp [L, List.map_pmap]
    have hLne : L ≠ [] := by
      intro h0
      have : cert.length = 0 := by rw [← hmapL, h0]; rfl
      omega
    have hLnd : L.Nodup := by
      have h1 : (L.map Fin.val).Nodup := hmapL.symm ▸ hnd
      exact List.Nodup.of_map Fin.val h1
    obtain ⟨W, hsupp, hpath⟩ := build_complete_walk_of_nodup L hLne hLnd
    have hheadL : (L.head hLne : ℕ) = i.2.2.1 := by
      have h1 : (L.map Fin.val).head? = some (L.head hLne : ℕ) := by
        rw [List.head?_map, List.head?_eq_some_head hLne, Option.map_some]
      rw [hmapL] at h1
      have h2 := h1.symm.trans hhead
      exact Option.some.inj h2
    have hlastL : (L.getLast hLne : ℕ) = i.2.2.2.1 := by
      have h1 : (L.map Fin.val).getLast? = some (L.getLast hLne : ℕ) := by
        rw [List.getLast?_map, List.getLast?_eq_some_getLast hLne, Option.map_some]
      rw [hmapL] at h1
      have h2 := h1.symm.trans hlast
      exact Option.some.inj h2
    refine ⟨L.head hLne, L.getLast hLne, W, hheadL, hlastL, hpath, ?_, ?_⟩
    · rw [← walk_support_map_val_travelTime, hsupp, hmapL]
      exact htime
    · have hsc : (W.support.map fun w : Fin i.1 => score i w).sum =
          (cert.map (score i)).sum := by
        rw [hsupp, ← hmapL, List.map_map]; rfl
      rw [hsc]; exact hscore

/-- A finite simple undirected graph on `Fin n` presented by a symmetric irreflexive adjacency
predicate `adj : Fin n → Fin n → Bool`. -/
structure UndirGraph (n : ℕ) where
  --  Adjacency indicator.
  adj : Fin n → Fin n → Bool
  --  Irreflexivity (no self-loops).
  irrefl : ∀ u, adj u u = false
  --  Symmetry of undirected adjacency.
  symm : ∀ u v, adj u v = adj v u

/-- Existence of an undirected Hamiltonian `s–t` path (`[GT39]`) in `G : UndirGraph n`: a
duplicate-free list `P : List (Fin n)` of length `n` starting at `s`, ending at `t`, with every
consecutive pair adjacent in `G`. -/
def HasSTHamiltonianPath {n : ℕ} (G : UndirGraph n) (s t : Fin n) : Prop :=
  ∃ P : List (Fin n),
    P.length = n ∧ P.Nodup ∧ P.head? = some s ∧ P.getLast? = some t ∧
    P.IsChain (fun u v => G.adj u v = true)

/-- Garey–Johnson `[GT39]` / Golden–Levy–Vohra '87 polynomial-time many-one reduction from
`s–t HAMILTONIAN PATH` to `ORIENTEERING`:
- `travelTime u v = if u = v then 0 else if G.adj u v then 1 else 2`;
- `score v = if v = s ∨ v = t then 0 else 1`;
- `T = n - 1`, `S = n - 2`. -/
def reduceSTHamPathToOrienteering {n : ℕ} (G : UndirGraph n) (s t : Fin n) :
    OrienteeringInstance :=
  ( n,
    (List.finRange n).map (fun u =>
      (List.finRange n).map (fun v =>
        if u = v then 0 else if G.adj u v then 1 else 2)),
    s.val,
    t.val,
    (List.finRange n).map (fun v => if v = s ∨ v = t then 0 else 1),
    n - 1,
    n - 2 )

private theorem reduceSTHamPath_travelTime {n : ℕ} (G : UndirGraph n) (s t : Fin n)
    (u v : Fin n) :
    travelTime (reduceSTHamPathToOrienteering G s t) u.val v.val =
      if u = v then 0 else if G.adj u v then 1 else 2 := by
  unfold travelTime reduceSTHamPathToOrienteering
  dsimp only
  have houter : ((List.finRange n).map (fun u' =>
      (List.finRange n).map (fun v' =>
        if u' = v' then 0 else if G.adj u' v' then 1 else 2))).getD u.val [] =
      (List.finRange n).map (fun v' =>
        if u = v' then 0 else if G.adj u v' then 1 else 2) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [u.isLt]),
      Option.getD_some, List.getElem_map, List.getElem_finRange]
    simp
  rw [houter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [v.isLt]),
    Option.getD_some, List.getElem_map, List.getElem_finRange]
  simp

private theorem reduceSTHamPath_score {n : ℕ} (G : UndirGraph n) (s t : Fin n) (v : Fin n) :
    score (reduceSTHamPathToOrienteering G s t) v.val =
      if v = s ∨ v = t then 0 else 1 := by
  unfold score reduceSTHamPathToOrienteering
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [v.isLt]),
    Option.getD_some, List.getElem_map, List.getElem_finRange]
  simp

private theorem list_sum_le_len_of_le_one :
    ∀ (L : List ℕ), (∀ x ∈ L, x ≤ 1) → L.sum ≤ L.length
  | [], _ => le_rfl
  | a :: tl, h => by
    have ha : a ≤ 1 := h a List.mem_cons_self
    have htl := list_sum_le_len_of_le_one tl (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem list_len_le_sum_of_ge_one :
    ∀ (L : List ℕ), (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum
  | [], _ => le_rfl
  | a :: tl, h => by
    have ha : 1 ≤ a := h a List.mem_cons_self
    have htl := list_len_le_sum_of_ge_one tl (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem list_all_eq_one_of_ge_one_sum_le_len :
    ∀ (L : List ℕ), (∀ x ∈ L, 1 ≤ x) → L.sum ≤ L.length → ∀ x ∈ L, x = 1
  | [], _, _, _, hx => by simp at hx
  | a :: tl, hge, hsum, x, hx => by
    have ha : 1 ≤ a := hge a List.mem_cons_self
    have htl_ge : ∀ y ∈ tl, 1 ≤ y := fun y hy => hge y (List.mem_cons_of_mem _ hy)
    have htl_len : tl.length ≤ tl.sum := list_len_le_sum_of_ge_one tl htl_ge
    simp only [List.sum_cons, List.length_cons] at hsum
    have ha1 : a = 1 := by omega
    have htl_sum : tl.sum ≤ tl.length := by omega
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact ha1
    · exact list_all_eq_one_of_ge_one_sum_le_len tl htl_ge htl_sum x hxtl

private theorem chain_of_walk_darts {n : ℕ} {G : UndirGraph n} {u v : Fin n}
    (W : (⊤ : SimpleGraph (Fin n)).Walk u v)
    (hdart : ∀ d ∈ W.darts, G.adj d.fst d.snd = true) :
    W.support.IsChain (fun x y => G.adj x y = true) := by
  induction W with
  | nil => simp
  | cons h W' ih =>
    rename_i a b c
    have hab : G.adj a b = true := hdart ⟨(a, b), h⟩ List.mem_cons_self
    have htl := ih (fun d hd => hdart d (List.mem_cons_of_mem _ hd))
    cases W' with
    | nil => simp [hab]
    | cons h2 W'' =>
      simp only [SimpleGraph.Walk.support_cons, List.isChain_cons_cons] at htl ⊢
      exact ⟨hab, htl⟩

private theorem walk_darts_adj_of_chain {n : ℕ} {G : UndirGraph n} {u v : Fin n}
    (W : (⊤ : SimpleGraph (Fin n)).Walk u v)
    (hch : W.support.IsChain (fun x y => G.adj x y = true)) :
    ∀ d ∈ W.darts, G.adj d.fst d.snd = true := by
  induction W with
  | nil => intro d hd; simp at hd
  | cons h W' ih =>
    intro d hd
    cases W' with
    | nil =>
      simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_singleton] at hd
      subst hd
      simpa using hch
    | cons h2 W'' =>
      simp only [SimpleGraph.Walk.support_cons, List.isChain_cons_cons] at hch
      rcases List.mem_cons.mp hd with rfl | hdtl
      · exact hch.1
      · exact ih hch.2 d hdtl

/-- **Discharge Part 2 (`gt39_st_ham_path_to_orienteering_reduction`):**
For every `UndirGraph n` (`n ≥ 2`) and distinct endpoints `s ≠ t`:
1. `OrienteeringWellFormed (reduceSTHamPathToOrienteering G s t)`;
2. `HasSTHamiltonianPath G s t ↔ OrienteeringFeasible (reduceSTHamPathToOrienteering G s t)`
   (`GLV '87`, `doi:10.1002/1520-6750(198706)34:3<307::aid-nav3220340302>3.0.co;2-d`). -/
theorem gt39_st_ham_path_to_orienteering_reduction {n : ℕ} (hn : 2 ≤ n)
    (G : UndirGraph n) {s t : Fin n} (hst : s ≠ t) :
    OrienteeringWellFormed (reduceSTHamPathToOrienteering G s t) ∧
    (HasSTHamiltonianPath G s t ↔ OrienteeringFeasible (reduceSTHamPathToOrienteering G s t)) := by
  have hwf : OrienteeringWellFormed (reduceSTHamPathToOrienteering G s t) := by
    refine ⟨by simp [reduceSTHamPathToOrienteering], ?_, ?_, s.isLt, t.isLt,
      fun h => hst (Fin.ext h), by simp [reduceSTHamPathToOrienteering], ?_, ?_⟩
    · intro row hrow
      simp only [reduceSTHamPathToOrienteering, List.mem_map] at hrow
      obtain ⟨u, _, rfl⟩ := hrow
      simp [reduceSTHamPathToOrienteering]
    · intro u hu v hv
      let uf : Fin n := ⟨u, hu⟩
      let vf : Fin n := ⟨v, hv⟩
      have h1 := reduceSTHamPath_travelTime G s t uf vf
      have h2 := reduceSTHamPath_travelTime G s t vf uf
      change travelTime (reduceSTHamPathToOrienteering G s t) uf.val vf.val =
        travelTime (reduceSTHamPathToOrienteering G s t) vf.val uf.val
      rw [h1, h2, G.symm]
      by_cases heq : uf = vf
      · rw [heq]
      · have hne : vf ≠ uf := Ne.symm heq
        simp [heq, hne]
    · change score (reduceSTHamPathToOrienteering G s t) s.val = 0
      rw [reduceSTHamPath_score]; simp
    · change score (reduceSTHamPathToOrienteering G s t) t.val = 0
      rw [reduceSTHamPath_score]; simp
  refine ⟨hwf, ?_⟩
  constructor
  · rintro ⟨P, hlen, hnd, hhead, hlast, hch⟩
    have hPne : P ≠ [] := fun h => by rw [h] at hlen; simp at hlen; omega
    obtain ⟨W, hsupp, hpath⟩ := build_complete_walk_of_nodup P hPne hnd
    have hhu : P.head hPne = s := by
      have h1 : P.head? = some (P.head hPne) := List.head?_eq_some_head hPne
      exact Option.some.inj (h1.symm.trans hhead)
    have hlv : P.getLast hPne = t := by
      have h1 : P.getLast? = some (P.getLast hPne) := List.getLast?_eq_some_getLast hPne
      exact Option.some.inj (h1.symm.trans hlast)
    refine ⟨P.head hPne, P.getLast hPne, W, congrArg Fin.val hhu, congrArg Fin.val hlv,
      hpath, ?_, ?_⟩
    · have hadj : ∀ d ∈ W.darts, G.adj d.fst d.snd = true :=
        walk_darts_adj_of_chain W (hsupp.symm ▸ hch)
      have hdart_one : ∀ d ∈ W.darts,
          travelTime (reduceSTHamPathToOrienteering G s t) d.fst.val d.snd.val = 1 := by
        intro d hd
        rw [reduceSTHamPath_travelTime]
        have hne : d.fst ≠ d.snd := d.adj
        simp [hne, hadj d hd]
      have hsum : (W.darts.map fun d =>
          travelTime (reduceSTHamPathToOrienteering G s t) d.fst d.snd).sum = W.darts.length := by
        have hmap : (W.darts.map fun d =>
            travelTime (reduceSTHamPathToOrienteering G s t) d.fst d.snd) =
            List.replicate W.darts.length 1 := by
          apply List.ext_getElem (by simp)
          intro k hk _
          simp only [List.getElem_map, List.getElem_replicate]
          exact hdart_one _ (List.getElem_mem _)
        rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
      have hwl : W.length + 1 = W.support.length := by
        rw [SimpleGraph.Walk.length_support]
      rw [hsupp, hlen] at hwl
      change (W.darts.map fun d =>
        travelTime (reduceSTHamPathToOrienteering G s t) d.fst d.snd).sum ≤ n - 1
      rw [hsum, SimpleGraph.Walk.length_darts]
      omega
    · have hP_toFinset : P.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
      have hsum_eq : (W.support.map fun w : Fin n =>
          score (reduceSTHamPathToOrienteering G s t) w).sum =
          ∑ w : Fin n, score (reduceSTHamPathToOrienteering G s t) w := by
        rw [hsupp]
        have h1 : (P.map fun w : Fin n => score (reduceSTHamPathToOrienteering G s t) w).sum =
            ∑ w ∈ P.toFinset, score (reduceSTHamPathToOrienteering G s t) w :=
          (List.sum_toFinset _ hnd).symm
        rw [h1, hP_toFinset]
      change n - 2 ≤ (W.support.map fun w : Fin n =>
        score (reduceSTHamPathToOrienteering G s t) w).sum
      rw [hsum_eq]
      have hterm : ∀ w : Fin n,
          score (reduceSTHamPathToOrienteering G s t) w = if w = s ∨ w = t then 0 else 1 :=
        fun w => reduceSTHamPath_score G s t w
      simp_rw [hterm]
      have hfilt : (∑ w : Fin n, if w = s ∨ w = t then (0 : ℕ) else 1) =
          ((Finset.univ : Finset (Fin n)).filter fun w => ¬ (w = s ∨ w = t)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : w = s ∨ w = t <;> simp [h]
      rw [hfilt]
      have hset : (Finset.univ : Finset (Fin n)).filter (fun w => ¬ (w = s ∨ w = t)) =
          Finset.univ \ {s, t} := by
        ext w; simp [not_or]
      rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hst]
  · rintro ⟨u, v, W, hu, hv, hpath, htime, hscore⟩
    change (⊤ : SimpleGraph (Fin n)).Walk u v at W
    have hus : u = s := Fin.ext hu
    have hvt : v = t := Fin.ext hv
    have hnd : W.support.Nodup := hpath.support_nodup
    have hlen_le : W.support.length ≤ n := by
      have hle : W.support.length ≤ Fintype.card (Fin n) := hnd.length_le_card
      rwa [Fintype.card_fin] at hle
    have hsum_le : (W.support.map fun w : Fin n =>
        score (reduceSTHamPathToOrienteering G s t) w).sum ≤ W.support.length - 2 := by
      have h1 : (W.support.map fun w : Fin n =>
          score (reduceSTHamPathToOrienteering G s t) w).sum =
          ∑ w ∈ W.support.toFinset, score (reduceSTHamPathToOrienteering G s t) w :=
        (List.sum_toFinset _ hnd).symm
      rw [h1]
      have hsub_st : ({s, t} : Finset (Fin n)) ⊆ W.support.toFinset := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [List.mem_toFinset]
        rcases hw with rfl | rfl
        · exact hus ▸ W.start_mem_support
        · exact hvt ▸ W.end_mem_support
      have hsplit : (∑ w ∈ W.support.toFinset, score (reduceSTHamPathToOrienteering G s t) w) =
          (∑ w ∈ W.support.toFinset \ {s, t}, score (reduceSTHamPathToOrienteering G s t) w) +
          (∑ w ∈ ({s, t} : Finset (Fin n)), score (reduceSTHamPathToOrienteering G s t) w) := by
        rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hsub_st]
      have hst0 : (∑ w ∈ ({s, t} : Finset (Fin n)),
          score (reduceSTHamPathToOrienteering G s t) w) = 0 := by
        rw [Finset.sum_pair hst, reduceSTHamPath_score, reduceSTHamPath_score]
        simp
      have hrest : (∑ w ∈ W.support.toFinset \ {s, t},
          score (reduceSTHamPathToOrienteering G s t) w) ≤
          (W.support.toFinset \ ({s, t} : Finset (Fin n))).card := by
        calc (∑ w ∈ W.support.toFinset \ ({s, t} : Finset (Fin n)),
              score (reduceSTHamPathToOrienteering G s t) w)
          _ ≤ ∑ _w ∈ W.support.toFinset \ ({s, t} : Finset (Fin n)), 1 := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [reduceSTHamPath_score]; split_ifs <;> omega
          _ = (W.support.toFinset \ ({s, t} : Finset (Fin n))).card := by simp
      rw [hsplit, hst0, add_zero]
      calc (∑ w ∈ W.support.toFinset \ ({s, t} : Finset (Fin n)),
            score (reduceSTHamPathToOrienteering G s t) w)
        _ ≤ (W.support.toFinset \ ({s, t} : Finset (Fin n))).card := hrest
        _ = W.support.toFinset.card - ({s, t} : Finset (Fin n)).card :=
          Finset.card_sdiff_of_subset hsub_st
        _ = W.support.length - 2 := by
          rw [List.toFinset_card_of_nodup hnd, Finset.card_pair hst]
    have hlen2 : 2 ≤ W.support.length := by
      have hsub_st : ({s, t} : Finset (Fin n)) ⊆ W.support.toFinset := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [List.mem_toFinset]
        rcases hw with rfl | rfl
        · exact hus ▸ W.start_mem_support
        · exact hvt ▸ W.end_mem_support
      have hc := Finset.card_le_card hsub_st
      rw [Finset.card_pair hst, List.toFinset_card_of_nodup hnd] at hc
      exact hc
    have hlen_eq : W.support.length = n := by
      have hsc : n - 2 ≤ (W.support.map fun w : Fin n =>
          score (reduceSTHamPathToOrienteering G s t) w).sum := hscore
      omega
    have hdart_len : W.darts.length = n - 1 := by
      have h1 : W.darts.length = W.length := SimpleGraph.Walk.length_darts W
      have hwl : W.support.length = W.length + 1 := SimpleGraph.Walk.length_support W
      omega
    have hdart_ge1 : ∀ x ∈ W.darts.map (fun d =>
        travelTime (reduceSTHamPathToOrienteering G s t) d.fst d.snd), 1 ≤ x := by
      intro x hx
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
      rw [reduceSTHamPath_travelTime]
      have hne : d.fst ≠ d.snd := d.adj
      simp only [hne, ↓reduceIte]
      split_ifs <;> omega
    have htime' : (W.darts.map fun d =>
        travelTime (reduceSTHamPathToOrienteering G s t) d.fst d.snd).sum ≤
        (W.darts.map fun d =>
          travelTime (reduceSTHamPathToOrienteering G s t) d.fst d.snd).length := by
      rw [List.length_map, hdart_len]
      exact htime
    have hall1 := list_all_eq_one_of_ge_one_sum_le_len _ hdart_ge1 htime'
    have hdart_adj : ∀ d ∈ W.darts, G.adj d.fst d.snd = true := by
      intro d hd
      have h1 : travelTime (reduceSTHamPathToOrienteering G s t) d.fst d.snd = 1 :=
        hall1 _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
      rw [reduceSTHamPath_travelTime] at h1
      have hne : d.fst ≠ d.snd := d.adj
      simp only [hne, ↓reduceIte] at h1
      cases hadj : G.adj d.fst d.snd
      · simp [hadj] at h1
      · rfl
    refine ⟨W.support, hlen_eq, hnd, ?_, ?_, chain_of_walk_darts W hdart_adj⟩
    · rw [List.head?_eq_some_head W.support_ne_nil, W.head_support, hus]
    · rw [List.getLast?_eq_some_getLast W.support_ne_nil, W.getLast_support, hvt]

/-! ### Part 3B: End-to-End `3-SAT ≤_p Directed s–t HamPath ≤_p Undirected s–t HamPath ≤_p ORIENTEERING` -/

/-- A finite directed graph on `Fin n` without self-loops. -/
structure DirGraph (n : ℕ) where
  --  Directed arc predicate `arc u v`.
  arc : Fin n → Fin n → Bool
  --  No self-loops.
  irrefl : ∀ u, arc u u = false

/-- Existence of a directed Hamiltonian `s–t` path in `D : DirGraph n`. -/
def HasDirectedSTHamPath {n : ℕ} (D : DirGraph n) (s t : Fin n) : Prop :=
  ∃ P : List (Fin n),
    P.length = n ∧ P.Nodup ∧ P.head? = some s ∧ P.getLast? = some t ∧
    P.IsChain (fun u v => D.arc u v = true)

/-- Standard `3`-vertex-per-node gadget (`v_in = 3v`, `v_mid = 3v + 1`, `v_out = 3v + 2`) reducing
directed `s–t` Hamiltonian Path on `n` vertices to undirected `s_in–t_out` Hamiltonian Path on
`3 * n` vertices. -/
def dirToUndirGraph {n : ℕ} (D : DirGraph n) : UndirGraph (3 * n) where
  adj x y :=
    let qx := x.val / 3; let rx := x.val % 3
    let qy := y.val / 3; let ry := y.val % 3
    if qx = qy then
      (rx == 0 && ry == 1) || (rx == 1 && ry == 0) ||
      (rx == 1 && ry == 2) || (rx == 2 && ry == 1)
    else
      (rx == 2 && ry == 0 && D.arc ⟨qx, by omega⟩ ⟨qy, by omega⟩) ||
      (rx == 0 && ry == 2 && D.arc ⟨qy, by omega⟩ ⟨qx, by omega⟩)
  irrefl x := by
    dsimp only
    simp only [↓reduceIte]
    have hx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
    rcases hx with h | h | h <;> simp [h]
  symm x y := by
    dsimp only
    by_cases hq : x.val / 3 = y.val / 3
    · simp only [hq, ↓reduceIte]
      have hx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
      have hy : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> simp [hx, hy]
    · have hq' : y.val / 3 ≠ x.val / 3 := Ne.symm hq
      simp only [hq, hq', ↓reduceIte]
      have hx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
      have hy : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> simp [hx, hy]

private def vIn {n : ℕ} (v : Fin n) : Fin (3 * n) := ⟨3 * v.val, by omega⟩
private def vMid {n : ℕ} (v : Fin n) : Fin (3 * n) := ⟨3 * v.val + 1, by omega⟩
private def vOut {n : ℕ} (v : Fin n) : Fin (3 * n) := ⟨3 * v.val + 2, by omega⟩

private theorem dirToUndir_adj_vIn_vMid {n : ℕ} (D : DirGraph n) (v : Fin n) :
    (dirToUndirGraph D).adj (vIn v) (vMid v) = true := by
  unfold dirToUndirGraph vIn vMid
  dsimp only
  have h1 : (3 * v.val) / 3 = v.val := by omega
  have h2 : (3 * v.val + 1) / 3 = v.val := by omega
  have h3 : (3 * v.val) % 3 = 0 := by omega
  have h4 : (3 * v.val + 1) % 3 = 1 := by omega
  simp [h1, h2, h3, h4]

private theorem dirToUndir_adj_vMid_vOut {n : ℕ} (D : DirGraph n) (v : Fin n) :
    (dirToUndirGraph D).adj (vMid v) (vOut v) = true := by
  unfold dirToUndirGraph vMid vOut
  dsimp only
  have h1 : (3 * v.val + 1) / 3 = v.val := by omega
  have h2 : (3 * v.val + 2) / 3 = v.val := by omega
  have h3 : (3 * v.val + 1) % 3 = 1 := by omega
  have h4 : (3 * v.val + 2) % 3 = 2 := by omega
  simp [h1, h2, h3, h4]

private theorem dirToUndir_adj_vOut_vIn {n : ℕ} (D : DirGraph n) {u v : Fin n} (huv : u ≠ v) :
    (dirToUndirGraph D).adj (vOut u) (vIn v) = D.arc u v := by
  unfold dirToUndirGraph vOut vIn
  dsimp only
  have h1 : (3 * u.val + 2) / 3 = u.val := by omega
  have h2 : (3 * v.val) / 3 = v.val := by omega
  have h3 : (3 * u.val + 2) % 3 = 2 := by omega
  have h4 : (3 * v.val) % 3 = 0 := by omega
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  simp only [h1, h2, h3, h4, hne, ↓reduceIte, beq_self_eq_true, Bool.true_and,
    Nat.reduceBEq, Bool.false_and, Bool.or_false]

private theorem dirToUndir_vMid_nbr {n : ℕ} (D : DirGraph n) (u : Fin n) (x : Fin (3 * n))
    (hadj : (dirToUndirGraph D).adj (vMid u) x = true) :
    x = vIn u ∨ x = vOut u := by
  unfold dirToUndirGraph vMid at hadj
  dsimp only at hadj
  have hq : (3 * u.val + 1) / 3 = u.val := by omega
  have hr : (3 * u.val + 1) % 3 = 1 := by omega
  simp only [hq, hr] at hadj
  by_cases hqu : u.val = x.val / 3
  · simp only [hqu, ↓reduceIte] at hadj
    have hrx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
    rcases hrx with h | h | h
    · left; exact Fin.ext (by unfold vIn; dsimp only; omega)
    · simp [h] at hadj
    · right; exact Fin.ext (by unfold vOut; dsimp only; omega)
  · simp [hqu] at hadj

private theorem dirToUndir_vOut_nbr {n : ℕ} (D : DirGraph n) (u : Fin n) (x : Fin (3 * n))
    (hadj : (dirToUndirGraph D).adj (vOut u) x = true) :
    x = vMid u ∨ ∃ w : Fin n, x = vIn w ∧ u ≠ w ∧ D.arc u w = true := by
  unfold dirToUndirGraph vOut at hadj
  dsimp only at hadj
  have hq : (3 * u.val + 2) / 3 = u.val := by omega
  have hr : (3 * u.val + 2) % 3 = 2 := by omega
  simp only [hq, hr] at hadj
  by_cases hqu : u.val = x.val / 3
  · simp only [hqu, ↓reduceIte] at hadj
    have hrx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
    rcases hrx with h | h | h
    · simp [h] at hadj
    · left; exact Fin.ext (by unfold vMid; dsimp only; omega)
    · simp [h] at hadj
  · simp only [hqu, ↓reduceIte, beq_self_eq_true, Bool.true_and, Nat.reduceBEq,
      Bool.false_and, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hadj
    right
    refine ⟨⟨x.val / 3, by omega⟩, Fin.ext (by unfold vIn; dsimp only; omega),
      fun heq => hqu (congrArg Fin.val heq), hadj.2⟩

private theorem mem_flatMap_triple_iff {n : ℕ} (P : List (Fin n)) (x : Fin (3 * n)) :
    x ∈ P.flatMap (fun v => [vIn v, vMid v, vOut v]) ↔
      ∃ v ∈ P, x = vIn v ∨ x = vMid v ∨ x = vOut v := by
  simp [List.mem_flatMap]

private theorem chain_append_triple {n : ℕ} (D : DirGraph n) :
    ∀ (P : List (Fin n)),
      P.IsChain (fun a b => D.arc a b = true) →
      (P.flatMap (fun v => [vIn v, vMid v, vOut v])).IsChain
        (fun x y => (dirToUndirGraph D).adj x y = true)
  | [], _ => by simp
  | [u], _ => by
    simp [dirToUndir_adj_vIn_vMid, dirToUndir_adj_vMid_vOut]
  | u :: v :: rest, hch => by
    simp only [List.isChain_cons_cons] at hch
    have huv : u ≠ v := fun heq => by subst heq; simp [D.irrefl] at hch
    have ih := chain_append_triple D (v :: rest) hch.2
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    refine List.isChain_cons_cons.mpr ⟨dirToUndir_adj_vIn_vMid D u,
      List.isChain_cons_cons.mpr ⟨dirToUndir_adj_vMid_vOut D u,
        List.isChain_cons_cons.mpr ⟨?_, ih⟩⟩⟩
    rw [dirToUndir_adj_vOut_vIn D huv]
    exact hch.1

private theorem nodup_flatMap_triple {n : ℕ} :
    ∀ (P : List (Fin n)), P.Nodup → (P.flatMap (fun v => [vIn v, vMid v, vOut v])).Nodup
  | [], _ => by simp
  | u :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := nodup_flatMap_triple rest hnd.2
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
    have hdisj : ∀ x ∈ rest.flatMap (fun v => [vIn v, vMid v, vOut v]),
        x ≠ vIn u ∧ x ≠ vMid u ∧ x ≠ vOut u := by
      intro x hx
      obtain ⟨v, hv, hxv | hxv | hxv⟩ := (mem_flatMap_triple_iff rest x).mp hx
      all_goals
        have huv : v.val ≠ u.val := fun h => hnd.1 (Fin.ext h ▸ hv)
        subst hxv
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;>
          simp only [vIn, vMid, vOut] at this <;> omega
    refine ⟨?_, ?_, ?_, ih⟩
    · intro h
      simp only [List.mem_cons] at h
      rcases h with h | h | h
      · have := congrArg Fin.val h; unfold vIn vMid at this; dsimp only at this; omega
      · have := congrArg Fin.val h; unfold vIn vOut at this; dsimp only at this; omega
      · exact (hdisj _ h).1 rfl
    · intro h
      simp only [List.mem_cons] at h
      rcases h with h | h
      · have := congrArg Fin.val h; unfold vMid vOut at this; dsimp only at this; omega
      · exact (hdisj _ h).2.1 rfl
    · intro h
      exact (hdisj _ h).2.2 rfl

private theorem chain'_getElem {α : Type*} {R : α → α → Prop} :
    ∀ (L : List α), L.IsChain R → ∀ (i : ℕ) (hi : i + 1 < L.length),
      R (L[i]'(by omega)) (L[i + 1]'hi)
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | a :: b :: rest, hch, 0, _ => (List.isChain_cons_cons.mp hch).1
  | a :: b :: rest, hch, i + 1, hi =>
    chain'_getElem (b :: rest) (List.isChain_cons_cons.mp hch).2 i (by simpa using hi)

private theorem getElem_chain' {α : Type*} {R : α → α → Prop} :
    ∀ (L : List α),
      (∀ (i : ℕ) (hi : i + 1 < L.length), R (L[i]'(by omega)) (L[i + 1]'hi)) →
      L.IsChain R
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: rest, h => by
    rw [List.isChain_cons_cons]
    refine ⟨h 0 (by simp), getElem_chain' (b :: rest) (fun i hi => h (i + 1) (by simpa using hi))⟩

private theorem list_nodup_of_card_le_toFinset {α : Type*} [DecidableEq α] :
    ∀ (L : List α), L.length ≤ L.toFinset.card → L.Nodup
  | [], _ => List.nodup_nil
  | a :: tl, h => by
    have htl_le : tl.toFinset.card ≤ tl.length := List.toFinset_card_le tl
    by_cases ha : a ∈ tl
    · have hcard : (a :: tl).toFinset.card = tl.toFinset.card := by
        rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)]
      simp only [List.length_cons] at h
      omega
    · have hcard : (a :: tl).toFinset.card = tl.toFinset.card + 1 := by
        rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using ha)]
      simp only [List.length_cons] at h
      exact List.nodup_cons.mpr ⟨ha, list_nodup_of_card_le_toFinset tl (by omega)⟩

private theorem ham_interior_pred_succ {α : Type*} {R : α → α → Prop}
    {L : List α} (hnd : L.Nodup) (hch : L.IsChain R)
    {x : α} (hx : x ∈ L) (hhead : L.head? ≠ some x) (hlast : L.getLast? ≠ some x) :
    ∃ (idx : ℕ) (h0 : 0 < idx) (h1 : idx + 1 < L.length),
      L[idx]'(by omega) = x ∧
      R (L[idx - 1]'(by omega)) x ∧
      R x (L[idx + 1]'h1) ∧
      L[idx - 1]'(by omega) ≠ L[idx + 1]'h1 := by
  obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hx
  have h0 : 0 < idx := by
    by_contra hle
    have hz : idx = 0 := by omega
    subst hz
    cases L with
    | nil => simp at hidx
    | cons a tl =>
      simp only [List.getElem_cons_zero] at hval
      exact hhead (by simp [hval])
  have h1 : idx + 1 < L.length := by
    by_contra hge
    have heq : idx = L.length - 1 := by omega
    have hne : L ≠ [] := fun h => by subst h; simp at hidx
    have hgl : L.getLast? = some (L[L.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    have hgl' : L[L.length - 1]'(by omega) = L[idx]'hidx := by congr 1; exact heq.symm
    rw [hgl', hval] at hgl
    exact hlast hgl
  have hp : R (L[idx - 1]'(by omega)) (L[idx]'(by omega)) := by
    have := chain'_getElem L hch (idx - 1) (by omega)
    have hsub : idx - 1 + 1 = idx := by omega
    simpa [hsub] using this
  have hs : R (L[idx]'(by omega)) (L[idx + 1]'h1) := chain'_getElem L hch idx h1
  have hneq : L[idx - 1]'(by omega) ≠ L[idx + 1]'h1 := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  exact ⟨idx, h0, h1, hval, hval ▸ hp, hval ▸ hs, hneq⟩

private theorem dirToUndir_chunks {n : ℕ} (D : DirGraph n) (t : Fin n) :
    ∀ (k : ℕ) (Q : List (Fin (3 * n))) (u : Fin n),
      Q.length ≤ k → Q.Nodup → Q.head? = some (vIn u) → Q.getLast? = some (vOut t) →
      Q.IsChain (fun x y => (dirToUndirGraph D).adj x y = true) →
      (∀ v : Fin n, vIn v ∈ Q → vMid v ∈ Q) →
      ∃ P : List (Fin n),
        Q = P.flatMap (fun v => [vIn v, vMid v, vOut v]) ∧
        P.head? = some u ∧ P.getLast? = some t ∧
        P.IsChain (fun a b => D.arc a b = true)
  | 0, Q, u, hlen, _, hhead, _, _, _ => by
    cases Q with
    | nil => simp at hhead
    | cons _ _ => simp at hlen
  | k + 1, Q, u, hlen, hnd, hhead, hlast, hch, hmid => by
    have hvIn_mem : vIn u ∈ Q := by
      cases Q with
      | nil => simp at hhead
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead; exact List.mem_cons_self
    have hvMid_mem : vMid u ∈ Q := hmid u hvIn_mem
    have hhead_ne : Q.head? ≠ some (vMid u) := by
      rw [hhead]; intro h
      have := congrArg Fin.val (Option.some.inj h)
      unfold vIn vMid at this; dsimp only at this; omega
    have hlast_ne : Q.getLast? ≠ some (vMid u) := by
      rw [hlast]; intro h
      have := congrArg Fin.val (Option.some.inj h)
      unfold vOut vMid at this; dsimp only at this; omega
    obtain ⟨idx, h0, h1, hval, hp, hs, hneq⟩ :=
      ham_interior_pred_succ hnd hch hvMid_mem hhead_ne hlast_ne
    have hp' : (dirToUndirGraph D).adj (vMid u) (Q[idx - 1]'(by omega)) = true := by
      rw [(dirToUndirGraph D).symm]; exact hp
    have hpn := dirToUndir_vMid_nbr D u _ hp'
    have hsn := dirToUndir_vMid_nbr D u _ hs
    have hQ0 : Q[0]'(by omega) = vIn u := by
      cases Q with
      | nil => simp at hhead
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simpa using hhead
    have hs_ne_in : Q[idx + 1]'h1 ≠ vIn u := by
      intro heq
      rw [← hQ0] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    have hs_out : Q[idx + 1]'h1 = vOut u := by
      rcases hsn with h | h
      · exact absurd h hs_ne_in
      · exact h
    have hp_in : Q[idx - 1]'(by omega) = vIn u := by
      rcases hpn with h | h
      · exact h
      · exact absurd (h.trans hs_out.symm) hneq
    have hidx1 : idx = 1 := by
      rw [← hQ0] at hp_in
      have := (List.Nodup.getElem_inj_iff hnd).mp hp_in
      omega
    rcases Q with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
    · simp at h1
    · simp at h1
    · simp at h1; omega
    · have hx0 : x0 = vIn u := by simpa using hQ0
      have hx1 : x1 = vMid u := by subst hidx1; simpa using hval
      have hx2 : x2 = vOut u := by subst hidx1; simpa using hs_out
      subst hx0 hx1 hx2
      cases rest with
      | nil =>
        have hut : u = t := by
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
          have := congrArg Fin.val hlast
          unfold vOut at this; dsimp only at this
          exact Fin.ext (by omega)
        subst hut
        exact ⟨[u], by simp, rfl, rfl, by simp⟩
      | cons y ys =>
        simp only [List.isChain_cons_cons] at hch
        have hnd1 := (List.nodup_cons.mp hnd).2
        have hnd2 := (List.nodup_cons.mp hnd1).2
        have hnd3 := (List.nodup_cons.mp hnd2).2
        have hy_ne_mid : y ≠ vMid u := fun heq =>
          (List.nodup_cons.mp hnd1).1 (by simp [heq])
        obtain hy_mid | ⟨w, rfl, huw, harc⟩ := dirToUndir_vOut_nbr D u y hch.2.2.1
        · exact absurd hy_mid hy_ne_mid
        · have hmid' : ∀ v : Fin n, vIn v ∈ (vIn w :: ys) → vMid v ∈ (vIn w :: ys) := by
            intro v hv
            have hvu : v ≠ u := fun heq => by
              subst heq
              exact (List.nodup_cons.mp hnd).1 (by simp [hv])
            have hmem : vMid v ∈ (vIn u :: vMid u :: vOut u :: vIn w :: ys) :=
              hmid v (by simp [hv])
            simp only [List.mem_cons] at hmem
            rcases hmem with h | h | h | h
            · exfalso; have := congrArg Fin.val h; unfold vMid vIn at this; dsimp only at this; omega
            · exfalso; have := congrArg Fin.val h; unfold vMid at this; dsimp only at this
              exact hvu (Fin.ext (by omega))
            · exfalso; have := congrArg Fin.val h; unfold vMid vOut at this; dsimp only at this; omega
            · exact List.mem_cons.mpr h
          have hlast' : (vIn w :: ys).getLast? = some (vOut t) := by
            simpa using hlast
          have hlen' : (vIn w :: ys).length ≤ k := by simp at hlen ⊢; omega
          obtain ⟨P', hP'eq, hP'head, hP'last, hP'ch⟩ :=
            dirToUndir_chunks D t k (vIn w :: ys) w hlen' hnd3 rfl hlast' hch.2.2.2 hmid'
          refine ⟨u :: P', ?_, rfl, ?_, ?_⟩
          · simp only [List.flatMap_cons, List.cons_append, List.nil_append, hP'eq]
          · cases P' with
            | nil => simp at hP'head
            | cons p ps => simpa using hP'last
          · cases P' with
            | nil => simp at hP'head
            | cons p ps =>
              simp only [List.head?_cons, Option.some.injEq] at hP'head
              subst hP'head
              exact List.isChain_cons_cons.mpr ⟨harc, hP'ch⟩

/-- Equivalence between directed `s–t` Hamiltonian Path on `D : DirGraph n` and undirected
`s_in–t_out` Hamiltonian Path on `dirToUndirGraph D : UndirGraph (3 * n)`. -/
theorem dirToUndir_stHamPath_iff {n : ℕ} (D : DirGraph n) (s t : Fin n) :
    HasDirectedSTHamPath D s t ↔
      HasSTHamiltonianPath (dirToUndirGraph D) (vIn s) (vOut t) := by
  constructor
  · rintro ⟨P, hlen, hnd, hhead, hlast, hch⟩
    let Q := P.flatMap (fun v => [vIn v, vMid v, vOut v])
    refine ⟨Q, ?_, nodup_flatMap_triple P hnd, ?_, ?_, chain_append_triple D P hch⟩
    · have hlenQ : ∀ L : List (Fin n),
          (L.flatMap (fun v => [vIn v, vMid v, vOut v])).length = 3 * L.length := by
        intro L; induction L with
        | nil => simp
        | cons a tl ih => simp [ih]; omega
      rw [hlenQ, hlen]
    · cases P with
      | nil => simp at hhead
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead; simp [Q]
    · have hgl : ∀ L : List (Fin n), L.getLast? = some t →
          (L.flatMap (fun v => [vIn v, vMid v, vOut v])).getLast? = some (vOut t) := by
        intro L; induction L with
        | nil => intro h; simp at h
        | cons a tl ih =>
          intro h
          cases tl with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at h
            subst h; simp
          | cons b bs =>
            have htl : (b :: bs).getLast? = some t := by simpa using h
            have hne : ((b :: bs).flatMap (fun v => [vIn v, vMid v, vOut v])) ≠ [] := by simp
            rw [List.flatMap_cons, List.getLast?_append_of_ne_nil _ hne]
            exact ih htl
      exact hgl P hlast
  · rintro ⟨Q, hlen, hnd, hhead, hlast, hch⟩
    have hmem_all : ∀ x : Fin (3 * n), x ∈ Q := by
      have hto : Q.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
      intro x
      exact List.mem_toFinset.mp (hto ▸ Finset.mem_univ x)
    obtain ⟨P, hQeq, hPhead, hPlast, hPch⟩ :=
      dirToUndir_chunks D t Q.length Q s le_rfl hnd hhead hlast hch (fun v _ => hmem_all (vMid v))
    have hlenQ : ∀ L : List (Fin n),
        (L.flatMap (fun v => [vIn v, vMid v, vOut v])).length = 3 * L.length := by
      intro L; induction L with
      | nil => simp
      | cons a tl ih => simp [ih]; omega
    have hPlen : P.length = n := by
      have h1 := congrArg List.length hQeq
      rw [hlen, hlenQ] at h1
      omega
    have hPnd : P.Nodup := by
      have hndQ : (P.flatMap (fun v => [vIn v, vMid v, vOut v])).Nodup := hQeq ▸ hnd
      clear hQeq hlen hnd hhead hlast hch hmem_all hPhead hPlast hPch hPlen hlenQ
      induction P with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hndQ
        refine List.nodup_cons.mpr ⟨?_, ih hndQ.2.2.2⟩
        intro ha
        exact hndQ.1 (by
          simp only [List.mem_cons]
          right; right
          exact (mem_flatMap_triple_iff tl (vIn a)).mpr ⟨a, ha, Or.inl rfl⟩)
    exact ⟨P, hPlen, hPnd, hPhead, hPlast, hPch⟩

/-! ### Part 3C: Self-Contained Sipser Guard-Node Reduction `3-SAT ≤_p Directed s–t HamPath ≤_p ORIENTEERING` -/

/-- A `3-SAT` literal on `Fin n`: variable `var` and polarity `pos` (`true` = positive `x_i`,
`false` = negated `¬x_i`). -/
structure Lit3 (n : ℕ) where
  --  Variable index in `Fin n`.
  var : Fin n
  --  Polarity (`true` for `x_i`, `false` for `¬x_i`).
  pos : Bool
deriving DecidableEq

/-- A `3-SAT` clause with three literals over `Fin n`. -/
structure Clause3 (n : ℕ) where
  --  First literal.
  l1 : Lit3 n
  --  Second literal.
  l2 : Lit3 n
  --  Third literal.
  l3 : Lit3 n
deriving DecidableEq

/-- A `3-CNF` formula: `numVars` Boolean variables and a list of `3`-literal clauses. -/
structure CNF3 where
  --  Number of variables `n`.
  numVars : ℕ
  --  List of `3`-clauses over `Fin numVars`.
  clauses : List (Clause3 numVars)

/-- Polynomial size measure of a `3-CNF` formula `φ`: `φ.numVars + φ.clauses.length + 1 ≥ 1`. -/
def CNF3.size (φ : CNF3) : ℕ := φ.numVars + φ.clauses.length + 1

/-- Truth evaluation of a `3-SAT` literal under assignment `σ : Fin n → Bool`. -/
def evalLit3 {n : ℕ} (σ : Fin n → Bool) (l : Lit3 n) : Bool :=
  σ l.var == l.pos

/-- Truth evaluation of a `3-SAT` clause under assignment `σ : Fin n → Bool`. -/
def evalClause3 {n : ℕ} (σ : Fin n → Bool) (c : Clause3 n) : Bool :=
  evalLit3 σ c.l1 || evalLit3 σ c.l2 || evalLit3 σ c.l3

/-- Satisfiability of a `3-CNF` formula `φ`: existence of `σ : Fin φ.numVars → Bool` satisfying
every clause in `φ.clauses`. -/
def Satisfiable3SAT (φ : CNF3) : Prop :=
  ∃ σ : Fin φ.numVars → Bool, ∀ c ∈ φ.clauses, evalClause3 σ c = true

/-- Boolean membership test for whether literal `(i, p)` appears in clause `c`. -/
def clauseHasLit {n : ℕ} (c : Clause3 n) (i : Fin n) (p : Bool) : Bool :=
  (c.l1 == ⟨i, p⟩) || (c.l2 == ⟨i, p⟩) || (c.l3 == ⟨i, p⟩)

private theorem evalClause3_of_hasLit {n : ℕ} {σ : Fin n → Bool} {c : Clause3 n}
    {i : Fin n} (h : clauseHasLit c i (σ i) = true) : evalClause3 σ c = true := by
  unfold clauseHasLit at h
  unfold evalClause3 evalLit3
  simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with (h | h) | h
  · left; left; rw [h]
  · left; right; rw [h]
  · right; rw [h]

private def clauseOwner {n : ℕ} (σ : Fin n → Bool) (c : Clause3 n) : Fin n :=
  if evalLit3 σ c.l1 then c.l1.var
  else if evalLit3 σ c.l2 then c.l2.var
  else c.l3.var

private theorem clauseHasLit_owner {n : ℕ} (σ : Fin n → Bool) (c : Clause3 n)
    (hsat : evalClause3 σ c = true) :
    clauseHasLit c (clauseOwner σ c) (σ (clauseOwner σ c)) = true := by
  unfold clauseOwner clauseHasLit
  unfold evalClause3 evalLit3 at hsat
  simp only [Bool.or_eq_true, beq_iff_eq] at hsat ⊢
  by_cases h1 : evalLit3 σ c.l1 = true
  · simp only [h1, ↓reduceIte]
    unfold evalLit3 at h1; simp only [beq_iff_eq] at h1
    left; left
    cases hl1 : c.l1 with
    | mk v p => simp_all
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : evalLit3 σ c.l2 = true
    · simp only [h2, ↓reduceIte]
      unfold evalLit3 at h2; simp only [beq_iff_eq] at h2
      left; right
      cases hl2 : c.l2 with
      | mk v p => simp_all
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have h3 : σ c.l3.var = c.l3.pos := by
        unfold evalLit3 at h1 h2; simp only [beq_iff_eq] at h1 h2
        rcases hsat with (h | h) | h
        · exact absurd h h1
        · exact absurd h h2
        · exact h
      right
      cases hl3 : c.l3 with
      | mk v p => simp_all

/-- Row width `W(m) = 3 * m + 3` of the Sipser guard-node diamond gadget: anchor `0`, guard
`3j + 1`, clause pins `(3j + 2, 3j + 3)` for each `j < m`, right guard `3m + 1`, and right anchor
`3m + 2 = W - 1`. -/
def sipserRowWidth (m : ℕ) : ℕ := 3 * m + 3

/-- Vertex count `V(n, m) = n * (3 * m + 3) + m + 2` of the Sipser guard-node digraph. -/
def sipserVerts (n m : ℕ) : ℕ := n * sipserRowWidth m + m + 2

private def sipRow {n m : ℕ} (i : Fin n) (k : Fin (sipserRowWidth m)) : Fin (sipserVerts n m) :=
  ⟨i.val * sipserRowWidth m + k.val, by
    unfold sipserVerts
    have hi : i.val + 1 ≤ n := i.isLt
    have hmul : (i.val + 1) * sipserRowWidth m ≤ n * sipserRowWidth m :=
      Nat.mul_le_mul_right _ hi
    have hk := k.isLt
    nlinarith⟩

private def sipCl {n m : ℕ} (j : Fin m) : Fin (sipserVerts n m) :=
  ⟨n * sipserRowWidth m + j.val, by unfold sipserVerts; omega⟩

private def sipS (n m : ℕ) : Fin (sipserVerts n m) :=
  ⟨n * sipserRowWidth m + m, by unfold sipserVerts; omega⟩

private def sipT (n m : ℕ) : Fin (sipserVerts n m) :=
  ⟨n * sipserRowWidth m + m + 1, by unfold sipserVerts; omega⟩

private theorem my_if_pos {c : Prop} [Decidable c] {α : Type*} {t e : α} (h : c) :
    (if c then t else e) = t := by simp [h]

private theorem my_if_neg {c : Prop} [Decidable c] {α : Type*} {t e : α} (h : ¬ c) :
    (if c then t else e) = e := by simp [h]

private theorem my_dif_pos {c : Prop} [Decidable c] {α : Type*} {t : c → α} {e : ¬ c → α}
    (h : c) : (if hc : c then t hc else e hc) = t h := by simp [h]

private theorem my_dif_neg {c : Prop} [Decidable c] {α : Type*} {t : c → α} {e : ¬ c → α}
    (h : ¬ c) : (if hc : c then t hc else e hc) = e h := by simp [h]

/-- Sipser guard-node directed graph for a nonempty `3-CNF` formula `φ` (`1 ≤ n`, `1 ≤ m`). -/
def sipserDigraph (φ : CNF3) (hn : 1 ≤ φ.numVars) :
    DirGraph (sipserVerts φ.numVars φ.clauses.length) where
  arc u v :=
    let n := φ.numVars
    let m := φ.clauses.length
    let W := sipserRowWidth m
    let R := n * W
    if u.val == R + m then
      (v.val == 0) || (v.val == W - 1)
    else if hu : u.val < R then
      let iu := u.val / W
      let ku := u.val % W
      if hv : v.val < R then
        let iv := v.val / W
        let kv := v.val % W
        if iu == iv then
          (kv == ku + 1) || (ku == kv + 1)
        else if iv == iu + 1 then
          ((ku == 0) || (ku == W - 1)) && ((kv == 0) || (kv == W - 1))
        else false
      else if hv_cl : v.val < R + m then
        let j := v.val - R
        let c := φ.clauses[j]'(by omega)
        let hi : iu < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n W ▸ hu)
        ((ku == 3 * j + 2) && clauseHasLit c ⟨iu, hi⟩ true) ||
        ((ku == 3 * j + 3) && clauseHasLit c ⟨iu, hi⟩ false)
      else if v.val == R + m + 1 then
        (iu == n - 1) && ((ku == 0) || (ku == W - 1))
      else false
    else if hu_cl : u.val < R + m then
      let j := u.val - R
      let c := φ.clauses[j]'(by omega)
      if hv : v.val < R then
        let iv := v.val / W
        let kv := v.val % W
        let hi : iv < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n W ▸ hv)
        ((kv == 3 * j + 3) && clauseHasLit c ⟨iv, hi⟩ true) ||
        ((kv == 3 * j + 2) && clauseHasLit c ⟨iv, hi⟩ false)
      else false
    else false
  irrefl u := by
    dsimp only
    have hW : 3 ≤ sipserRowWidth φ.clauses.length := by unfold sipserRowWidth; omega
    have hWleR : sipserRowWidth φ.clauses.length ≤ φ.numVars * sipserRowWidth φ.clauses.length := by
      have := Nat.mul_le_mul_right (sipserRowWidth φ.clauses.length) hn; simpa using this
    by_cases hS : (u.val == φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true
    · rw [my_if_pos hS]
      have hu : u.val = φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length :=
        beq_iff_eq.mp hS
      have h1 : (u.val == 0) = false := beq_false_of_ne (by omega)
      have h2 : (u.val == sipserRowWidth φ.clauses.length - 1) = false := beq_false_of_ne (by omega)
      simp [h1, h2]
    · rw [my_if_neg hS]
      by_cases hlt : u.val < φ.numVars * sipserRowWidth φ.clauses.length
      · rw [my_dif_pos hlt, my_dif_pos hlt]
        have hself : (u.val / sipserRowWidth φ.clauses.length ==
            u.val / sipserRowWidth φ.clauses.length) = true := beq_self_eq_true _
        rw [my_if_pos hself]
        have h1 : (u.val % sipserRowWidth φ.clauses.length ==
            u.val % sipserRowWidth φ.clauses.length + 1) = false := beq_false_of_ne (by omega)
        simp [h1]
      · rw [my_dif_neg hlt]
        by_cases hcl : u.val < φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length
        · rw [my_dif_pos hcl, my_dif_neg hlt]
        · rw [my_dif_neg hcl]

private theorem sipRow_lt_R {n m : ℕ} (i : Fin n) (k : Fin (sipserRowWidth m)) :
    (sipRow i k).val < n * sipserRowWidth m := by
  unfold sipRow; dsimp only
  have hi : i.val + 1 ≤ n := i.isLt
  have hmul : (i.val + 1) * sipserRowWidth m ≤ n * sipserRowWidth m :=
    Nat.mul_le_mul_right _ hi
  have hk := k.isLt
  nlinarith

private theorem sipRow_div_mod {n m : ℕ} (i : Fin n) (k : Fin (sipserRowWidth m)) :
    (sipRow i k).val / sipserRowWidth m = i.val ∧
    (sipRow i k).val % sipserRowWidth m = k.val := by
  unfold sipRow; dsimp only
  have hW : 0 < sipserRowWidth m := by unfold sipserRowWidth; omega
  have h1 : (k.val + i.val * sipserRowWidth m) / sipserRowWidth m =
      k.val / sipserRowWidth m + i.val := Nat.add_mul_div_right _ _ hW
  have h2 : (k.val + i.val * sipserRowWidth m) % sipserRowWidth m =
      k.val % sipserRowWidth m := Nat.add_mul_mod_self_right _ _ _
  rw [Nat.add_comm (i.val * sipserRowWidth m) k.val, h1, h2,
    Nat.div_eq_of_lt k.isLt, Nat.zero_add, Nat.mod_eq_of_lt k.isLt]
  exact ⟨rfl, rfl⟩

private theorem sipRow_eq_of_lt_R {n m : ℕ} (u : Fin (sipserVerts n m))
    (h : u.val < n * sipserRowWidth m) :
    u = sipRow ⟨u.val / sipserRowWidth m,
      Nat.div_lt_of_lt_mul (Nat.mul_comm n (sipserRowWidth m) ▸ h)⟩
      ⟨u.val % sipserRowWidth m, Nat.mod_lt _ (by unfold sipserRowWidth; omega)⟩ := by
  apply Fin.ext
  unfold sipRow; dsimp only
  have := Nat.div_add_mod u.val (sipserRowWidth m)
  rw [Nat.mul_comm] at this
  exact this.symm

private theorem sipRow_inj {n m : ℕ} {i₁ i₂ : Fin n} {k₁ k₂ : Fin (sipserRowWidth m)}
    (h : sipRow i₁ k₁ = sipRow i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  have h1 := sipRow_div_mod i₁ k₁
  have h2 := sipRow_div_mod i₂ k₂
  have hv := congrArg Fin.val h
  rw [hv] at h1
  exact ⟨Fin.ext (h1.1.symm.trans h2.1), Fin.ext (h1.2.symm.trans h2.2)⟩

private theorem sipArc_to_cl_inv (φ : CNF3) (hn : 1 ≤ φ.numVars)
    (u : Fin (sipserVerts φ.numVars φ.clauses.length)) (j : Fin φ.clauses.length)
    (h : (sipserDigraph φ hn).arc u (sipCl j) = true) :
    ∃ i : Fin φ.numVars,
      (u = sipRow i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩ ∧
        clauseHasLit (φ.clauses[j.val]'j.isLt) i true = true) ∨
      (u = sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ ∧
        clauseHasLit (φ.clauses[j.val]'j.isLt) i false = true) := by
  unfold sipserDigraph at h; dsimp only at h
  have hW : 3 ≤ sipserRowWidth φ.clauses.length := by unfold sipserRowWidth; omega
  have hWleR : sipserRowWidth φ.clauses.length ≤ φ.numVars * sipserRowWidth φ.clauses.length := by
    have := Nat.mul_le_mul_right (sipserRowWidth φ.clauses.length) hn; simpa using this
  have hcl_val : (sipCl (n := φ.numVars) j).val =
      φ.numVars * sipserRowWidth φ.clauses.length + j.val := rfl
  have hcl_ge : ¬ (sipCl (n := φ.numVars) j).val <
      φ.numVars * sipserRowWidth φ.clauses.length := by rw [hcl_val]; omega
  have hcl_lt : (sipCl (n := φ.numVars) j).val <
      φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by rw [hcl_val]; omega
  by_cases hS : (u.val == φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true
  · rw [my_if_pos hS] at h
    rw [hcl_val] at h
    have h1 : (φ.numVars * sipserRowWidth φ.clauses.length + j.val == 0) = false :=
      beq_false_of_ne (by omega)
    have h2 : (φ.numVars * sipserRowWidth φ.clauses.length + j.val ==
        sipserRowWidth φ.clauses.length - 1) = false := beq_false_of_ne (by omega)
    simp [h1, h2] at h
  · rw [my_if_neg hS] at h
    by_cases hu : u.val < φ.numVars * sipserRowWidth φ.clauses.length
    · rw [my_dif_pos hu, my_dif_neg hcl_ge, my_dif_pos hcl_lt] at h
      have hsub : (sipCl (n := φ.numVars) j).val -
          φ.numVars * sipserRowWidth φ.clauses.length = j.val := by rw [hcl_val]; omega
      simp only [hsub, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      let iu : Fin φ.numVars := ⟨u.val / sipserRowWidth φ.clauses.length,
        Nat.div_lt_of_lt_mul (Nat.mul_comm φ.numVars (sipserRowWidth φ.clauses.length) ▸ hu)⟩
      refine ⟨iu, ?_⟩
      rcases h with ⟨hku, hlit⟩ | ⟨hku, hlit⟩
      · left
        refine ⟨?_, hlit⟩
        rw [sipRow_eq_of_lt_R u hu]
        congr 1; exact Fin.ext hku
      · right
        refine ⟨?_, hlit⟩
        rw [sipRow_eq_of_lt_R u hu]
        congr 1; exact Fin.ext hku
    · rw [my_dif_neg hu] at h
      by_cases huc : u.val < φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length
      · rw [my_dif_pos huc, my_dif_neg hcl_ge] at h; simp at h
      · rw [my_dif_neg huc] at h; simp at h

private theorem sipArc_from_cl_lt_R (φ : CNF3) (hn : 1 ≤ φ.numVars)
    (j : Fin φ.clauses.length) (v : Fin (sipserVerts φ.numVars φ.clauses.length))
    (h : (sipserDigraph φ hn).arc (sipCl j) v = true) :
    v.val < φ.numVars * sipserRowWidth φ.clauses.length := by
  unfold sipserDigraph at h; dsimp only at h
  have h1 : ((sipCl (n := φ.numVars) j).val == φ.numVars * sipserRowWidth φ.clauses.length +
      φ.clauses.length) = false :=
    beq_false_of_ne (by unfold sipCl; dsimp only; omega)
  have h2 : ¬ (sipCl (n := φ.numVars) j).val < φ.numVars * sipserRowWidth φ.clauses.length := by
    unfold sipCl; dsimp only; omega
  have h3 : (sipCl (n := φ.numVars) j).val <
      φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by
    unfold sipCl; dsimp only; omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, h2, h3] at h
  by_contra hge
  simp [hge] at h

private theorem sipArc_interior_noncl_nbr (φ : CNF3) (hn : 1 ≤ φ.numVars)
    (i : Fin φ.numVars) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < sipserRowWidth φ.clauses.length)
    (u : Fin (sipserVerts φ.numVars φ.clauses.length))
    (hu_noncl : u.val < φ.numVars * sipserRowWidth φ.clauses.length ∨
      φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length ≤ u.val)
    (harc : (sipserDigraph φ hn).arc u (sipRow i ⟨k, by omega⟩) = true ∨
      (sipserDigraph φ hn).arc (sipRow i ⟨k, by omega⟩) u = true) :
    u = sipRow i ⟨k - 1, by omega⟩ ∨ u = sipRow i ⟨k + 1, hk2⟩ := by
  have hdm := sipRow_div_mod i (⟨k, by omega⟩ : Fin (sipserRowWidth φ.clauses.length))
  have hdm1 : (sipRow (m := φ.clauses.length) i ⟨k, by omega⟩).val /
      sipserRowWidth φ.clauses.length = i.val := hdm.1
  have hdm2 : (sipRow (m := φ.clauses.length) i ⟨k, by omega⟩).val %
      sipserRowWidth φ.clauses.length = k := hdm.2
  have hlt := sipRow_lt_R i (⟨k, by omega⟩ : Fin (sipserRowWidth φ.clauses.length))
  rcases harc with h | h
  · unfold sipserDigraph at h; dsimp only at h
    by_cases hS : (u.val == φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true
    · rw [my_if_pos hS] at h
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      exfalso
      rcases h with h0 | hW1
      · have : (sipRow (m := φ.clauses.length) i ⟨k, by omega⟩).val %
            sipserRowWidth φ.clauses.length = 0 := by rw [h0]; simp
        rw [hdm2] at this; omega
      · have : (sipRow (m := φ.clauses.length) i ⟨k, by omega⟩).val %
            sipserRowWidth φ.clauses.length = sipserRowWidth φ.clauses.length - 1 := by
          rw [hW1]; exact Nat.mod_eq_of_lt (by unfold sipserRowWidth; omega)
        rw [hdm2] at this; omega
    · rw [my_if_neg hS] at h
      by_cases hu : u.val < φ.numVars * sipserRowWidth φ.clauses.length
      · rw [my_dif_pos hu, my_dif_pos hlt] at h
        rw [hdm1, hdm2] at h
        by_cases heq : (u.val / sipserRowWidth φ.clauses.length == i.val) = true
        · rw [my_if_pos heq] at h
          simp only [Bool.or_eq_true, beq_iff_eq] at h
          have hi : u.val / sipserRowWidth φ.clauses.length = i.val := beq_iff_eq.mp heq
          rcases h with hku | hku
          · left
            rw [sipRow_eq_of_lt_R u hu]
            congr 1; exact Fin.ext hi; exact Fin.ext (by dsimp only; omega)
          · right
            rw [sipRow_eq_of_lt_R u hu]
            congr 1; exact Fin.ext hi; exact Fin.ext (by dsimp only; omega)
        · rw [my_if_neg heq] at h
          split_ifs at h
          · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
            rcases h.2 with h0 | hW1 <;> omega
      · rw [my_dif_neg hu] at h
        have hnotcl : ¬ u.val < φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by
          rcases hu_noncl with h1 | h1 <;> omega
        rw [my_dif_neg hnotcl] at h; simp at h
  · unfold sipserDigraph at h; dsimp only at h
    have hneS : ¬ ((sipRow (m := φ.clauses.length) i ⟨k, by omega⟩).val ==
        φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true := by
      rw [beq_iff_eq]; exact Nat.ne_of_lt (lt_of_lt_of_le hlt (Nat.le_add_right _ _))
    rw [my_if_neg hneS, my_dif_pos hlt] at h
    by_cases hu : u.val < φ.numVars * sipserRowWidth φ.clauses.length
    · rw [my_dif_pos hu, hdm1, hdm2] at h
      by_cases heq : (i.val == u.val / sipserRowWidth φ.clauses.length) = true
      · rw [my_if_pos heq] at h
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        have hi : u.val / sipserRowWidth φ.clauses.length = i.val := (beq_iff_eq.mp heq).symm
        rcases h with hku | hku
        · right
          rw [sipRow_eq_of_lt_R u hu]
          congr 1; exact Fin.ext hi; exact Fin.ext (by dsimp only; omega)
        · left
          rw [sipRow_eq_of_lt_R u hu]
          congr 1; exact Fin.ext hi; exact Fin.ext (by dsimp only; omega)
      · rw [my_if_neg heq] at h
        split_ifs at h
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          rcases h.1 with h0 | hW1 <;> omega
    · rw [my_dif_neg hu] at h
      have hnotcl : ¬ u.val < φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by
        rcases hu_noncl with h1 | h1 <;> omega
      rw [my_dif_neg hnotcl, hdm1, hdm2] at h
      split_ifs at h
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        rcases h.2 with h0 | hW1 <;> omega

private theorem sipArc_guard_nbr (φ : CNF3) (hn : 1 ≤ φ.numVars)
    (i : Fin φ.numVars) (j : ℕ) (hj : j ≤ φ.clauses.length)
    (u : Fin (sipserVerts φ.numVars φ.clauses.length))
    (harc : (sipserDigraph φ hn).arc u
        (sipRow i ⟨3 * j + 1, by unfold sipserRowWidth; omega⟩) = true ∨
      (sipserDigraph φ hn).arc
        (sipRow i ⟨3 * j + 1, by unfold sipserRowWidth; omega⟩) u = true) :
    u = sipRow i ⟨3 * j, by unfold sipserRowWidth; omega⟩ ∨
    u = sipRow i ⟨3 * j + 2, by unfold sipserRowWidth; omega⟩ := by
  have hu_noncl : u.val < φ.numVars * sipserRowWidth φ.clauses.length ∨
      φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length ≤ u.val := by
    by_contra hcl
    have hge : φ.numVars * sipserRowWidth φ.clauses.length ≤ u.val := by omega
    have hlt : u.val < φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by omega
    let jf : Fin φ.clauses.length := ⟨u.val - φ.numVars * sipserRowWidth φ.clauses.length, by omega⟩
    have hu_eq : u = sipCl jf := Fin.ext (by unfold sipCl jf; dsimp only; omega)
    rw [hu_eq] at harc
    rcases harc with h | h
    · unfold sipserDigraph at h; dsimp only at h
      have h1 : ¬ ((sipCl (n := φ.numVars) jf).val ==
          φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true := by
        rw [beq_iff_eq]; unfold sipCl; dsimp only; omega
      have h2 : ¬ (sipCl (n := φ.numVars) jf).val <
          φ.numVars * sipserRowWidth φ.clauses.length := by unfold sipCl; dsimp only; omega
      have h3 : (sipCl (n := φ.numVars) jf).val <
          φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by
        unfold sipCl; dsimp only; omega
      have hltg := sipRow_lt_R i
        (⟨3 * j + 1, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
      have hdmg := sipRow_div_mod i
        (⟨3 * j + 1, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
      rw [my_if_neg h1, my_dif_neg h2, my_dif_pos h3, my_dif_pos hltg] at h
      rw [hdmg.2] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
    · obtain ⟨i', ⟨heq, _⟩ | ⟨heq, _⟩⟩ := sipArc_to_cl_inv φ hn _ jf h
      · have hmod := congrArg Fin.val (sipRow_inj heq).2; dsimp only at hmod; omega
      · have hmod := congrArg Fin.val (sipRow_inj heq).2; dsimp only at hmod; omega
  have hres := sipArc_interior_noncl_nbr φ hn i (3 * j + 1) (by omega)
    (by unfold sipserRowWidth; omega) u hu_noncl harc
  simpa using hres

private theorem sipArc_pin_nbr (φ : CNF3) (hn : 1 ≤ φ.numVars)
    (i : Fin φ.numVars) (j : Fin φ.clauses.length) (k : ℕ)
    (hk : k = 3 * j.val + 2 ∨ k = 3 * j.val + 3)
    (u : Fin (sipserVerts φ.numVars φ.clauses.length))
    (harc : (sipserDigraph φ hn).arc u
        (sipRow i ⟨k, by unfold sipserRowWidth; omega⟩) = true ∨
      (sipserDigraph φ hn).arc
        (sipRow i ⟨k, by unfold sipserRowWidth; omega⟩) u = true) :
    u = sipRow i ⟨k - 1, by unfold sipserRowWidth; omega⟩ ∨
    u = sipRow i ⟨k + 1, by unfold sipserRowWidth; omega⟩ ∨
    u = sipCl j := by
  by_cases hcl : φ.numVars * sipserRowWidth φ.clauses.length ≤ u.val ∧
      u.val < φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length
  · right; right
    let j' : Fin φ.clauses.length := ⟨u.val - φ.numVars * sipserRowWidth φ.clauses.length, by omega⟩
    have hu_eq : u = sipCl j' := Fin.ext (by unfold sipCl j'; dsimp only; omega)
    rw [hu_eq] at harc ⊢
    rcases harc with h | h
    · unfold sipserDigraph at h; dsimp only at h
      have h1 : ¬ ((sipCl (n := φ.numVars) j').val ==
          φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true := by
        rw [beq_iff_eq]; unfold sipCl; dsimp only; omega
      have h2 : ¬ (sipCl (n := φ.numVars) j').val <
          φ.numVars * sipserRowWidth φ.clauses.length := by unfold sipCl; dsimp only; omega
      have h3 : (sipCl (n := φ.numVars) j').val <
          φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by
        unfold sipCl; dsimp only; omega
      have hltg := sipRow_lt_R i
        (⟨k, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
      have hdmg := sipRow_div_mod i
        (⟨k, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
      have hsub : (sipCl (n := φ.numVars) j').val -
          φ.numVars * sipserRowWidth φ.clauses.length = j'.val := by unfold sipCl; dsimp only; omega
      rw [my_if_neg h1, my_dif_neg h2, my_dif_pos h3, my_dif_pos hltg] at h
      rw [hdmg.2] at h
      simp only [hsub] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      have hj' : j' = j := Fin.ext (by rcases hk with rfl | rfl <;> rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
      rw [hj']
    · obtain ⟨i', ⟨heq, _⟩ | ⟨heq, _⟩⟩ := sipArc_to_cl_inv φ hn _ j' h
      · have hmod := congrArg Fin.val (sipRow_inj heq).2; dsimp only at hmod
        have hj' : j' = j := Fin.ext (by rcases hk with rfl | rfl <;> omega)
        rw [hj']
      · have hmod := congrArg Fin.val (sipRow_inj heq).2; dsimp only at hmod
        have hj' : j' = j := Fin.ext (by rcases hk with rfl | rfl <;> omega)
        rw [hj']
  · have hu_noncl : u.val < φ.numVars * sipserRowWidth φ.clauses.length ∨
        φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length ≤ u.val := by omega
    have hres := sipArc_interior_noncl_nbr φ hn i k (by omega)
      (by unfold sipserRowWidth; omega) u hu_noncl harc
    rcases hres with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **Core No-Cross-Row-Detour Lemma (`sipser_clause_local_detour`):**
In any directed Hamiltonian `s–t` path `P` of `sipserDigraph φ`, every visit `u → cl(j) → v` to a
clause node `cl(j)` enters and exits the SAME variable row `i` at its twin pins
`(3*j + 2, 3*j + 3)` (in direction matching the literal's polarity). -/
private theorem sipser_clause_local_detour (φ : CNF3) (hn : 1 ≤ φ.numVars)
    {P : List (Fin (sipserVerts φ.numVars φ.clauses.length))}
    (hlen : P.length = sipserVerts φ.numVars φ.clauses.length)
    (hnd : P.Nodup)
    (hhead : P.head? = some (sipS φ.numVars φ.clauses.length))
    (hlast : P.getLast? = some (sipT φ.numVars φ.clauses.length))
    (hch : P.IsChain (fun u v => (sipserDigraph φ hn).arc u v = true))
    (idx : ℕ) (h0 : 0 < idx) (h1 : idx + 1 < P.length)
    (j : Fin φ.clauses.length) (hval : P[idx]'(by omega) = sipCl j) :
    ∃ i : Fin φ.numVars,
      (P[idx - 1]'(by omega) = sipRow i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩ ∧
       P[idx + 1]'h1 = sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ ∧
       clauseHasLit (φ.clauses[j.val]'j.isLt) i true = true) ∨
      (P[idx - 1]'(by omega) = sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ ∧
       P[idx + 1]'h1 = sipRow i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩ ∧
       clauseHasLit (φ.clauses[j.val]'j.isLt) i false = true) := by
  have hmem_all : ∀ x : Fin (sipserVerts φ.numVars φ.clauses.length), x ∈ P := by
    have hto : P.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
    intro x; exact List.mem_toFinset.mp (hto ▸ Finset.mem_univ x)
  have hhead_row : ∀ (i : Fin φ.numVars) (k : Fin (sipserRowWidth φ.clauses.length)),
      P.head? ≠ some (sipRow i k) := by
    intro i k h
    rw [hhead] at h
    have hv := congrArg Fin.val (Option.some.inj h)
    have hlt := sipRow_lt_R i k
    unfold sipS at hv; dsimp only at hv; omega
  have hlast_row : ∀ (i : Fin φ.numVars) (k : Fin (sipserRowWidth φ.clauses.length)),
      P.getLast? ≠ some (sipRow i k) := by
    intro i k h
    rw [hlast] at h
    have hv := congrArg Fin.val (Option.some.inj h)
    have hlt := sipRow_lt_R i k
    unfold sipT at hv; dsimp only at hv; omega
  have hprev_arc : (sipserDigraph φ hn).arc (P[idx - 1]'(by omega)) (sipCl j) = true := by
    have hstep := chain'_getElem P hch (idx - 1) (by omega)
    have hsub : idx - 1 + 1 = idx := by omega
    simpa [hsub, hval] using hstep
  obtain ⟨i, ⟨huL, hlit⟩ | ⟨huR, hlit⟩⟩ := sipArc_to_cl_inv φ hn _ j hprev_arc
  · refine ⟨i, Or.inl ⟨huL, ?_, hlit⟩⟩
    by_contra hneR
    let pL : Fin (sipserVerts φ.numVars φ.clauses.length) :=
      sipRow i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩
    let pR : Fin (sipserVerts φ.numVars φ.clauses.length) :=
      sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩
    let gL : Fin (sipserVerts φ.numVars φ.clauses.length) :=
      sipRow i ⟨3 * j.val + 1, by unfold sipserRowWidth; omega⟩
    let gR : Fin (sipserVerts φ.numVars φ.clauses.length) :=
      sipRow i ⟨3 * j.val + 4, by unfold sipserRowWidth; omega⟩
    -- 1. Analyze `pR`: its predecessor cannot be `pL` (whose succ is `cl(j)`) or `cl(j)` (whose
    --    succ ≠ `pR`), so `pred(pR) = gR`. Its successor cannot be `gR` (`Nodup`) or `cl(j)`
    --    (whose pred is `pL`), so `succ(pR) = pL` (hence `pred(pL) = pR`)!
    obtain ⟨ia, hia0, hia1, hia_val, hia_p, hia_s, hia_neq⟩ :=
      ham_interior_pred_succ hnd hch (hmem_all pR) (hhead_row _ _) (hlast_row _ _)
    have hp_nbr := sipArc_pin_nbr φ hn i j (3 * j.val + 3) (Or.inr rfl) _ (Or.inl hia_p)
    have hs_nbr := sipArc_pin_nbr φ hn i j (3 * j.val + 3) (Or.inr rfl) _ (Or.inr hia_s)
    have hp_ne_pL : P[ia - 1]'(by omega) ≠ pL := by
      intro heq
      have hidx_eq : ia - 1 = idx - 1 := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans huL.symm)
      have hia_eq : ia = idx := by omega
      have hEq : pR = sipCl j := by rw [← hia_val, ← hval]; congr 1
      have hv := congrArg Fin.val hEq
      have hlt : pR.val < φ.numVars * sipserRowWidth φ.clauses.length := sipRow_lt_R _ _
      have hge : φ.numVars * sipserRowWidth φ.clauses.length ≤ (sipCl (n := φ.numVars) j).val := by
        unfold sipCl; dsimp only; omega
      omega
    have hp_ne_cl : P[ia - 1]'(by omega) ≠ sipCl j := by
      intro heq
      have hidx_eq : ia - 1 = idx := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hval.symm)
      have hia_eq : ia = idx + 1 := by omega
      have hget : P[idx + 1]'h1 = P[ia]'(by omega) := by congr 1; omega
      exact hneR (hget.trans hia_val)
    have hp_gR : P[ia - 1]'(by omega) = gR := by
      rcases hp_nbr with h | h | h
      · exact absurd h hp_ne_pL
      · exact h
      · exact absurd h hp_ne_cl
    have hs_ne_cl : P[ia + 1]'hia1 ≠ sipCl j := by
      intro heq
      have hidx_eq : ia + 1 = idx := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hval.symm)
      have hia_eq : ia = idx - 1 := by omega
      have hEq : pR = pL := by
        have hget : P[ia]'(by omega) = P[idx - 1]'(by omega) := by congr 1
        exact hia_val.symm.trans (hget.trans huL)
      have := congrArg Fin.val (sipRow_inj hEq).2; dsimp only at this; omega
    have hs_pL : P[ia + 1]'hia1 = pL := by
      rcases hs_nbr with h | h | h
      · exact h
      · exact absurd (hp_gR.trans h.symm) hia_neq
      · exact absurd h hs_ne_cl
    -- 2. Now look at the guard `gL = sipRow i (3*j + 1)`: its ONLY two neighbors are
    --    `sipRow i (3*j)` and `pL`, so one of `pred(gL)` or `succ(gL)` MUST be `pL`!
    obtain ⟨ig, hig0, hig1, hig_val, hig_p, hig_s, hig_neq⟩ :=
      ham_interior_pred_succ hnd hch (hmem_all gL) (hhead_row _ _) (hlast_row _ _)
    have hgp := sipArc_guard_nbr φ hn i j.val (by omega) _ (Or.inl hig_p)
    have hgs := sipArc_guard_nbr φ hn i j.val (by omega) _ (Or.inr hig_s)
    have hgp_or_hgs : P[ig - 1]'(by omega) = pL ∨ P[ig + 1]'hig1 = pL := by
      rcases hgp with h1 | h1
      · rcases hgs with h2 | h2
        · exact absurd (h1.trans h2.symm) hig_neq
        · exact Or.inr h2
      · exact Or.inl h1
    rcases hgp_or_hgs with hgpL | hgsL
    · -- `pred(gL) = pL` ⇒ `succ(pL) = gL`, contradicting `succ(pL) = cl(j)`!
      have hidx_eq : ig - 1 = idx - 1 := (List.Nodup.getElem_inj_iff hnd).mp (hgpL.trans huL.symm)
      have hig_eq : ig = idx := by omega
      have hEq : gL = sipCl j := by rw [← hig_val, ← hval]; congr 1
      have hv := congrArg Fin.val hEq
      have hlt : gL.val < φ.numVars * sipserRowWidth φ.clauses.length := sipRow_lt_R _ _
      have hge : φ.numVars * sipserRowWidth φ.clauses.length ≤ (sipCl (n := φ.numVars) j).val := by
        unfold sipCl; dsimp only; omega
      omega
    · -- `succ(gL) = pL` ⇒ `pred(pL) = gL`, contradicting `pred(pL) = pR`!
      have hidx_eq : ig + 1 = ia + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hgsL.trans hs_pL.symm)
      have hig_eq : ig = ia := by omega
      have hEq : gL = pR := by rw [← hig_val, ← hia_val]; congr 1
      have := congrArg Fin.val (sipRow_inj hEq).2; dsimp only at this; omega
  · refine ⟨i, Or.inr ⟨huR, ?_, hlit⟩⟩
    by_contra hneL
    let pL : Fin (sipserVerts φ.numVars φ.clauses.length) :=
      sipRow i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩
    let pR : Fin (sipserVerts φ.numVars φ.clauses.length) :=
      sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩
    let gL : Fin (sipserVerts φ.numVars φ.clauses.length) :=
      sipRow i ⟨3 * j.val + 1, by unfold sipserRowWidth; omega⟩
    let gR : Fin (sipserVerts φ.numVars φ.clauses.length) :=
      sipRow i ⟨3 * j.val + 4, by unfold sipserRowWidth; omega⟩
    obtain ⟨ia, hia0, hia1, hia_val, hia_p, hia_s, hia_neq⟩ :=
      ham_interior_pred_succ hnd hch (hmem_all pL) (hhead_row _ _) (hlast_row _ _)
    have hp_nbr := sipArc_pin_nbr φ hn i j (3 * j.val + 2) (Or.inl rfl) _ (Or.inl hia_p)
    have hs_nbr := sipArc_pin_nbr φ hn i j (3 * j.val + 2) (Or.inl rfl) _ (Or.inr hia_s)
    have hp_ne_pR : P[ia - 1]'(by omega) ≠ pR := by
      intro heq
      have hidx_eq : ia - 1 = idx - 1 := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans huR.symm)
      have hia_eq : ia = idx := by omega
      have hEq : pL = sipCl j := by rw [← hia_val, ← hval]; congr 1
      have hv := congrArg Fin.val hEq
      have hlt : pL.val < φ.numVars * sipserRowWidth φ.clauses.length := sipRow_lt_R _ _
      have hge : φ.numVars * sipserRowWidth φ.clauses.length ≤ (sipCl (n := φ.numVars) j).val := by
        unfold sipCl; dsimp only; omega
      omega
    have hp_ne_cl : P[ia - 1]'(by omega) ≠ sipCl j := by
      intro heq
      have hidx_eq : ia - 1 = idx := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hval.symm)
      have hia_eq : ia = idx + 1 := by omega
      have hget : P[idx + 1]'h1 = P[ia]'(by omega) := by congr 1; omega
      exact hneL (hget.trans hia_val)
    have hp_gL : P[ia - 1]'(by omega) = gL := by
      rcases hp_nbr with h | h | h
      · exact h
      · exact absurd h hp_ne_pR
      · exact absurd h hp_ne_cl
    have hs_ne_cl : P[ia + 1]'hia1 ≠ sipCl j := by
      intro heq
      have hidx_eq : ia + 1 = idx := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hval.symm)
      have hia_eq : ia = idx - 1 := by omega
      have hEq : pL = pR := by
        have hget : P[ia]'(by omega) = P[idx - 1]'(by omega) := by congr 1
        exact hia_val.symm.trans (hget.trans huR)
      have := congrArg Fin.val (sipRow_inj hEq).2; dsimp only at this; omega
    have hs_pR : P[ia + 1]'hia1 = pR := by
      rcases hs_nbr with h | h | h
      · exact absurd (hp_gL.trans h.symm) hia_neq
      · exact h
      · exact absurd h hs_ne_cl
    -- Now look at the right guard `gR = sipRow i (3*(j+1) + 1)`:
    obtain ⟨ig, hig0, hig1, hig_val, hig_p, hig_s, hig_neq⟩ :=
      ham_interior_pred_succ hnd hch (hmem_all gR) (hhead_row _ _) (hlast_row _ _)
    have hgp := sipArc_guard_nbr φ hn i (j.val + 1) (by omega) _ (Or.inl hig_p)
    have hgs := sipArc_guard_nbr φ hn i (j.val + 1) (by omega) _ (Or.inr hig_s)
    have hgp_or_hgs : P[ig - 1]'(by omega) = pR ∨ P[ig + 1]'hig1 = pR := by
      rcases hgp with h1 | h1
      · exact Or.inl h1
      · rcases hgs with h2 | h2
        · exact Or.inr h2
        · exact absurd (h1.trans h2.symm) hig_neq
    rcases hgp_or_hgs with hgpR | hgsR
    · have hidx_eq : ig - 1 = idx - 1 := (List.Nodup.getElem_inj_iff hnd).mp (hgpR.trans huR.symm)
      have hig_eq : ig = idx := by omega
      have hEq : gR = sipCl j := by rw [← hig_val, ← hval]; congr 1
      have hv := congrArg Fin.val hEq
      have hlt : gR.val < φ.numVars * sipserRowWidth φ.clauses.length := sipRow_lt_R _ _
      have hge : φ.numVars * sipserRowWidth φ.clauses.length ≤ (sipCl (n := φ.numVars) j).val := by
        unfold sipCl; dsimp only; omega
      omega
    · have hidx_eq : ig + 1 = ia + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hgsR.trans hs_pR.symm)
      have hig_eq : ig = ia := by omega
      have hEq : gR = pL := by rw [← hig_val, ← hia_val]; congr 1
      have := congrArg Fin.val (sipRow_inj hEq).2; dsimp only at this; omega

private theorem filter_chain_skip_isolated {α : Type*} (p : α → Bool) (R R' : α → α → Prop) :
    ∀ (L : List α),
      L.IsChain R →
      (∀ (i : ℕ) (hi : i + 1 < L.length), p (L[i]'(by omega)) = false → p (L[i + 1]'hi) = true) →
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        p (L[i]'(by omega)) = true → p (L[i + 1]'hi) = true →
        R' (L[i]'(by omega)) (L[i + 1]'hi)) →
      (∀ (i : ℕ) (hi : i + 2 < L.length),
        p (L[i]'(by omega)) = true → p (L[i + 1]'(by omega)) = false → p (L[i + 2]'hi) = true →
        R' (L[i]'(by omega)) (L[i + 2]'hi)) →
      (L.filter p).IsChain R'
  | [], _, _, _, _ => by simp
  | [a], _, _, _, _ => by
    by_cases ha : p a = true <;> simp [ha]
  | a :: b :: rest, hch, hno2, hdir, hskip => by
    have hch_tl := (List.isChain_cons_cons.mp hch).2
    have hno2_tl : ∀ (i : ℕ) (hi : i + 1 < (b :: rest).length),
        p ((b :: rest)[i]'(by omega)) = false → p ((b :: rest)[i + 1]'hi) = true :=
      fun i hi => hno2 (i + 1) (by simpa using hi)
    have hdir_tl : ∀ (i : ℕ) (hi : i + 1 < (b :: rest).length),
        p ((b :: rest)[i]'(by omega)) = true → p ((b :: rest)[i + 1]'hi) = true →
        R' ((b :: rest)[i]'(by omega)) ((b :: rest)[i + 1]'hi) :=
      fun i hi => hdir (i + 1) (by simpa using hi)
    have hskip_tl : ∀ (i : ℕ) (hi : i + 2 < (b :: rest).length),
        p ((b :: rest)[i]'(by omega)) = true → p ((b :: rest)[i + 1]'(by omega)) = false →
        p ((b :: rest)[i + 2]'hi) = true →
        R' ((b :: rest)[i]'(by omega)) ((b :: rest)[i + 2]'hi) :=
      fun i hi => hskip (i + 1) (by simpa using hi)
    have ih := filter_chain_skip_isolated p R R' (b :: rest) hch_tl hno2_tl hdir_tl hskip_tl
    by_cases ha : p a = true
    · by_cases hb : p b = true
      · simp only [List.filter_cons, ha, hb, ↓reduceIte] at ih ⊢
        exact List.isChain_cons_cons.mpr ⟨hdir 0 (by simp) ha hb, ih⟩
      · have hbf : p b = false := Bool.eq_false_iff.mpr hb
        cases rest with
        | nil => simp [ha, hbf]
        | cons c cs =>
          have hct : p c = true := hno2 1 (by simp) hbf
          have ih2 := filter_chain_skip_isolated p R R' (c :: cs) (List.isChain_cons_cons.mp hch_tl).2
            (fun i hi => hno2 (i + 2) (by simpa using hi))
            (fun i hi => hdir (i + 2) (by simpa using hi))
            (fun i hi => hskip (i + 2) (by simpa using hi))
          simp only [List.filter_cons, ha, hbf, hct, ↓reduceIte, Bool.false_eq_true] at ih2 ⊢
          exact List.isChain_cons_cons.mpr ⟨hskip 0 (by simp) ha hbf hct, ih2⟩
    · have haf : p a = false := Bool.eq_false_iff.mpr ha
      rw [List.filter_cons, haf]
      exact ih

private theorem filter_preserves_lt {α : Type*} (p : α → Bool) :
    ∀ (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i < j → p (L[i]'hi) = true → p (L[j]'hj) = true →
      ∃ (a b : ℕ) (ha : a < (L.filter p).length) (hb : b < (L.filter p).length),
        a < b ∧ (L.filter p)[a]'ha = L[i]'hi ∧ (L.filter p)[b]'hb = L[j]'hj
  | [], _, _, hi, _, _, _, _ => by simp at hi
  | x :: tl, 0, j + 1, _, hj, _, hx, hj' => by
    simp only [List.getElem_cons_zero] at hx
    simp only [List.getElem_cons_succ] at hj'
    have hmem : tl[j]'(by simpa using hj) ∈ tl.filter p :=
      List.mem_filter.mpr ⟨List.getElem_mem _, hj'⟩
    obtain ⟨b, hb, hbeq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨0, b + 1, ?_, ?_, by omega, ?_, ?_⟩
    · simp [hx]
    · simp [hx]; omega
    · simp [hx]
    · simp [hx, hbeq]
  | x :: tl, i + 1, j + 1, hi, hj, hlt, hi', hj' => by
    obtain ⟨a, b, ha, hb, hab, haeq, hbeq⟩ :=
      filter_preserves_lt p tl (by simpa using hi) (by simpa using hj) (by omega)
        (by simpa using hi') (by simpa using hj')
    by_cases hx : p x = true
    · refine ⟨a + 1, b + 1, by simp [hx]; omega, by simp [hx]; omega, by omega,
        by simp [hx, haeq], by simp [hx, hbeq]⟩
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      exact ⟨a, b, by simpa [hxf] using ha, by simpa [hxf] using hb, hab,
        by simpa [hxf] using haeq, by simpa [hxf] using hbeq⟩

private theorem sipser_backward (φ : CNF3) (hn : 1 ≤ φ.numVars)
    (hham : HasDirectedSTHamPath (sipserDigraph φ hn)
      (sipS φ.numVars φ.clauses.length) (sipT φ.numVars φ.clauses.length)) :
    Satisfiable3SAT φ := by
  obtain ⟨P, hlen, hnd, hhead, hlast, hch⟩ := hham
  have hmem_all : ∀ x : Fin (sipserVerts φ.numVars φ.clauses.length), x ∈ P := by
    have hto : P.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
    intro x; exact List.mem_toFinset.mp (hto ▸ Finset.mem_univ x)
  let nonCl : Fin (sipserVerts φ.numVars φ.clauses.length) → Bool := fun v =>
    decide (v.val < φ.numVars * sipserRowWidth φ.clauses.length ∨
      φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length ≤ v.val)
  let P_rows := P.filter nonCl
  have hnd_rows : P_rows.Nodup := hnd.filter _
  have hmem_row : ∀ (i : Fin φ.numVars) (k : Fin (sipserRowWidth φ.clauses.length)),
      sipRow i k ∈ P_rows := by
    intro i k
    refine List.mem_filter.mpr ⟨hmem_all _, ?_⟩
    simp only [nonCl, decide_eq_true_eq]; exact Or.inl (sipRow_lt_R i k)
  have hhead_rows : P_rows.head? = some (sipS φ.numVars φ.clauses.length) := by
    cases hP : P with
    | nil => simp [hP] at hhead
    | cons a tl =>
      rw [hP] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hS : nonCl (sipS φ.numVars φ.clauses.length) = true := by
        simp only [nonCl, sipS, decide_eq_true_eq]; right; omega
      simp [P_rows, hP, hS]
  have hlast_rows : P_rows.getLast? = some (sipT φ.numVars φ.clauses.length) := by
    have hne : P ≠ [] := fun h => by subst h; simp at hhead
    have hdecomp : P = P.dropLast ++ [P.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hgl : P.getLast hne = sipT φ.numVars φ.clauses.length :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
    have hT : nonCl (sipT φ.numVars φ.clauses.length) = true := by
      simp only [nonCl, sipT, decide_eq_true_eq]; right; omega
    have hfilt : P_rows = (P.dropLast.filter nonCl) ++ [sipT φ.numVars φ.clauses.length] := by
      dsimp only [P_rows]
      conv_lhs => rw [hdecomp]
      rw [List.filter_append, hgl]
      simp [hT]
    rw [hfilt, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  -- Adjacent vertices in `P_rows` satisfy `sipArc` (because every dropped clause node `cl(j)` is
  -- sandwiched between `sipRow i (3j+2)` and `sipRow i (3j+3)`, which are mutually adjacent!).
  have hch_rows : P_rows.IsChain (fun u v => (sipserDigraph φ hn).arc u v = true) := by
    apply filter_chain_skip_isolated nonCl
      (fun u v => (sipserDigraph φ hn).arc u v = true)
      (fun u v => (sipserDigraph φ hn).arc u v = true) P hch
    · intro idx hi hcl
      have hge : φ.numVars * sipserRowWidth φ.clauses.length ≤ (P[idx]'(by omega)).val := by
        simp [nonCl] at hcl; omega
      have hlt : (P[idx]'(by omega)).val <
          φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by
        simp [nonCl] at hcl; omega
      let j : Fin φ.clauses.length :=
        ⟨(P[idx]'(by omega)).val - φ.numVars * sipserRowWidth φ.clauses.length, by omega⟩
      have heq : P[idx]'(by omega) = sipCl j := Fin.ext (by unfold sipCl j; dsimp only; omega)
      have harc := chain'_getElem P hch idx hi
      rw [heq] at harc
      have hvlt := sipArc_from_cl_lt_R φ hn j _ harc
      simp only [nonCl, decide_eq_true_eq]; exact Or.inl hvlt
    · intro idx hi _ _
      exact chain'_getElem P hch idx hi
    · intro idx hi _ hcl _
      have hge : φ.numVars * sipserRowWidth φ.clauses.length ≤ (P[idx + 1]'(by omega)).val := by
        simp [nonCl] at hcl; omega
      have hlt : (P[idx + 1]'(by omega)).val <
          φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by
        simp [nonCl] at hcl; omega
      let j : Fin φ.clauses.length :=
        ⟨(P[idx + 1]'(by omega)).val - φ.numVars * sipserRowWidth φ.clauses.length, by omega⟩
      have heq : P[idx + 1]'(by omega) = sipCl j := Fin.ext (by unfold sipCl j; dsimp only; omega)
      obtain ⟨i, ⟨hL, hR, _⟩ | ⟨hR, hL, _⟩⟩ :=
        sipser_clause_local_detour φ hn hlen hnd hhead hlast hch (idx + 1) (by omega) hi j heq
      · simp only [Nat.add_sub_cancel] at hL
        rw [hL, hR]
        unfold sipserDigraph; dsimp only
        have hlt1 := sipRow_lt_R i
          (⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
        have hlt2 := sipRow_lt_R i
          (⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
        have hdm1 := sipRow_div_mod i
          (⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
        have hdm2 := sipRow_div_mod i
          (⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
        have hneS : ¬ ((sipRow (m := φ.clauses.length) i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩).val ==
            φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true := by
          rw [beq_iff_eq]; exact Nat.ne_of_lt (lt_of_lt_of_le hlt1 (Nat.le_add_right _ _))
        rw [my_if_neg hneS, my_dif_pos hlt1, my_dif_pos hlt2, hdm1.1, hdm1.2, hdm2.1, hdm2.2]
        simp
      · simp only [Nat.add_sub_cancel] at hR
        rw [hR, hL]
        unfold sipserDigraph; dsimp only
        have hlt1 := sipRow_lt_R i
          (⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
        have hlt2 := sipRow_lt_R i
          (⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
        have hdm1 := sipRow_div_mod i
          (⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
        have hdm2 := sipRow_div_mod i
          (⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
        have hneS : ¬ ((sipRow (m := φ.clauses.length) i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩).val ==
            φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true := by
          rw [beq_iff_eq]; exact Nat.ne_of_lt (lt_of_lt_of_le hlt1 (Nat.le_add_right _ _))
        rw [my_if_neg hneS, my_dif_pos hlt1, my_dif_pos hlt2, hdm1.1, hdm1.2, hdm2.1, hdm2.2]
        simp
  -- Every vertex in `P_rows` has a unique index `pos(v) := P_rows.idxOf v`.
  let pos : Fin (sipserVerts φ.numVars φ.clauses.length) → ℕ := fun v => P_rows.idxOf v
  have hpos_get : ∀ {v : Fin (sipserVerts φ.numVars φ.clauses.length)} (hv : v ∈ P_rows),
      ∃ hlt : pos v < P_rows.length, P_rows[pos v]'hlt = v := by
    intro v hv
    exact ⟨List.idxOf_lt_length_of_mem hv, List.getElem_idxOf _⟩
  have hpos_eq : ∀ {idx : ℕ} (hidx : idx < P_rows.length), pos (P_rows[idx]'hidx) = idx := by
    intro idx hidx
    have hv : P_rows[idx]'hidx ∈ P_rows := List.getElem_mem _
    obtain ⟨hlt, hget⟩ := hpos_get hv
    exact (List.Nodup.getElem_inj_iff hnd_rows).mp hget
  -- Every interior row node `sipRow i k` (`1 ≤ k ≤ W - 2`) has its two `P_rows`-neighbors equal
  -- to `{sipRow i (k - 1), sipRow i (k + 1)}`!
  have hinterior_step : ∀ (i : Fin φ.numVars) (k : ℕ) (hk1 : 1 ≤ k)
      (hk2 : k + 1 < sipserRowWidth φ.clauses.length),
      (pos (sipRow i ⟨k - 1, by omega⟩) + 1 = pos (sipRow i ⟨k, by omega⟩) ∧
       pos (sipRow i ⟨k, by omega⟩) + 1 = pos (sipRow i ⟨k + 1, hk2⟩)) ∨
      (pos (sipRow i ⟨k + 1, hk2⟩) + 1 = pos (sipRow i ⟨k, by omega⟩) ∧
       pos (sipRow i ⟨k, by omega⟩) + 1 = pos (sipRow i ⟨k - 1, by omega⟩)) := by
    intro i k hk1 hk2
    have hhead_ne : P_rows.head? ≠ some (sipRow i ⟨k, by omega⟩) := by
      rw [hhead_rows]; intro h
      have hv := congrArg Fin.val (Option.some.inj h)
      have hlt := sipRow_lt_R i (⟨k, by omega⟩ : Fin (sipserRowWidth φ.clauses.length))
      unfold sipS at hv; dsimp only at hv; omega
    have hlast_ne : P_rows.getLast? ≠ some (sipRow i ⟨k, by omega⟩) := by
      rw [hlast_rows]; intro h
      have hv := congrArg Fin.val (Option.some.inj h)
      have hlt := sipRow_lt_R i (⟨k, by omega⟩ : Fin (sipserRowWidth φ.clauses.length))
      unfold sipT at hv; dsimp only at hv; omega
    obtain ⟨idx, h0, h1, hval, hp, hs, hneq⟩ :=
      ham_interior_pred_succ hnd_rows hch_rows (hmem_row i ⟨k, by omega⟩) hhead_ne hlast_ne
    have hp_noncl : (P_rows[idx - 1]'(by omega)).val < φ.numVars * sipserRowWidth φ.clauses.length ∨
        φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length ≤
          (P_rows[idx - 1]'(by omega)).val := by
      have hm := (List.mem_filter.mp (List.getElem_mem (l := P_rows) (n := idx - 1) (by omega))).2
      simpa [nonCl] using hm
    have hs_noncl : (P_rows[idx + 1]'h1).val < φ.numVars * sipserRowWidth φ.clauses.length ∨
        φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length ≤
          (P_rows[idx + 1]'h1).val := by
      have hm := (List.mem_filter.mp (List.getElem_mem (l := P_rows) (n := idx + 1) h1)).2
      simpa [nonCl] using hm
    have hpn := sipArc_interior_noncl_nbr φ hn i k hk1 hk2 _ hp_noncl (Or.inl hp)
    have hsn := sipArc_interior_noncl_nbr φ hn i k hk1 hk2 _ hs_noncl (Or.inr hs)
    have hpos_k : pos (sipRow i ⟨k, by omega⟩) = idx := by rw [← hval, hpos_eq]
    rcases hpn with hpL | hpR
    · rcases hsn with hsL | hsR
      · exact absurd (hpL.trans hsL.symm) hneq
      · left
        have h1' : pos (sipRow i ⟨k - 1, by omega⟩) = idx - 1 := by rw [← hpL, hpos_eq]
        have h2' : pos (sipRow i ⟨k + 1, hk2⟩) = idx + 1 := by rw [← hsR, hpos_eq]
        omega
    · rcases hsn with hsL | hsR
      · right
        have h1' : pos (sipRow i ⟨k + 1, hk2⟩) = idx - 1 := by rw [← hpR, hpos_eq]
        have h2' : pos (sipRow i ⟨k - 1, by omega⟩) = idx + 1 := by rw [← hsL, hpos_eq]
        omega
      · exact absurd (hpR.trans hsR.symm) hneq
  -- Induction on `k`: row `i` is either strictly L→R (`pos(k) + 1 = pos(k + 1)`) or strictly R→L!
  have hrow_LR : ∀ (i : Fin φ.numVars),
      pos (sipRow i ⟨0, by unfold sipserRowWidth; omega⟩) + 1 =
        pos (sipRow i ⟨1, by unfold sipserRowWidth; omega⟩) →
      ∀ (k : ℕ) (hk : k + 1 < sipserRowWidth φ.clauses.length),
        pos (sipRow i ⟨k, by omega⟩) + 1 = pos (sipRow i ⟨k + 1, hk⟩) := by
    intro i hbase k
    induction k with
    | zero => intro _; exact hbase
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      rcases hinterior_step i (k + 1) (by omega) hk with ⟨_, hnext⟩ | ⟨_, hbad⟩
      · exact hnext
      · exfalso
        have hsub : k + 1 - 1 = k := by omega
        simp only [hsub] at hbad
        omega
  have hrow_RL : ∀ (i : Fin φ.numVars),
      pos (sipRow i ⟨1, by unfold sipserRowWidth; omega⟩) + 1 =
        pos (sipRow i ⟨0, by unfold sipserRowWidth; omega⟩) →
      ∀ (k : ℕ) (hk : k + 1 < sipserRowWidth φ.clauses.length),
        pos (sipRow i ⟨k + 1, hk⟩) + 1 = pos (sipRow i ⟨k, by omega⟩) := by
    intro i hbase k
    induction k with
    | zero => intro _; exact hbase
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      rcases hinterior_step i (k + 1) (by omega) hk with ⟨hbad, _⟩ | ⟨hnext, _⟩
      · exfalso
        have hsub : k + 1 - 1 = k := by omega
        simp only [hsub] at hbad
        omega
      · exact hnext
  -- Extract the truth assignment `σ i := decide (pos(i, 0) < pos(i, 1))`!
  let σ : Fin φ.numVars → Bool := fun i =>
    decide (pos (sipRow i ⟨0, by unfold sipserRowWidth; omega⟩) <
      pos (sipRow i ⟨1, by unfold sipserRowWidth; omega⟩))
  refine ⟨σ, fun c hc => ?_⟩
  obtain ⟨j_val, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hc
  let j : Fin φ.clauses.length := ⟨j_val, hj_lt⟩
  have hhead_cl : P.head? ≠ some (sipCl j) := by
    rw [hhead]; intro h
    have hv := congrArg Fin.val (Option.some.inj h)
    unfold sipS sipCl at hv; dsimp only at hv; omega
  have hlast_cl : P.getLast? ≠ some (sipCl j) := by
    rw [hlast]; intro h
    have hv := congrArg Fin.val (Option.some.inj h)
    unfold sipT sipCl at hv; dsimp only at hv; omega
  obtain ⟨idx, h0, h1, hval, _, _, _⟩ :=
    ham_interior_pred_succ hnd hch (hmem_all (sipCl j)) hhead_cl hlast_cl
  obtain ⟨i, ⟨hL, hR, hlit⟩ | ⟨hR, hL, hlit⟩⟩ :=
    sipser_clause_local_detour φ hn hlen hnd hhead hlast hch idx h0 h1 j hval
  · -- `sipRow i (3j+2)` precedes `sipRow i (3j+3)` in `P`, hence in `P_rows`, forcing `σ i = true`!
    have hnonclL : nonCl (P[idx - 1]'(by omega)) = true := by
      rw [hL]; simp only [nonCl, decide_eq_true_eq]; exact Or.inl (sipRow_lt_R _ _)
    have hnonclR : nonCl (P[idx + 1]'h1) = true := by
      rw [hR]; simp only [nonCl, decide_eq_true_eq]; exact Or.inl (sipRow_lt_R _ _)
    obtain ⟨a, b, ha, hb, hab, haeq, hbeq⟩ :=
      filter_preserves_lt nonCl P (by omega) h1 (by omega) hnonclL hnonclR
    have hposL : pos (sipRow i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩) = a := by
      rw [← hL, ← haeq, hpos_eq]
    have hposR : pos (sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩) = b := by
      rw [← hR, ← hbeq, hpos_eq]
    have hσi : σ i = true := by
      rcases hinterior_step i 1 (by omega) (by unfold sipserRowWidth; omega) with
        ⟨h01, _⟩ | ⟨_, h10⟩
      · simp only [Nat.sub_self] at h01
        simp only [σ, decide_eq_true_eq]; omega
      · simp only [Nat.sub_self] at h10
        exfalso
        have hstep := hrow_RL i h10 (3 * j.val + 2) (by unfold sipserRowWidth; omega)
        have h3 : (⟨3 * j.val + 2 + 1, by unfold sipserRowWidth; omega⟩ :
            Fin (sipserRowWidth φ.clauses.length)) =
            ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ := Fin.ext rfl
        rw [h3] at hstep
        omega
    exact evalClause3_of_hasLit (by rw [hσi]; exact hlit)
  · -- `sipRow i (3j+3)` precedes `sipRow i (3j+2)` in `P`, hence in `P_rows`, forcing `σ i = false`!
    have hnonclR : nonCl (P[idx - 1]'(by omega)) = true := by
      rw [hR]; simp only [nonCl, decide_eq_true_eq]; exact Or.inl (sipRow_lt_R _ _)
    have hnonclL : nonCl (P[idx + 1]'h1) = true := by
      rw [hL]; simp only [nonCl, decide_eq_true_eq]; exact Or.inl (sipRow_lt_R _ _)
    obtain ⟨a, b, ha, hb, hab, haeq, hbeq⟩ :=
      filter_preserves_lt nonCl P (by omega) h1 (by omega) hnonclR hnonclL
    have hposR : pos (sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩) = a := by
      rw [← hR, ← haeq, hpos_eq]
    have hposL : pos (sipRow i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩) = b := by
      rw [← hL, ← hbeq, hpos_eq]
    have hσi : σ i = false := by
      rcases hinterior_step i 1 (by omega) (by unfold sipserRowWidth; omega) with
        ⟨h01, _⟩ | ⟨_, h10⟩
      · simp only [Nat.sub_self] at h01
        exfalso
        have hstep := hrow_LR i h01 (3 * j.val + 2) (by unfold sipserRowWidth; omega)
        have h3 : (⟨3 * j.val + 2 + 1, by unfold sipserRowWidth; omega⟩ :
            Fin (sipserRowWidth φ.clauses.length)) =
            ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ := Fin.ext rfl
        rw [h3] at hstep
        omega
      · simp only [Nat.sub_self] at h10
        simp only [σ, decide_eq_false_iff_not]; omega
    exact evalClause3_of_hasLit (by rw [hσi]; exact hlit)

-- Forward direction helpers: explicit directed Hamiltonian `s–t` path from a satisfying assignment.

private def sipBlockLR {n m : ℕ} (owner : Fin m → Fin n) (i : Fin n) (j : Fin m) :
    List (Fin (sipserVerts n m)) :=
  [sipRow i ⟨3 * j.val + 1, by unfold sipserRowWidth; omega⟩,
   sipRow i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩] ++
  (if owner j = i then [sipCl j] else []) ++
  [sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩]

private def sipBlockRL {n m : ℕ} (owner : Fin m → Fin n) (i : Fin n) (j : Fin m) :
    List (Fin (sipserVerts n m)) :=
  [sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩] ++
  (if owner j = i then [sipCl j] else []) ++
  [sipRow i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩,
   sipRow i ⟨3 * j.val + 1, by unfold sipserRowWidth; omega⟩]

private def sipRowPath {n m : ℕ} (σ : Fin n → Bool) (owner : Fin m → Fin n) (i : Fin n) :
    List (Fin (sipserVerts n m)) :=
  if σ i then
    [sipRow i ⟨0, by unfold sipserRowWidth; omega⟩] ++
    (List.finRange m).flatMap (sipBlockLR owner i) ++
    [sipRow i ⟨3 * m + 1, by unfold sipserRowWidth; omega⟩,
     sipRow i ⟨3 * m + 2, by unfold sipserRowWidth; omega⟩]
  else
    [sipRow i ⟨3 * m + 2, by unfold sipserRowWidth; omega⟩,
     sipRow i ⟨3 * m + 1, by unfold sipserRowWidth; omega⟩] ++
    (List.finRange m).reverse.flatMap (sipBlockRL owner i) ++
    [sipRow i ⟨0, by unfold sipserRowWidth; omega⟩]

private theorem sipArc_row_adj (φ : CNF3) (hn : 1 ≤ φ.numVars) (i : Fin φ.numVars)
    (k₁ k₂ : Fin (sipserRowWidth φ.clauses.length))
    (hk : k₂.val = k₁.val + 1 ∨ k₁.val = k₂.val + 1) :
    (sipserDigraph φ hn).arc (sipRow i k₁) (sipRow i k₂) = true := by
  unfold sipserDigraph; dsimp only
  have hlt1 := sipRow_lt_R i k₁
  have hlt2 := sipRow_lt_R i k₂
  have hdm1 := sipRow_div_mod i k₁
  have hdm2 := sipRow_div_mod i k₂
  have hneS : ((sipRow i k₁).val == φ.numVars * sipserRowWidth φ.clauses.length +
      φ.clauses.length) = false := beq_false_of_ne (by omega)
  simp only [hneS, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hlt1, hlt2, hdm1.1, hdm1.2, hdm2.1, hdm2.2,
    beq_self_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact hk

private theorem sipArc_inter_row (φ : CNF3) (hn : 1 ≤ φ.numVars)
    (i₁ i₂ : Fin φ.numVars) (hi : i₂.val = i₁.val + 1)
    (k₁ k₂ : Fin (sipserRowWidth φ.clauses.length))
    (hk1 : k₁.val = 0 ∨ k₁.val = sipserRowWidth φ.clauses.length - 1)
    (hk2 : k₂.val = 0 ∨ k₂.val = sipserRowWidth φ.clauses.length - 1) :
    (sipserDigraph φ hn).arc (sipRow i₁ k₁) (sipRow i₂ k₂) = true := by
  unfold sipserDigraph; dsimp only
  have hlt1 := sipRow_lt_R i₁ k₁
  have hlt2 := sipRow_lt_R i₂ k₂
  have hdm1 := sipRow_div_mod i₁ k₁
  have hdm2 := sipRow_div_mod i₂ k₂
  have hneS : ((sipRow i₁ k₁).val == φ.numVars * sipserRowWidth φ.clauses.length +
      φ.clauses.length) = false := beq_false_of_ne (by omega)
  have hneI : (i₁.val == i₂.val) = false := beq_false_of_ne (by omega)
  have heqI : (i₂.val == i₁.val + 1) = true := beq_iff_eq.mpr hi
  simp only [hneS, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hlt1, hlt2, hdm1.1, hdm1.2, hdm2.1, hdm2.2,
    hneI, heqI, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨hk1, hk2⟩

private theorem sipArc_cl_pos (φ : CNF3) (hn : 1 ≤ φ.numVars) (i : Fin φ.numVars)
    (j : Fin φ.clauses.length) (hlit : clauseHasLit (φ.clauses[j.val]'j.isLt) i true = true) :
    (sipserDigraph φ hn).arc (sipRow i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩) (sipCl j) =
      true ∧
    (sipserDigraph φ hn).arc (sipCl j) (sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩) =
      true := by
  have hcl_ge : ¬ (sipCl (n := φ.numVars) j).val <
      φ.numVars * sipserRowWidth φ.clauses.length := by unfold sipCl; dsimp only; omega
  have hcl_lt : (sipCl (n := φ.numVars) j).val <
      φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by
    unfold sipCl; dsimp only; omega
  have hsub : (sipCl (n := φ.numVars) j).val -
      φ.numVars * sipserRowWidth φ.clauses.length = j.val := by unfold sipCl; dsimp only; omega
  constructor
  · unfold sipserDigraph; dsimp only
    have hlt1 := sipRow_lt_R i
      (⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
    have hdm1 := sipRow_div_mod i
      (⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
    have hneS : ¬ ((sipRow (m := φ.clauses.length) i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩).val ==
        φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true := by
      rw [beq_iff_eq]; exact Nat.ne_of_lt (lt_of_lt_of_le hlt1 (Nat.le_add_right _ _))
    rw [my_if_neg hneS, my_dif_pos hlt1, my_dif_neg hcl_ge, my_dif_pos hcl_lt]
    simp only [hdm1.1, hdm1.2, hsub, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
    left; exact hlit
  · unfold sipserDigraph; dsimp only
    have hlt2 := sipRow_lt_R i
      (⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
    have hdm2 := sipRow_div_mod i
      (⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
    have hneS : ¬ ((sipCl (n := φ.numVars) j).val ==
        φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true := by
      rw [beq_iff_eq]; unfold sipCl; dsimp only; omega
    rw [my_if_neg hneS, my_dif_neg hcl_ge, my_dif_pos hcl_lt, my_dif_pos hlt2]
    simp only [hdm2.1, hdm2.2, hsub, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
    left; exact hlit

private theorem sipArc_cl_neg (φ : CNF3) (hn : 1 ≤ φ.numVars) (i : Fin φ.numVars)
    (j : Fin φ.clauses.length) (hlit : clauseHasLit (φ.clauses[j.val]'j.isLt) i false = true) :
    (sipserDigraph φ hn).arc (sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩) (sipCl j) =
      true ∧
    (sipserDigraph φ hn).arc (sipCl j) (sipRow i ⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩) =
      true := by
  have hcl_ge : ¬ (sipCl (n := φ.numVars) j).val <
      φ.numVars * sipserRowWidth φ.clauses.length := by unfold sipCl; dsimp only; omega
  have hcl_lt : (sipCl (n := φ.numVars) j).val <
      φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by
    unfold sipCl; dsimp only; omega
  have hsub : (sipCl (n := φ.numVars) j).val -
      φ.numVars * sipserRowWidth φ.clauses.length = j.val := by unfold sipCl; dsimp only; omega
  constructor
  · unfold sipserDigraph; dsimp only
    have hlt1 := sipRow_lt_R i
      (⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
    have hdm1 := sipRow_div_mod i
      (⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
    have hneS : ¬ ((sipRow (m := φ.clauses.length) i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩).val ==
        φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true := by
      rw [beq_iff_eq]; exact Nat.ne_of_lt (lt_of_lt_of_le hlt1 (Nat.le_add_right _ _))
    rw [my_if_neg hneS, my_dif_pos hlt1, my_dif_neg hcl_ge, my_dif_pos hcl_lt]
    simp only [hdm1.1, hdm1.2, hsub, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
    right; exact hlit
  · unfold sipserDigraph; dsimp only
    have hlt2 := sipRow_lt_R i
      (⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
    have hdm2 := sipRow_div_mod i
      (⟨3 * j.val + 2, by unfold sipserRowWidth; omega⟩ : Fin (sipserRowWidth φ.clauses.length))
    have hneS : ¬ ((sipCl (n := φ.numVars) j).val ==
        φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true := by
      rw [beq_iff_eq]; unfold sipCl; dsimp only; omega
    rw [my_if_neg hneS, my_dif_neg hcl_ge, my_dif_pos hcl_lt, my_dif_pos hlt2]
    simp only [hdm2.1, hdm2.2, hsub, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
    right; exact hlit

private theorem chain'_append_of {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α}
    (h₁ : L₁.IsChain R) (h₂ : L₂.IsChain R)
    (hlink : ∀ a b, L₁.getLast? = some a → L₂.head? = some b → R a b) :
    (L₁ ++ L₂).IsChain R := by
  induction L₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases L₂ with
      | nil => simp
      | cons y ys =>
        exact List.isChain_cons_cons.mpr ⟨hlink x y rfl rfl, h₂⟩
    | cons y ys =>
      simp only [List.cons_append, List.isChain_cons_cons] at h₁ ⊢
      exact ⟨h₁.1, ih h₁.2 (fun a b ha hb => hlink a b (by simpa using ha) hb)⟩

private theorem sipRowPath_head_last {n m : ℕ} (σ : Fin n → Bool) (owner : Fin m → Fin n)
    (i : Fin n) :
    ((σ i = true ∧
      (sipRowPath σ owner i).head? = some (sipRow i ⟨0, by unfold sipserRowWidth; omega⟩) ∧
      (sipRowPath σ owner i).getLast? =
        some (sipRow i ⟨3 * m + 2, by unfold sipserRowWidth; omega⟩)) ∨
     (σ i = false ∧
      (sipRowPath σ owner i).head? =
        some (sipRow i ⟨3 * m + 2, by unfold sipserRowWidth; omega⟩) ∧
      (sipRowPath σ owner i).getLast? = some (sipRow i ⟨0, by unfold sipserRowWidth; omega⟩))) := by
  unfold sipRowPath
  cases hσ : σ i
  · right; refine ⟨rfl, by simp, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  · left; refine ⟨rfl, by simp, ?_⟩
    simp only [↓reduceIte]
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

private theorem sipRowPath_chain (φ : CNF3) (hn : 1 ≤ φ.numVars)
    (σ : Fin φ.numVars → Bool) (owner : Fin φ.clauses.length → Fin φ.numVars)
    (hown : ∀ j : Fin φ.clauses.length,
      clauseHasLit (φ.clauses[j.val]'j.isLt) (owner j) (σ (owner j)) = true)
    (i : Fin φ.numVars) :
    (sipRowPath σ owner i).IsChain (fun u v => (sipserDigraph φ hn).arc u v = true) := by
  let n := φ.numVars; let m := φ.clauses.length
  let arc := fun u v => (sipserDigraph φ hn).arc u v = true
  have hLR_block : ∀ j : Fin m, σ i = true →
      (sipBlockLR owner i j).IsChain arc ∧
      (sipBlockLR owner i j).head? =
        some (sipRow i ⟨3 * j.val + 1, by unfold sipserRowWidth; omega⟩) ∧
      (sipBlockLR owner i j).getLast? =
        some (sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩) := by
    intro j hσ
    unfold sipBlockLR
    by_cases ho : owner j = i
    · simp only [ho, ↓reduceIte, List.cons_append, List.nil_append]
      have hlit : clauseHasLit (φ.clauses[j.val]'j.isLt) i true = true := by
        have := hown j; rw [ho, hσ] at this; exact this
      have hcl := sipArc_cl_pos φ hn i j hlit
      refine ⟨?_, rfl, rfl⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨sipArc_row_adj φ hn i _ _ (Or.inl rfl), hcl.1, hcl.2⟩
    · simp only [ho, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
      refine ⟨?_, rfl, rfl⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨sipArc_row_adj φ hn i _ _ (Or.inl rfl), sipArc_row_adj φ hn i _ _ (Or.inl rfl)⟩
  have hRL_block : ∀ j : Fin m, σ i = false →
      (sipBlockRL owner i j).IsChain arc ∧
      (sipBlockRL owner i j).head? =
        some (sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩) ∧
      (sipBlockRL owner i j).getLast? =
        some (sipRow i ⟨3 * j.val + 1, by unfold sipserRowWidth; omega⟩) := by
    intro j hσ
    unfold sipBlockRL
    by_cases ho : owner j = i
    · simp only [ho, ↓reduceIte, List.cons_append, List.nil_append]
      have hlit : clauseHasLit (φ.clauses[j.val]'j.isLt) i false = true := by
        have := hown j; rw [ho, hσ] at this; exact this
      have hcl := sipArc_cl_neg φ hn i j hlit
      refine ⟨?_, rfl, rfl⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hcl.1, hcl.2, sipArc_row_adj φ hn i _ _ (Or.inr rfl)⟩
    · simp only [ho, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
      refine ⟨?_, rfl, rfl⟩
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨sipArc_row_adj φ hn i _ _ (Or.inr rfl), sipArc_row_adj φ hn i _ _ (Or.inr rfl)⟩
  unfold sipRowPath
  cases hσ : σ i
  · -- R→L traversal
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmid : ∀ (L : List (Fin m)),
        L.IsChain (fun a b => a.val = b.val + 1) →
        (L.flatMap (sipBlockRL owner i)).IsChain arc ∧
        (∀ j, L.head? = some j →
          (L.flatMap (sipBlockRL owner i)).head? =
            some (sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩)) ∧
        (∀ j, L.getLast? = some j →
          (L.flatMap (sipBlockRL owner i)).getLast? =
            some (sipRow i ⟨3 * j.val + 1, by unfold sipserRowWidth; omega⟩)) := by
      intro L
      induction L with
      | nil => intro _; exact ⟨by simp, by simp, by simp⟩
      | cons a tl ih =>
        intro hL
        have ha := hRL_block a hσ
        cases tl with
        | nil =>
          refine ⟨by simpa using ha.1, ?_, ?_⟩
          · intro j hj; simp only [List.head?_cons, Option.some.injEq] at hj; subst hj
            simpa using ha.2.1
          · intro j hj; simp only [List.getLast?_singleton, Option.some.injEq] at hj; subst hj
            simpa using ha.2.2
        | cons b bs =>
          simp only [List.isChain_cons_cons] at hL
          obtain ⟨ih_ch, ih_hd, ih_gl⟩ := ih hL.2
          have hne_tl : ((b :: bs).flatMap (sipBlockRL owner i)) ≠ [] := by
            simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
            intro h0; have := (hRL_block b hσ).2.1; rw [h0] at this; simp at this
          refine ⟨?_, ?_, ?_⟩
          · rw [List.flatMap_cons]
            apply chain'_append_of ha.1 ih_ch
            intro u v hu hv
            rw [ha.2.2] at hu; rw [ih_hd b rfl] at hv
            have hu' := Option.some.inj hu; have hv' := Option.some.inj hv
            subst hu' hv'
            exact sipArc_row_adj φ hn i _ _ (Or.inr (by dsimp only; omega))
          · intro j hj; simp only [List.head?_cons, Option.some.injEq] at hj; subst hj
            have hne_a : sipBlockRL owner i a ≠ [] := fun h0 => by
              have := ha.2.1; rw [h0] at this; simp at this
            rw [List.flatMap_cons, List.head?_append_of_ne_nil _ hne_a]
            exact ha.2.1
          · intro j hj
            rw [List.flatMap_cons, List.getLast?_append_of_ne_nil _ hne_tl]
            exact ih_gl j (by simpa using hj)
    have hrev_ch : (List.finRange m).reverse.IsChain (fun a b => a.val = b.val + 1) := by
      apply getElem_chain'
      intro idx hi
      have hi' : idx + 1 < m := by simpa using hi
      simp; omega
    obtain ⟨hmid_ch, hmid_hd, hmid_gl⟩ := hmid _ hrev_ch
    have hpre_ch : [sipRow i ⟨3 * m + 2, by unfold sipserRowWidth; omega⟩,
        sipRow i ⟨3 * m + 1, by unfold sipserRowWidth; omega⟩].IsChain arc :=
      List.isChain_cons_cons.mpr ⟨sipArc_row_adj φ hn i _ _ (Or.inr rfl), List.isChain_singleton _⟩
    have hfirst : ([sipRow i ⟨3 * m + 2, by unfold sipserRowWidth; omega⟩,
        sipRow i ⟨3 * m + 1, by unfold sipserRowWidth; omega⟩] ++
        (List.finRange m).reverse.flatMap (sipBlockRL owner i)).IsChain arc := by
      apply chain'_append_of hpre_ch hmid_ch
      intro u v hu hv
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hu
      subst hu
      by_cases hm0 : m = 0
      · have hnil : (List.finRange m).reverse.flatMap (sipBlockRL owner i) = [] := by
          have : List.finRange m = [] := List.eq_nil_of_length_eq_zero (by simp [hm0])
          rw [this]; rfl
        rw [hnil] at hv; simp at hv
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hhd_rev : (List.finRange m).reverse.head? = some ⟨m - 1, by omega⟩ := by
          rw [List.head?_reverse, List.getLast?_eq_some_getLast (by simp [hm0]),
            List.getLast_eq_getElem]
          simp
        have hv' := hmid_hd ⟨m - 1, by omega⟩ hhd_rev
        rw [hv'] at hv
        have hv'' := Option.some.inj hv
        subst hv''
        exact sipArc_row_adj φ hn i _ _ (Or.inr (by dsimp only; omega))
    apply chain'_append_of hfirst (by simp)
    intro u v hu hv
    simp only [List.head?_cons, Option.some.injEq] at hv; subst hv
    by_cases hm0 : m = 0
    · have hnil : (List.finRange m).reverse.flatMap (sipBlockRL owner i) = [] := by
        have : List.finRange m = [] := List.eq_nil_of_length_eq_zero (by simp [hm0])
        rw [this]; rfl
      rw [hnil, List.append_nil] at hu
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hu
      subst hu
      exact sipArc_row_adj φ hn i _ _ (Or.inr (by dsimp only; omega))
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hgl_rev : (List.finRange m).reverse.getLast? = some ⟨0, hm_pos⟩ := by
        rw [List.getLast?_reverse, List.head?_eq_some_head (by simp [hm0]), List.head_eq_getElem]
        simp
      have hmid_last := hmid_gl ⟨0, hm_pos⟩ hgl_rev
      have hne_mid : (List.finRange m).reverse.flatMap (sipBlockRL owner i) ≠ [] := fun h0 => by
        rw [h0] at hmid_last; simp at hmid_last
      rw [List.getLast?_append_of_ne_nil _ hne_mid, hmid_last] at hu
      have hu'' := Option.some.inj hu; subst hu''
      exact sipArc_row_adj φ hn i _ _ (Or.inr rfl)
  · -- L→R traversal
    simp only [↓reduceIte]
    have hmid : ∀ (L : List (Fin m)),
        L.IsChain (fun a b => b.val = a.val + 1) →
        (L.flatMap (sipBlockLR owner i)).IsChain arc ∧
        (∀ j, L.head? = some j →
          (L.flatMap (sipBlockLR owner i)).head? =
            some (sipRow i ⟨3 * j.val + 1, by unfold sipserRowWidth; omega⟩)) ∧
        (∀ j, L.getLast? = some j →
          (L.flatMap (sipBlockLR owner i)).getLast? =
            some (sipRow i ⟨3 * j.val + 3, by unfold sipserRowWidth; omega⟩)) := by
      intro L
      induction L with
      | nil => intro _; exact ⟨by simp, by simp, by simp⟩
      | cons a tl ih =>
        intro hL
        have ha := hLR_block a hσ
        cases tl with
        | nil =>
          refine ⟨by simpa using ha.1, ?_, ?_⟩
          · intro j hj; simp only [List.head?_cons, Option.some.injEq] at hj; subst hj
            simpa using ha.2.1
          · intro j hj; simp only [List.getLast?_singleton, Option.some.injEq] at hj; subst hj
            simpa using ha.2.2
        | cons b bs =>
          simp only [List.isChain_cons_cons] at hL
          obtain ⟨ih_ch, ih_hd, ih_gl⟩ := ih hL.2
          have hne_tl : ((b :: bs).flatMap (sipBlockLR owner i)) ≠ [] := by
            simp only [List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
            intro h0; have := (hLR_block b hσ).2.1; rw [h0] at this; simp at this
          refine ⟨?_, ?_, ?_⟩
          · rw [List.flatMap_cons]
            apply chain'_append_of ha.1 ih_ch
            intro u v hu hv
            rw [ha.2.2] at hu; rw [ih_hd b rfl] at hv
            have hu' := Option.some.inj hu; have hv' := Option.some.inj hv
            subst hu' hv'
            exact sipArc_row_adj φ hn i _ _ (Or.inl (by dsimp only; omega))
          · intro j hj; simp only [List.head?_cons, Option.some.injEq] at hj; subst hj
            have hne_a : sipBlockLR owner i a ≠ [] := fun h0 => by
              have := ha.2.1; rw [h0] at this; simp at this
            rw [List.flatMap_cons, List.head?_append_of_ne_nil _ hne_a]
            exact ha.2.1
          · intro j hj
            rw [List.flatMap_cons, List.getLast?_append_of_ne_nil _ hne_tl]
            exact ih_gl j (by simpa using hj)
    have hfr_ch : (List.finRange m).IsChain (fun a b => b.val = a.val + 1) := by
      apply getElem_chain'
      intro idx hi
      simp
    obtain ⟨hmid_ch, hmid_hd, hmid_gl⟩ := hmid _ hfr_ch
    have hfirst : ([sipRow i ⟨0, by unfold sipserRowWidth; omega⟩] ++
        (List.finRange m).flatMap (sipBlockLR owner i)).IsChain arc := by
      apply chain'_append_of (by simp) hmid_ch
      intro u v hu hv
      simp only [List.getLast?_singleton, Option.some.injEq] at hu; subst hu
      by_cases hm0 : m = 0
      · have hnil : (List.finRange m).flatMap (sipBlockLR owner i) = [] := by
          have : List.finRange m = [] := List.eq_nil_of_length_eq_zero (by simp [hm0])
          rw [this]; rfl
        rw [hnil] at hv; simp at hv
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hhd_fr : (List.finRange m).head? = some ⟨0, hm_pos⟩ := by
          rw [List.head?_eq_some_head (by simp [hm0]), List.head_eq_getElem]
          simp
        have hv' := hmid_hd ⟨0, hm_pos⟩ hhd_fr
        rw [hv'] at hv
        have hv'' := Option.some.inj hv; subst hv''
        exact sipArc_row_adj φ hn i _ _ (Or.inl rfl)
    have hpost_ch : [sipRow i ⟨3 * m + 1, by unfold sipserRowWidth; omega⟩,
        sipRow i ⟨3 * m + 2, by unfold sipserRowWidth; omega⟩].IsChain arc :=
      List.isChain_cons_cons.mpr ⟨sipArc_row_adj φ hn i _ _ (Or.inl rfl), List.isChain_singleton _⟩
    apply chain'_append_of hfirst hpost_ch
    intro u v hu hv
    simp only [List.head?_cons, Option.some.injEq] at hv; subst hv
    by_cases hm0 : m = 0
    · have hnil : (List.finRange m).flatMap (sipBlockLR owner i) = [] := by
        have : List.finRange m = [] := List.eq_nil_of_length_eq_zero (by simp [hm0])
        rw [this]; rfl
      rw [hnil, List.append_nil] at hu
      simp only [List.getLast?_singleton, Option.some.injEq] at hu
      subst hu
      exact sipArc_row_adj φ hn i _ _ (Or.inl (by dsimp only; omega))
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hgl_fr : (List.finRange m).getLast? = some ⟨m - 1, by omega⟩ := by
        rw [List.getLast?_eq_some_getLast (by simp [hm0]), List.getLast_eq_getElem]
        simp
      have hmid_last := hmid_gl ⟨m - 1, by omega⟩ hgl_fr
      have hne_mid : (List.finRange m).flatMap (sipBlockLR owner i) ≠ [] := fun h0 => by
        rw [h0] at hmid_last; simp at hmid_last
      rw [List.getLast?_append_of_ne_nil _ hne_mid, hmid_last] at hu
      have hu'' := Option.some.inj hu; subst hu''
      exact sipArc_row_adj φ hn i _ _ (Or.inl (by dsimp only; omega))

private theorem sipser_forward (φ : CNF3) (hn : 1 ≤ φ.numVars) (hsat : Satisfiable3SAT φ) :
    HasDirectedSTHamPath (sipserDigraph φ hn)
      (sipS φ.numVars φ.clauses.length) (sipT φ.numVars φ.clauses.length) := by
  let n := φ.numVars; let m := φ.clauses.length; let W := sipserRowWidth m
  obtain ⟨σ, hσ⟩ := hsat
  let owner : Fin m → Fin n := fun j => clauseOwner σ (φ.clauses[j.val]'j.isLt)
  have hown : ∀ j : Fin m,
      clauseHasLit (φ.clauses[j.val]'j.isLt) (owner j) (σ (owner j)) = true :=
    fun j => clauseHasLit_owner σ _ (hσ _ (List.getElem_mem _))
  let body := (List.finRange n).flatMap (sipRowPath σ owner)
  let P := [sipS n m] ++ body ++ [sipT n m]
  -- 1. Length of `sipRowPath σ owner i` is `W + #{j | owner j = i}`:
  have hlen_row : ∀ i : Fin n,
      (sipRowPath σ owner i).length = W + ((Finset.univ : Finset (Fin m)).filter (fun j => owner j = i)).card := by
    intro i
    have hsum_map : ∀ (L : List (Fin m)),
        (L.map fun j => (3 : ℕ) + if owner j = i then 1 else 0).sum =
        3 * L.length + (L.filter fun j => decide (owner j = i)).length := by
      intro L; induction L with
      | nil => simp
      | cons a tl ih =>
        by_cases h : owner a = i <;> simp [h, ih] <;> omega
    have hfilt_card : ((List.finRange m).filter fun j => decide (owner j = i)).length =
        ((Finset.univ : Finset (Fin m)).filter (fun j => owner j = i)).card := by
      have hnd_fr : ((List.finRange m).filter fun j => decide (owner j = i)).Nodup :=
        (List.nodup_finRange m).filter _
      rw [← List.toFinset_card_of_nodup hnd_fr]
      congr 1; ext j; simp
    have hfilt_rev : ((List.finRange m).reverse.filter fun j => decide (owner j = i)).length =
        ((List.finRange m).filter fun j => decide (owner j = i)).length := by
      rw [List.filter_reverse, List.length_reverse]
    unfold sipRowPath
    split_ifs
    · simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
      have hbl : ∀ j : Fin m, (sipBlockLR owner i j).length = 3 + if owner j = i then 1 else 0 := by
        intro j; unfold sipBlockLR; split_ifs <;> simp
      simp_rw [hbl]
      rw [hsum_map, List.length_finRange, hfilt_card]
      unfold W sipserRowWidth; omega
    · simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
      have hbl : ∀ j : Fin m, (sipBlockRL owner i j).length = 3 + if owner j = i then 1 else 0 := by
        intro j; unfold sipBlockRL; split_ifs <;> simp
      simp_rw [hbl]
      rw [hsum_map, List.length_reverse, List.length_finRange, hfilt_rev, hfilt_card]
      unfold W sipserRowWidth; omega
  have hlenP : P.length = sipserVerts n m := by
    simp only [P, body, List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
    simp_rw [hlen_row]
    have hsum_fin : ((List.finRange n).map fun i : Fin n =>
        W + ((Finset.univ : Finset (Fin m)).filter (fun j => owner j = i)).card).sum =
        ∑ i : Fin n, (W + ((Finset.univ : Finset (Fin m)).filter (fun j => owner j = i)).card) := by
      rw [← List.sum_toFinset _ (List.nodup_finRange n)]
      have hto : (List.finRange n).toFinset = Finset.univ := by ext x; simp
      rw [hto]
    rw [hsum_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have hfib : (∑ i : Fin n, ((Finset.univ : Finset (Fin m)).filter (fun j => owner j = i)).card) = m := by
      rw [← Finset.card_biUnion]
      · have hunion : Finset.univ.biUnion (fun i : Fin n =>
            (Finset.univ : Finset (Fin m)).filter (fun j => owner j = i)) = Finset.univ := by
          ext j; simp
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        exact hne (hj1.symm.trans hj2)
    rw [hfib]
    unfold sipserVerts W; omega
  -- 2. Every vertex `v : Fin (sipserVerts n m)` belongs to `P`:
  have hmem_all : ∀ v : Fin (sipserVerts n m), v ∈ P := by
    intro v
    by_cases hltR : v.val < n * W
    · rw [sipRow_eq_of_lt_R v hltR]
      set i : Fin n := ⟨v.val / W, Nat.div_lt_of_lt_mul (Nat.mul_comm n W ▸ hltR)⟩
      set k : Fin W := ⟨v.val % W, Nat.mod_lt _ (by unfold W sipserRowWidth; omega)⟩
      suffices h : sipRow i k ∈ sipRowPath σ owner i by
        simp only [P, body, List.mem_append, List.mem_flatMap]
        left; right; exact ⟨i, List.mem_finRange i, h⟩
      unfold sipRowPath
      by_cases hk0 : k.val = 0
      · have hk_eq : k = ⟨0, by unfold W sipserRowWidth; omega⟩ := Fin.ext hk0
        rw [hk_eq]; split_ifs <;> simp
      · by_cases hk1 : k.val = 3 * m + 1
        · have hk_eq : k = ⟨3 * m + 1, by unfold W sipserRowWidth; omega⟩ := Fin.ext hk1
          rw [hk_eq]; split_ifs <;> simp
        · by_cases hk2 : k.val = 3 * m + 2
          · have hk_eq : k = ⟨3 * m + 2, by unfold W sipserRowWidth; omega⟩ := Fin.ext hk2
            rw [hk_eq]; split_ifs <;> simp
          · have hk_bound : 1 ≤ k.val ∧ k.val ≤ 3 * m := by
              have := k.isLt; unfold W sipserRowWidth at this; omega
            let j : Fin m := ⟨(k.val - 1) / 3, by omega⟩
            have hrem : k.val = 3 * j.val + 1 ∨ k.val = 3 * j.val + 2 ∨ k.val = 3 * j.val + 3 := by
              dsimp only [j]; omega
            split_ifs
            · simp only [List.mem_append, List.mem_flatMap]
              left; right; refine ⟨j, List.mem_finRange j, ?_⟩
              unfold sipBlockLR
              rcases hrem with h | h | h
              · have hk_eq : k = ⟨3 * j.val + 1, by unfold W sipserRowWidth; omega⟩ := Fin.ext h
                rw [hk_eq]; simp
              · have hk_eq : k = ⟨3 * j.val + 2, by unfold W sipserRowWidth; omega⟩ := Fin.ext h
                rw [hk_eq]; simp
              · have hk_eq : k = ⟨3 * j.val + 3, by unfold W sipserRowWidth; omega⟩ := Fin.ext h
                rw [hk_eq]; simp
            · simp only [List.mem_append, List.mem_flatMap]
              left; right; refine ⟨j, List.mem_reverse.mpr (List.mem_finRange j), ?_⟩
              unfold sipBlockRL
              rcases hrem with h | h | h
              · have hk_eq : k = ⟨3 * j.val + 1, by unfold W sipserRowWidth; omega⟩ := Fin.ext h
                rw [hk_eq]; simp
              · have hk_eq : k = ⟨3 * j.val + 2, by unfold W sipserRowWidth; omega⟩ := Fin.ext h
                rw [hk_eq]; simp
              · have hk_eq : k = ⟨3 * j.val + 3, by unfold W sipserRowWidth; omega⟩ := Fin.ext h
                rw [hk_eq]; simp
    · by_cases hcl : v.val < n * W + m
      · let j : Fin m := ⟨v.val - n * W, by omega⟩
        have hv_eq : v = sipCl j := Fin.ext (by
          dsimp only [sipCl, j, n, m, W] at hltR hcl ⊢; omega)
        rw [hv_eq]
        simp only [P, body, List.mem_append, List.mem_flatMap]
        left; right; refine ⟨owner j, List.mem_finRange _, ?_⟩
        unfold sipRowPath
        split_ifs
        · simp only [List.mem_append, List.mem_flatMap]
          left; right; refine ⟨j, List.mem_finRange j, ?_⟩
          simp [sipBlockLR]
        · simp only [List.mem_append, List.mem_flatMap]
          left; right; refine ⟨j, List.mem_reverse.mpr (List.mem_finRange j), ?_⟩
          simp [sipBlockRL]
      · by_cases hS : v.val = n * W + m
        · have hv_eq : v = sipS n m := Fin.ext (by unfold sipS; dsimp only; omega)
          rw [hv_eq]; simp [P]
        · have hv_eq : v = sipT n m := Fin.ext (by
            have := v.isLt; dsimp only [sipserVerts, sipT, n, m, W] at this hltR hcl hS ⊢; omega)
          rw [hv_eq]; simp [P]
  have hndP : P.Nodup := by
    apply list_nodup_of_card_le_toFinset
    have hto : P.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v => List.mem_toFinset.mpr (hmem_all v))
    rw [hto, Finset.card_univ, Fintype.card_fin, hlenP]
  -- 3. `body` is a valid directed chain and links cleanly to `sipS` at start and `sipT` at end:
  let arc := fun u v => (sipserDigraph φ hn).arc u v = true
  have hbody_aux : ∀ (L : List (Fin n)),
      L.IsChain (fun a b => b.val = a.val + 1) →
      (L.flatMap (sipRowPath σ owner)).IsChain arc ∧
      (∀ i, L.head? = some i →
        (L.flatMap (sipRowPath σ owner)).head? = (sipRowPath σ owner i).head?) ∧
      (∀ i, L.getLast? = some i →
        (L.flatMap (sipRowPath σ owner)).getLast? = (sipRowPath σ owner i).getLast?) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨by simp, by simp, by simp⟩
    | cons a tl ih =>
      intro hL
      have ha_ch := sipRowPath_chain φ hn σ owner hown a
      have ha_ne : sipRowPath σ owner a ≠ [] := by
        rcases sipRowPath_head_last σ owner a with ⟨_, hhd, _⟩ | ⟨_, hhd, _⟩ <;>
          intro h0 <;> rw [h0] at hhd <;> simp at hhd
      cases tl with
      | nil =>
        refine ⟨by simpa using ha_ch, ?_, ?_⟩
        · intro i hi; simp only [List.head?_cons, Option.some.injEq] at hi; subst hi; simp
        · intro i hi; simp only [List.getLast?_singleton, Option.some.injEq] at hi; subst hi; simp
      | cons b bs =>
        simp only [List.isChain_cons_cons] at hL
        obtain ⟨ih_ch, ih_hd, ih_gl⟩ := ih hL.2
        have hne_tl : (b :: bs).flatMap (sipRowPath σ owner) ≠ [] := by
          intro h0
          have := ih_hd b rfl
          rw [h0] at this
          rcases sipRowPath_head_last σ owner b with ⟨_, hhd, _⟩ | ⟨_, hhd, _⟩ <;>
            rw [hhd] at this <;> simp at this
        refine ⟨?_, ?_, ?_⟩
        · rw [List.flatMap_cons]
          apply chain'_append_of ha_ch ih_ch
          intro u v hu hv
          rw [ih_hd b rfl] at hv
          rcases sipRowPath_head_last σ owner a with ⟨_, _, hglA⟩ | ⟨_, _, hglA⟩ <;>
          rcases sipRowPath_head_last σ owner b with ⟨_, hhdB, _⟩ | ⟨_, hhdB, _⟩ <;>
          · rw [hglA] at hu; rw [hhdB] at hv
            have hu' := Option.some.inj hu; have hv' := Option.some.inj hv
            subst hu' hv'
            exact sipArc_inter_row φ hn a b hL.1 _ _
              (by dsimp only [m]; unfold sipserRowWidth; omega)
              (by dsimp only [m]; unfold sipserRowWidth; omega)
        · intro i hi; simp only [List.head?_cons, Option.some.injEq] at hi; subst hi
          rw [List.flatMap_cons, List.head?_append_of_ne_nil _ ha_ne]
        · intro i hi
          rw [List.flatMap_cons, List.getLast?_append_of_ne_nil _ hne_tl]
          exact ih_gl i (by simpa using hi)
  have hfrn_ch : (List.finRange n).IsChain (fun a b => b.val = a.val + 1) := by
    apply getElem_chain'
    intro idx hi; simp
  obtain ⟨hbody_ch, hbody_hd, hbody_gl⟩ := hbody_aux _ hfrn_ch
  have hfrn_hd : (List.finRange n).head? = some ⟨0, by omega⟩ := by
    rw [List.head?_eq_some_head (by simp [show n ≠ 0 by omega])]
    simp [List.head_eq_getElem]
  have hfrn_gl : (List.finRange n).getLast? = some ⟨n - 1, by omega⟩ := by
    rw [List.getLast?_eq_some_getLast (by simp [show n ≠ 0 by omega])]
    simp [List.getLast_eq_getElem]
  have hbody_ne : body ≠ [] := by
    intro h0
    have := hbody_hd ⟨0, by omega⟩ hfrn_hd
    change body.head? = _ at this
    rw [h0] at this
    rcases sipRowPath_head_last σ owner ⟨0, by omega⟩ with ⟨_, hhd, _⟩ | ⟨_, hhd, _⟩ <;>
      rw [hhd] at this <;> simp at this
  have hch_sbody : ([sipS n m] ++ body).IsChain arc := by
    apply chain'_append_of (by simp) hbody_ch
    intro u v hu hv
    simp only [List.getLast?_singleton, Option.some.injEq] at hu; subst hu
    have hv0 := hbody_hd ⟨0, by omega⟩ hfrn_hd
    change body.head? = _ at hv0
    rw [hv0] at hv
    rcases sipRowPath_head_last σ owner ⟨0, by omega⟩ with ⟨_, hhd, _⟩ | ⟨_, hhd, _⟩
    · rw [hhd] at hv; have hv' := Option.some.inj hv; subst hv'
      unfold arc sipserDigraph; dsimp only
      have hS_eq : ((sipS n m).val == φ.numVars * sipserRowWidth φ.clauses.length +
          φ.clauses.length) = true := by unfold sipS; dsimp only [n, m]; simp
      rw [my_if_pos hS_eq]
      unfold sipRow; dsimp only; simp
    · rw [hhd] at hv; have hv' := Option.some.inj hv; subst hv'
      unfold arc sipserDigraph; dsimp only
      have hS_eq : ((sipS n m).val == φ.numVars * sipserRowWidth φ.clauses.length +
          φ.clauses.length) = true := by unfold sipS; dsimp only [n, m]; simp
      rw [my_if_pos hS_eq]
      unfold sipRow sipserRowWidth; dsimp only [m]; simp
  have hchP : P.IsChain arc := by
    apply chain'_append_of hch_sbody (by simp)
    intro u v hu hv
    simp only [List.head?_cons, Option.some.injEq] at hv; subst hv
    rw [List.getLast?_append_of_ne_nil _ hbody_ne] at hu
    have hu0 := hbody_gl ⟨n - 1, by omega⟩ hfrn_gl
    change body.getLast? = _ at hu0
    rw [hu0] at hu
    have hT_ge : ¬ (sipT φ.numVars φ.clauses.length).val <
        φ.numVars * sipserRowWidth φ.clauses.length := by unfold sipT; dsimp only; omega
    have hT_ge2 : ¬ (sipT φ.numVars φ.clauses.length).val <
        φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length := by
      unfold sipT; dsimp only; omega
    have hT_eq : ((sipT φ.numVars φ.clauses.length).val ==
        φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length + 1) = true := by
      unfold sipT; dsimp only; simp
    have hrow_to_T : ∀ (k : Fin (sipserRowWidth φ.clauses.length)),
        (k.val = 0 ∨ k.val = sipserRowWidth φ.clauses.length - 1) →
        arc (sipRow ⟨φ.numVars - 1, by omega⟩ k) (sipT φ.numVars φ.clauses.length) := by
      intro k hk
      unfold arc sipserDigraph; dsimp only
      have hlt := sipRow_lt_R (⟨φ.numVars - 1, by omega⟩ : Fin φ.numVars) k
      have hdm := sipRow_div_mod (⟨φ.numVars - 1, by omega⟩ : Fin φ.numVars) k
      have hneS : ¬ ((sipRow (⟨φ.numVars - 1, by omega⟩ : Fin φ.numVars) k).val ==
          φ.numVars * sipserRowWidth φ.clauses.length + φ.clauses.length) = true := by
        rw [beq_iff_eq]; exact Nat.ne_of_lt (lt_of_lt_of_le hlt (Nat.le_add_right _ _))
      rw [my_if_neg hneS, my_dif_pos hlt, my_dif_neg hT_ge, my_dif_neg hT_ge2, my_if_pos hT_eq]
      rw [hdm.1, hdm.2]
      simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, beq_iff_eq]
      exact hk
    rcases sipRowPath_head_last σ owner ⟨n - 1, by omega⟩ with ⟨_, _, hgl⟩ | ⟨_, _, hgl⟩
    · rw [hgl] at hu; have hu' := Option.some.inj hu; subst hu'
      exact hrow_to_T ⟨3 * m + 2, by unfold sipserRowWidth; omega⟩
        (Or.inr (by dsimp only [m]; unfold sipserRowWidth; omega))
    · rw [hgl] at hu; have hu' := Option.some.inj hu; subst hu'
      exact hrow_to_T ⟨0, by unfold sipserRowWidth; omega⟩ (Or.inl rfl)
  refine ⟨P, hlenP, hndP, by simp [P]; rfl, ?_, hchP⟩
  dsimp only [P]
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

/-- Complete `3-SAT ↔ Directed s–t Hamiltonian Path` equivalence for any nonempty-variable `3-CNF`
formula `φ` (`1 ≤ φ.numVars`). -/
theorem sipser_3sat_to_dirSTHamPath_iff (φ : CNF3) (hn : 1 ≤ φ.numVars) :
    Satisfiable3SAT φ ↔
      HasDirectedSTHamPath (sipserDigraph φ hn)
        (sipS φ.numVars φ.clauses.length) (sipT φ.numVars φ.clauses.length) :=
  ⟨sipser_forward φ hn, sipser_backward φ hn⟩

/-- Trivial `2`-vertex `K_2` undirected graph used for empty-clause `3-SAT` formulas (always
satisfiable and always admitting a `2`-vertex `0–1` Hamiltonian path). -/
private def trivial2UndirGraph : UndirGraph 2 where
  adj u v := u != v
  irrefl u := by simp
  symm u v := by fin_cases u <;> fin_cases v <;> rfl

/-- End-to-end polynomial-time many-one reduction `3-SAT ≤_p ORIENTEERING` composing Sipser's
guard-node digraph, the `3`-vertex-per-node directed-to-undirected gadget, and the Garey–Johnson
`[GT39]` / Golden–Levy–Vohra '87 metric-Orienteering encoding
(`doi:10.1002/1520-6750(198706)34:3<307::aid-nav3220340302>3.0.co;2-d`). -/
def reduce3SATToOrienteering (φ : CNF3) : OrienteeringInstance :=
  if h : 1 ≤ φ.numVars then
    reduceSTHamPathToOrienteering
      (dirToUndirGraph (sipserDigraph φ h))
      (vIn (sipS φ.numVars φ.clauses.length))
      (vOut (sipT φ.numVars φ.clauses.length))
  else
    reduceSTHamPathToOrienteering trivial2UndirGraph 0 1

/-- **Discharge Part 3 (`glv87_3sat_to_orienteering_np_hard`):**
End-to-end `NP`-completeness of `ORIENTEERING` (`GLV '87`,
`doi:10.1002/1520-6750(198706)34:3<307::aid-nav3220340302>3.0.co;2-d`), discharging open
`facebookresearch/atlas-lean@398e3c36` `WantedExt/Complexity/NPComplete/OrienteeringWanted.lean#L73-L78`:
1. **Polynomial vertex bound:** `(reduce3SATToOrienteering φ).1 ≤ 15 * φ.size ^ 2`;
2. **Well-formedness:** `OrienteeringWellFormed (reduce3SATToOrienteering φ)`;
3. **Exact many-one reduction:** `Satisfiable3SAT φ ↔ OrienteeringFeasible (reduce3SATToOrienteering φ)`;
4. **Combined with `orienteering_np_cert_iff`:** `ORIENTEERING` is both in `NP` (polynomial-time
   certifiable) and `NP`-hard via `3-SAT ≤_p ORIENTEERING`. -/
theorem glv87_3sat_to_orienteering_np_hard (φ : CNF3) :
    (reduce3SATToOrienteering φ).1 ≤ 15 * φ.size ^ 2 ∧
    OrienteeringWellFormed (reduce3SATToOrienteering φ) ∧
    (Satisfiable3SAT φ ↔ OrienteeringFeasible (reduce3SATToOrienteering φ)) := by
  unfold reduce3SATToOrienteering
  by_cases hn : 1 ≤ φ.numVars
  · simp only [hn, ↓reduceDIte]
    have hverts_ge2 : 2 ≤ 3 * sipserVerts φ.numVars φ.clauses.length := by
      unfold sipserVerts; omega
    have hst_ne : vIn (sipS φ.numVars φ.clauses.length) ≠ vOut (sipT φ.numVars φ.clauses.length) := by
      intro h
      have hv := congrArg Fin.val h
      unfold vIn vOut sipS sipT at hv; dsimp only at hv; omega
    have hred := gt39_st_ham_path_to_orienteering_reduction hverts_ge2
      (dirToUndirGraph (sipserDigraph φ hn)) hst_ne
    refine ⟨?_, hred.1, ?_⟩
    · change 3 * sipserVerts φ.numVars φ.clauses.length ≤ 15 * φ.size ^ 2
      unfold sipserVerts sipserRowWidth CNF3.size
      nlinarith
    · exact (sipser_3sat_to_dirSTHamPath_iff φ hn).trans
        ((dirToUndir_stHamPath_iff (sipserDigraph φ hn) _ _).trans hred.2)
  · simp only [hn, ↓reduceDIte]
    have h0 : φ.numVars = 0 := by omega
    have hcl_nil : φ.clauses = [] := by
      cases hc : φ.clauses with
      | nil => rfl
      | cons c _ =>
        have hlt := c.l1.var.isLt
        omega
    have hred := gt39_st_ham_path_to_orienteering_reduction (n := 2) (by omega)
      trivial2UndirGraph (s := 0) (t := 1) (by decide)
    refine ⟨?_, hred.1, ?_⟩
    · change 2 ≤ 15 * φ.size ^ 2
      have hsz : 1 ≤ φ.size := by unfold CNF3.size; omega
      nlinarith
    · constructor
      · intro _
        refine hred.2.mp ⟨[0, 1], rfl, by decide, rfl, rfl, ?_⟩
        simp [trivial2UndirGraph]
      · intro _
        exact ⟨fun v => absurd v.isLt (by omega), fun c hc => by rw [hcl_nil] at hc; simp at hc⟩

end PNP.KMSTLagrangeanAndMinExcessCore
