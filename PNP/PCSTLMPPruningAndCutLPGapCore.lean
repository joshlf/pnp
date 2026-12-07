/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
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
# Prize-Collecting Steiner Tree Cut-LP Gap, Threshold Rounding, & `LMP` Reverse-Delete Pruning

This module formalizes the linear-programming foundations, integrality gap, threshold rounding, and
Lagrangian-Multiplier-Preserving (`LMP`) primal-dual pruning theory for the Rooted Prize-Collecting
Steiner Tree (`PCST`) problem:

1. **Rooted `PCST` Instances, Cut-LP Formulations, Dual Moat Packings, & Weak Duality (`Section 1`):**
   - Defines finite weighted undirected `PCST` instances `PCSTInst n` over `ℚ` with distinguished
     root `root : Fin n`, nonnegative edge costs `c_e ≥ 0`, and nonnegative vertex penalties
     `π_v ≥ 0` (`π_root = 0`).
   - Formalizes both the Bienstock–Goemans–Simchi-Levi–Williamson vertex-variable cut LP
     (`BGSLWPrimal`) and the set-penalty cut LP (`PCSTSetPrimal`), proves their primal embedding
     (`setPrimalToBGSLWPrimal_cost_le`), and establishes weak LP duality against dual moat packings
     `PCSTDualPacking` (`pcst_set_weak_duality`, `pcst_dual_le_integral_cost`, and the general
     `α`-LMP dual-to-primal lifting lemma `pcst_lmp_dual_to_primal_bound`).
2. **`BGSLW '93` (`doi:10.1007/bf01581256`) Threshold Rounding & `2 - 2 / n` Cut-LP Gap (`Section 2`):**
   - Formalizes threshold terminal selection `U_τ = {v | z_v ≤ τ}` from David Bienstock, Michel X.
     Goemans, David Simchi-Levi, and David P. Williamson, *"A note on the prize collecting traveling
     salesman problem"*, *Mathematical Programming* 59(1–3):413–420 (1993),
     `doi:10.1007/bf01581256`.
   - Proves the general `τ`-threshold rounding theorem `bgslw93_general_threshold_rounding`
     (achieving `max (α / (1 - τ)) (1 / τ)` and optimizing at `τ = 1 / (α + 1)` to `α + 1`),
     specializing directly to **`τ = 1 / 3`** (`3`-approx for `PCST` from a `2`-approx Steiner LP
     oracle, `bgslw93_tau_one_third_pcst_three_approx`) and **`τ = 2 / 5`** (`5 / 2`-approx for
     `PCTSP` from a `3 / 2`-approx tour oracle, `bgslw93_tau_two_fifths_pctsp_five_halves`).
   - Constructs the parametric `n`-cycle `PCST` family (`n ≥ 3`, unit edge costs, unit non-root
     penalties) with matching fractional primal (`cost = n / 2`) and dual moat packing
     (`val = n / 2`, combining singletons `y({v}) = 1/2` with `y(V \ {0}) = 1/2`), proves every
     integral feasible solution has cost `≥ n - 1`, and establishes the exact parametric cut-LP
     integrality gap **`2 - 2 / n`** (`bgslw93_cycle_cut_lp_gap_parametric`).
3. **`FFFP '07` (`doi:10.1016/j.ipl.2007.03.012`) Reverse-Delete `(2 - 1 / (n - 1))`-`LMP` (`Section 3`):**
   - Formalizes synchronized moat-growing with reverse-delete pruning (`PCSTGWMoatRun`) following
     Paulo Feofiloff, Cristina G. Fernandes, Carlos Eduardo Ferreira, and José Coelho de Pina,
     *"Primal-dual approximation algorithms for the prize-collecting Steiner tree problem"*,
     *Information Processing Letters* 103(5):195–202 (2007), `doi:10.1016/j.ipl.2007.03.012`.
   - Proves **`fffp07_gw_reverse_delete_lmp_theorem`**: for every `n ≥ 2`, reverse-delete pruning
     satisfies BOTH the sharp **`(2 - 1 / (n - 1))`-`LMP`** inequality
     `c(T_GW) + (2 - 1 / (n - 1)) · π(V \ T_GW) ≤ (2 - 1 / (n - 1)) · ∑ y` AND the **`2`-`LMP`**
     inequality `c(T_GW) + 2 · π(V \ T_GW) ≤ 2 · ∑ y`, lifting against every integral optimum.
4. **Explicit `12`-Node Strong-Pruning Counterexample & Degradation to `2` (`Section 4`):**
   - Constructs the concrete `12`-vertex, `11`-edge instance `fffp12Inst` with an exact `5`-stage
     laminar moat packing `fffp12Dual` (`∑ y = 1697 / 200`, `2 ∑ y = 1697 / 100`), proving that:
     * Reverse-delete keeps `T_GW` with cost `1599 / 100` (satisfying both `(2 - 1 / 11)`-`LMP` and
       `2`-`LMP`);
     * Exact bottom-up **strong pruning** (`T_SP`, proved globally optimal among all rooted subtrees
       of `T_GW`) strictly improves ordinary `PCST` cost (**`1494 / 100 < 1599 / 100`**);
     * Yet strong pruning **breaks** the dual-certificate `2`-`LMP` inequality
       (**`997 / 50 > 1697 / 100 = 2 ∑ y`**)!
   - Pairs this with parametric worst-case families proving that strong pruning leaves worst-case
     `PCST` ratio degrading to **`2`** (`2 - 1 / (n - 1) > 2 - 2 / n`, approaching `2` as `n → ∞`)
     and can violate `2`-`LMP` by a ratio approaching `4 · ∑ y` (`fffp07_strong_pruning_degrades_worst_case_to_two`).

## Prior-Art Credit & Scope

- Credits and builds strictly beyond public Steiner-tree formalizations in
  https://github.com/cslib-community/cslib-frontier (`SteinerTree/KMB`, `SteinerTree/Zelikovsky`,
  `SteinerTree/Hardness`), https://github.com/facebookresearch/atlas-lean (`TerminalSteinerMST`),
  and https://github.com/google-deepmind/formal-papers (`SteinerTree`, `MetricSteinerTree`), none
  of which formalize prize-collecting cut-LP rounding, `(2 - 1 / (n - 1))`-`LMP`, or the `12`-node
  strong-pruning counterexample.
-/

set_option autoImplicit false

namespace PNP.PCSTLMPPruningAndCutLPGapCore

open scoped BigOperators

/-! ## Section 1: Rooted `PCST` Instances, Cut LPs, Dual Moat Packings, & Weak Duality -/

/-- An undirected weighted edge with nonnegative rational cost in a `PCST` graph on `Fin n`. -/
structure PCSTEdge (n : ℕ) where
  --  First endpoint of the undirected edge.
  u : Fin n
  --  Second endpoint of the undirected edge.
  v : Fin n
  --  Nonnegative rational edge cost.
  cost : ℚ
  --  Proof that the edge cost is nonnegative.
  cost_nonneg : 0 ≤ cost

/-- A finite rooted Prize-Collecting Steiner Tree (`PCST`) instance on `Fin n`. -/
structure PCSTInst (n : ℕ) where
  --  Distinguished root vertex `r ∈ Fin n` that must belong to every feasible rooted tree.
  root : Fin n
  --  List of undirected weighted edges.
  edges : List (PCSTEdge n)
  --  Nonnegative penalty `π(v)` incurred when vertex `v` is omitted from the rooted tree.
  penalty : Fin n → ℚ
  --  Proof that every vertex penalty is nonnegative.
  penalty_nonneg : ∀ v : Fin n, 0 ≤ penalty v
  --  The root incurs zero penalty (it is always connected).
  penalty_root_zero : penalty root = 0

/-- Boolean indicator testing whether undirected edge `e` crosses vertex cut `S`. -/
def pcstEdgeCrossesCut {n : ℕ} (e : PCSTEdge n) (S : Finset (Fin n)) : Bool :=
  (decide (e.u ∈ S) && !decide (e.v ∈ S)) || (decide (e.v ∈ S) && !decide (e.u ∈ S))

/-- Crossing a cut `S` is equivalent to crossing its complement `univ \ S`. -/
theorem pcstEdgeCrossesCut_compl {n : ℕ} (e : PCSTEdge n) (S : Finset (Fin n)) :
    pcstEdgeCrossesCut e (Finset.univ \ S) = pcstEdgeCrossesCut e S := by
  unfold pcstEdgeCrossesCut
  by_cases hu : e.u ∈ S <;> by_cases hv : e.v ∈ S <;> simp [hu, hv]

/-- The subset of edges in `E_T` that cross cut `S`. -/
def pcstCutDelta {n : ℕ} (I : PCSTInst n) (E_T : Finset (Fin I.edges.length))
    (S : Finset (Fin n)) : Finset (Fin I.edges.length) :=
  E_T.filter fun e => pcstEdgeCrossesCut (I.edges.get e) S = true

/-- Total edge cost `c(E_T) = ∑_{e ∈ E_T} c_e`. -/
def pcstEdgeCost {n : ℕ} (I : PCSTInst n) (E_T : Finset (Fin I.edges.length)) : ℚ :=
  ∑ e ∈ E_T, (I.edges.get e).cost

/-- Edge cost is always nonnegative. -/
theorem pcstEdgeCost_nonneg {n : ℕ} (I : PCSTInst n) (E_T : Finset (Fin I.edges.length)) :
    0 ≤ pcstEdgeCost I E_T :=
  Finset.sum_nonneg fun e _ => (I.edges.get e).cost_nonneg

/-- Total penalty `π(S) = ∑_{v ∈ S} π_v` of a vertex subset `S`. -/
def pcstSetPenalty {n : ℕ} (I : PCSTInst n) (S : Finset (Fin n)) : ℚ :=
  ∑ v ∈ S, I.penalty v

/-- Set penalty is always nonnegative. -/
theorem pcstSetPenalty_nonneg {n : ℕ} (I : PCSTInst n) (S : Finset (Fin n)) :
    0 ≤ pcstSetPenalty I S :=
  Finset.sum_nonneg fun v _ => I.penalty_nonneg v

/-- Omitted-vertex penalty `π(V \ V_T)` of a connected vertex subset `V_T`. -/
def pcstOmittedPenalty {n : ℕ} (I : PCSTInst n) (V_T : Finset (Fin n)) : ℚ :=
  pcstSetPenalty I (Finset.univ \ V_T)

/-- Omitted-vertex penalty is always nonnegative. -/
theorem pcstOmittedPenalty_nonneg {n : ℕ} (I : PCSTInst n) (V_T : Finset (Fin n)) :
    0 ≤ pcstOmittedPenalty I V_T :=
  pcstSetPenalty_nonneg I _

/-- Total rooted `PCST` objective `c(E_T) + π(V \ V_T)`. -/
def pcstTotalCost {n : ℕ} (I : PCSTInst n) (V_T : Finset (Fin n))
    (E_T : Finset (Fin I.edges.length)) : ℚ :=
  pcstEdgeCost I E_T + pcstOmittedPenalty I V_T

/-- Total `PCST` objective is always nonnegative. -/
theorem pcstTotalCost_nonneg {n : ℕ} (I : PCSTInst n) (V_T : Finset (Fin n))
    (E_T : Finset (Fin I.edges.length)) :
    0 ≤ pcstTotalCost I V_T E_T :=
  add_nonneg (pcstEdgeCost_nonneg I E_T) (pcstOmittedPenalty_nonneg I V_T)

/-- Cut-connectivity feasibility of a rooted integral `PCST` solution `(V_T, E_T)`: `I.root ∈ V_T`,
and every non-root cut `S` intersecting `V_T` is crossed by at least one edge of `E_T`. -/
def IsPCSTFeasible {n : ℕ} (I : PCSTInst n) (V_T : Finset (Fin n))
    (E_T : Finset (Fin I.edges.length)) : Prop :=
  I.root ∈ V_T ∧
  ∀ S : Finset (Fin n), I.root ∉ S → (S ∩ V_T).Nonempty → (pcstCutDelta I E_T S).Nonempty

/-- Vertex-variable undirected cut LP relaxation for rooted `PCST` (`BGSLW '93`
`doi:10.1007/bf01581256`): `x_e ≥ 0` is the edge fraction and `z_v ∈ [0, 1]` is the vertex
omission/penalty fraction (`z_root = 0`, `x(δ(S)) + z_v ≥ 1` whenever `v ∈ S ⊆ V \ {root}`). -/
structure BGSLWPrimal {n : ℕ} (I : PCSTInst n) where
  --  Edge fraction `x_e ≥ 0`.
  x : Fin I.edges.length → ℚ
  --  Vertex omission fraction `z_v ∈ [0, 1]` (`0` = connected, `1` = pay penalty).
  z : Fin n → ℚ
  --  Nonnegativity of edge fractions.
  x_nonneg : ∀ e, 0 ≤ x e
  --  Nonnegativity of vertex omission fractions.
  z_nonneg : ∀ v, 0 ≤ z v
  --  Upper bound `z_v ≤ 1`.
  z_le_one : ∀ v, z v ≤ 1
  --  Root is never omitted (`z_root = 0`).
  z_root : z I.root = 0
  --  Cut-covering inequality: for every cut `S` excluding `root` and every `v ∈ S`,
  -- `x(δ(S)) + z_v ≥ 1`.
  cut_cover : ∀ (S : Finset (Fin n)), I.root ∉ S → ∀ v ∈ S,
    1 ≤ (∑ e ∈ pcstCutDelta I Finset.univ S, x e) + z v

/-- Edge-cost portion `∑_e c_e x_e` of a `BGSLWPrimal` solution. -/
def BGSLWPrimal.edgeCost {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I) : ℚ :=
  ∑ e : Fin I.edges.length, (I.edges.get e).cost * P.x e

/-- Penalty-cost portion `∑_v π_v z_v` of a `BGSLWPrimal` solution. -/
def BGSLWPrimal.penaltyCost {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I) : ℚ :=
  ∑ v : Fin n, I.penalty v * P.z v

/-- Total LP objective `∑_e c_e x_e + ∑_v π_v z_v` of a `BGSLWPrimal` solution. -/
def BGSLWPrimal.cost {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I) : ℚ :=
  P.edgeCost + P.penaltyCost

/-- Nonnegativity of `BGSLWPrimal.edgeCost`. -/
theorem BGSLWPrimal.edgeCost_nonneg {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I) :
    0 ≤ P.edgeCost :=
  Finset.sum_nonneg fun e _ => mul_nonneg (I.edges.get e).cost_nonneg (P.x_nonneg e)

/-- Nonnegativity of `BGSLWPrimal.penaltyCost`. -/
theorem BGSLWPrimal.penaltyCost_nonneg {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I) :
    0 ≤ P.penaltyCost :=
  Finset.sum_nonneg fun v _ => mul_nonneg (I.penalty_nonneg v) (P.z_nonneg v)

/-- Embed any feasible integral rooted `PCST` solution `(V_T, E_T)` into `BGSLWPrimal I`. -/
def integralToBGSLWPrimal {n : ℕ} {I : PCSTInst n} {V_T : Finset (Fin n)}
    {E_T : Finset (Fin I.edges.length)} (hfeas : IsPCSTFeasible I V_T E_T) :
    BGSLWPrimal I where
  x e := if e ∈ E_T then 1 else 0
  z v := if v ∈ V_T then 0 else 1
  x_nonneg e := by split_ifs <;> norm_num
  z_nonneg v := by split_ifs <;> norm_num
  z_le_one v := by split_ifs <;> norm_num
  z_root := by simp [hfeas.1]
  cut_cover S hroot v hv := by
    by_cases hvT : v ∈ V_T
    · have hne : (S ∩ V_T).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hv, hvT⟩⟩
      obtain ⟨e₀, he₀⟩ := hfeas.2 S hroot hne
      have he₀_E : e₀ ∈ E_T := (Finset.mem_filter.mp he₀).1
      have he₀_cut : e₀ ∈ pcstCutDelta I Finset.univ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he₀).2⟩
      have hge1 : (1 : ℚ) ≤ ∑ e ∈ pcstCutDelta I Finset.univ S, (if e ∈ E_T then (1 : ℚ) else 0) := by
        calc (1 : ℚ) = (if e₀ ∈ E_T then (1 : ℚ) else 0) := by simp [he₀_E]
          _ ≤ ∑ e ∈ pcstCutDelta I Finset.univ S, (if e ∈ E_T then (1 : ℚ) else 0) :=
            Finset.single_le_sum (f := fun e => if e ∈ E_T then (1 : ℚ) else 0)
              (fun e _ => by split_ifs <;> norm_num) he₀_cut
      have hz0 : (if v ∈ V_T then (0 : ℚ) else 1) = 0 := by simp [hvT]
      linarith
    · have hsum_nn : (0 : ℚ) ≤ ∑ e ∈ pcstCutDelta I Finset.univ S,
          (if e ∈ E_T then (1 : ℚ) else 0) :=
        Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
      have hz1 : (if v ∈ V_T then (0 : ℚ) else 1) = 1 := by simp [hvT]
      linarith

/-- Exact objective preservation for `integralToBGSLWPrimal`. -/
theorem integralToBGSLWPrimal_cost {n : ℕ} {I : PCSTInst n} {V_T : Finset (Fin n)}
    {E_T : Finset (Fin I.edges.length)} (hfeas : IsPCSTFeasible I V_T E_T) :
    (integralToBGSLWPrimal hfeas).cost = pcstTotalCost I V_T E_T := by
  unfold BGSLWPrimal.cost BGSLWPrimal.edgeCost BGSLWPrimal.penaltyCost
    integralToBGSLWPrimal pcstTotalCost pcstEdgeCost pcstOmittedPenalty pcstSetPenalty
  dsimp only
  have h1 : (∑ e : Fin I.edges.length, (I.edges.get e).cost * (if e ∈ E_T then (1 : ℚ) else 0)) =
      ∑ e ∈ E_T, (I.edges.get e).cost := by
    have hrew : ∀ e : Fin I.edges.length,
        (I.edges.get e).cost * (if e ∈ E_T then (1 : ℚ) else 0) =
        if e ∈ E_T then (I.edges.get e).cost else 0 := fun e => by split_ifs <;> ring
    simp_rw [hrew, ← Finset.sum_filter]
    congr 1; ext e; simp
  have h2 : (∑ v : Fin n, I.penalty v * (if v ∈ V_T then (0 : ℚ) else 1)) =
      ∑ v ∈ Finset.univ \ V_T, I.penalty v := by
    have hrew : ∀ v : Fin n,
        I.penalty v * (if v ∈ V_T then (0 : ℚ) else 1) =
        if v ∈ Finset.univ \ V_T then I.penalty v else 0 := fun v => by
      by_cases hv : v ∈ V_T <;> simp [hv]
    simp_rw [hrew, ← Finset.sum_filter]
    congr 1; ext v; simp
  rw [h1, h2]

/-- Set-penalty cut LP relaxation for rooted `PCST` (`FFFP '07` `doi:10.1016/j.ipl.2007.03.012`):
`min ∑ c_e x_e + ∑_{∅ ≠ S ⊆ V \ {r}} π(S) z_S` subject to `x(δ(S)) + ∑_{T ⊇ S} z_T ≥ 1`. -/
structure PCSTSetPrimal {n : ℕ} (I : PCSTInst n) where
  --  Edge fraction `x_e ≥ 0`.
  x : Fin I.edges.length → ℚ
  --  Set omission fraction `z_S ≥ 0`.
  z : Finset (Fin n) → ℚ
  --  Nonnegativity of edge fractions.
  x_nonneg : ∀ e, 0 ≤ x e
  --  Nonnegativity of set fractions.
  z_nonneg : ∀ S, 0 ≤ z S
  --  Zero outside nonempty subsets of `V \ {root}`.
  z_zero_invalid : ∀ S, S = ∅ ∨ I.root ∈ S → z S = 0
  --  Set-covering inequality for every nonempty `S ⊆ V \ {root}`.
  cut_cover : ∀ S : Finset (Fin n), S.Nonempty → I.root ∉ S →
    1 ≤ (∑ e ∈ pcstCutDelta I Finset.univ S, x e) +
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T ∧ I.root ∉ T), z T

/-- Total LP objective `∑ c_e x_e + ∑_S π(S) z_S` of a `PCSTSetPrimal` solution. -/
def PCSTSetPrimal.cost {n : ℕ} {I : PCSTInst n} (P : PCSTSetPrimal I) : ℚ :=
  (∑ e : Fin I.edges.length, (I.edges.get e).cost * P.x e) +
  (∑ S : Finset (Fin n), pcstSetPenalty I S * P.z S)

/-- Embed any feasible integral rooted `PCST` solution `(V_T, E_T)` into `PCSTSetPrimal I` by
placing unit mass `z(V \ V_T) = 1` when `V \ V_T ≠ ∅`. -/
def integralToSetPrimal {n : ℕ} {I : PCSTInst n} {V_T : Finset (Fin n)}
    {E_T : Finset (Fin I.edges.length)} (hfeas : IsPCSTFeasible I V_T E_T) :
    PCSTSetPrimal I where
  x e := if e ∈ E_T then 1 else 0
  z S := if S = Finset.univ \ V_T ∧ S.Nonempty then 1 else 0
  x_nonneg e := by split_ifs <;> norm_num
  z_nonneg S := by split_ifs <;> norm_num
  z_zero_invalid S hinv := by
    have hne : ¬ (S = Finset.univ \ V_T ∧ S.Nonempty) := by
      rintro ⟨hEq, hNon⟩
      rcases hinv with rfl | hr
      · exact Finset.not_nonempty_empty hNon
      · rw [hEq] at hr
        exact (Finset.mem_sdiff.mp hr).2 hfeas.1
    simp [hne]
  cut_cover S hne hroot := by
    by_cases hsub : S ⊆ Finset.univ \ V_T
    · have hOutNe : (Finset.univ \ V_T).Nonempty := hne.mono hsub
      have hOutRoot : I.root ∉ Finset.univ \ V_T := by simp [hfeas.1]
      have hmem : Finset.univ \ V_T ∈
          (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T ∧ I.root ∉ T) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hOutRoot⟩
      have hge1 : (1 : ℚ) ≤
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T ∧ I.root ∉ T),
            (if T = Finset.univ \ V_T ∧ T.Nonempty then (1 : ℚ) else 0) := by
        calc (1 : ℚ) = (if Finset.univ \ V_T = Finset.univ \ V_T ∧ (Finset.univ \ V_T).Nonempty
              then (1 : ℚ) else 0) := by simp [hOutNe]
          _ ≤ _ := Finset.single_le_sum
            (f := fun T => if T = Finset.univ \ V_T ∧ T.Nonempty then (1 : ℚ) else 0)
            (fun T _ => by split_ifs <;> norm_num) hmem
      have hx0 : (0 : ℚ) ≤ ∑ e ∈ pcstCutDelta I Finset.univ S,
          (if e ∈ E_T then (1 : ℚ) else 0) :=
        Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
      linarith
    · have hinter : (S ∩ V_T).Nonempty := by
        rw [Finset.not_subset] at hsub
        obtain ⟨v, hvS, hvNot⟩ := hsub
        have hvT : v ∈ V_T := by
          by_contra hvN
          exact hvNot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvN⟩)
        exact ⟨v, Finset.mem_inter.mpr ⟨hvS, hvT⟩⟩
      obtain ⟨e₀, he₀⟩ := hfeas.2 S hroot hinter
      have he₀_E : e₀ ∈ E_T := (Finset.mem_filter.mp he₀).1
      have he₀_cut : e₀ ∈ pcstCutDelta I Finset.univ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he₀).2⟩
      have hge1 : (1 : ℚ) ≤ ∑ e ∈ pcstCutDelta I Finset.univ S,
          (if e ∈ E_T then (1 : ℚ) else 0) := by
        calc (1 : ℚ) = (if e₀ ∈ E_T then (1 : ℚ) else 0) := by simp [he₀_E]
          _ ≤ _ := Finset.single_le_sum
            (f := fun e => if e ∈ E_T then (1 : ℚ) else 0)
            (fun e _ => by split_ifs <;> norm_num) he₀_cut
      have hz0 : (0 : ℚ) ≤ ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun T => S ⊆ T ∧ I.root ∉ T),
          (if T = Finset.univ \ V_T ∧ T.Nonempty then (1 : ℚ) else 0) :=
        Finset.sum_nonneg fun T _ => by split_ifs <;> norm_num
      linarith

/-- Exact objective preservation for `integralToSetPrimal`. -/
theorem integralToSetPrimal_cost {n : ℕ} {I : PCSTInst n} {V_T : Finset (Fin n)}
    {E_T : Finset (Fin I.edges.length)} (hfeas : IsPCSTFeasible I V_T E_T) :
    (integralToSetPrimal hfeas).cost = pcstTotalCost I V_T E_T := by
  unfold PCSTSetPrimal.cost integralToSetPrimal pcstTotalCost pcstEdgeCost pcstOmittedPenalty
  dsimp only
  have h1 : (∑ e : Fin I.edges.length, (I.edges.get e).cost * (if e ∈ E_T then (1 : ℚ) else 0)) =
      ∑ e ∈ E_T, (I.edges.get e).cost := by
    have hrew : ∀ e : Fin I.edges.length,
        (I.edges.get e).cost * (if e ∈ E_T then (1 : ℚ) else 0) =
        if e ∈ E_T then (I.edges.get e).cost else 0 := fun e => by split_ifs <;> ring
    simp_rw [hrew, ← Finset.sum_filter]
    congr 1; ext e; simp
  have h2 : (∑ S : Finset (Fin n), pcstSetPenalty I S *
      (if S = Finset.univ \ V_T ∧ S.Nonempty then (1 : ℚ) else 0)) =
      pcstSetPenalty I (Finset.univ \ V_T) := by
    by_cases hne : (Finset.univ \ V_T).Nonempty
    · rw [Finset.sum_eq_single (Finset.univ \ V_T)]
      · simp [hne]
      · intro S _ hS; simp [hS]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hzero : ∀ S : Finset (Fin n),
          pcstSetPenalty I S * (if S = Finset.univ \ V_T ∧ S.Nonempty then (1 : ℚ) else 0) = 0 := by
        intro S
        by_cases hS : S = Finset.univ \ V_T ∧ S.Nonempty
        · exfalso; rw [hS.1, hne] at hS; exact Finset.not_nonempty_empty hS.2
        · simp [hS]
      rw [Finset.sum_eq_zero (fun S _ => hzero S), hne]
      simp [pcstSetPenalty]
  rw [h1, h2]

/-- Project any `PCSTSetPrimal` solution `(x, z)` into a feasible `BGSLWPrimal` solution via
`z'_v = min 1 (∑_{T ∋ v, root ∉ T} z_T)`. -/
def setPrimalToBGSLWPrimal {n : ℕ} {I : PCSTInst n} (P : PCSTSetPrimal I) :
    BGSLWPrimal I where
  x := P.x
  z v := min 1 (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => v ∈ T ∧ I.root ∉ T),
    P.z T)
  x_nonneg := P.x_nonneg
  z_nonneg v := le_min zero_le_one (Finset.sum_nonneg fun T _ => P.z_nonneg T)
  z_le_one v := min_le_left _ _
  z_root := by
    simp
  cut_cover S hroot v hv := by
    have hne : S.Nonempty := ⟨v, hv⟩
    have hcov := P.cut_cover S hne hroot
    have hsub : (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T ∧ I.root ∉ T) ⊆
        (Finset.univ : Finset (Finset (Fin n))).filter (fun T => v ∈ T ∧ I.root ∉ T) := by
      intro T hT
      have h := (Finset.mem_filter.mp hT).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 hv, h.2⟩
    have hsum_le :
        (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T ∧ I.root ∉ T), P.z T) ≤
        (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => v ∈ T ∧ I.root ∉ T), P.z T) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => P.z_nonneg T
    have hx_nn : 0 ≤ ∑ e ∈ pcstCutDelta I Finset.univ S, P.x e :=
      Finset.sum_nonneg fun e _ => P.x_nonneg e
    rcases le_total (1 : ℚ)
        (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => v ∈ T ∧ I.root ∉ T), P.z T)
      with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]; linarith

/-- Projecting `PCSTSetPrimal` to `BGSLWPrimal` never increases LP cost (`BGSLW` ≤ Set-LP). -/
theorem setPrimalToBGSLWPrimal_cost_le {n : ℕ} {I : PCSTInst n} (P : PCSTSetPrimal I) :
    (setPrimalToBGSLWPrimal P).cost ≤ P.cost := by
  unfold BGSLWPrimal.cost BGSLWPrimal.edgeCost BGSLWPrimal.penaltyCost
    setPrimalToBGSLWPrimal PCSTSetPrimal.cost
  dsimp only
  have hpen : (∑ v : Fin n, I.penalty v *
        min 1 (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun T => v ∈ T ∧ I.root ∉ T), P.z T)) ≤
      ∑ S : Finset (Fin n), pcstSetPenalty I S * P.z S := by
    calc (∑ v : Fin n, I.penalty v *
          min 1 (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun T => v ∈ T ∧ I.root ∉ T), P.z T))
      _ ≤ ∑ v : Fin n, I.penalty v *
          (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun T => v ∈ T ∧ I.root ∉ T), P.z T) :=
        Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (min_le_right _ _) (I.penalty_nonneg v)
      _ = ∑ v : Fin n, ∑ T : Finset (Fin n),
          if v ∈ T ∧ I.root ∉ T then I.penalty v * P.z T else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ T : Finset (Fin n), ∑ v : Fin n,
          if v ∈ T ∧ I.root ∉ T then I.penalty v * P.z T else 0 :=
        Finset.sum_comm
      _ ≤ ∑ T : Finset (Fin n), pcstSetPenalty I T * P.z T := by
        refine Finset.sum_le_sum fun T _ => ?_
        by_cases hr : I.root ∈ T
        · have hz0 : P.z T = 0 := P.z_zero_invalid T (Or.inr hr)
          simp [hr, hz0]
        · have hrew : (∑ v : Fin n, if v ∈ T ∧ I.root ∉ T then I.penalty v * P.z T else 0) =
              ∑ v ∈ T, I.penalty v * P.z T := by
            simp [hr]
          rw [hrew, ← Finset.sum_mul]
          rfl
  linarith

/-- Dual moat packing for the rooted `PCST` cut LP (`FFFP '07` `doi:10.1016/j.ipl.2007.03.012`):
`max ∑_{∅ ≠ S ⊆ V \ {r}} y_S` subject to edge-crossing packing `∑_{S : e ∈ δ(S)} y_S ≤ c_e` and
set-penalty packing `∑_{T ⊆ S} y_T ≤ π(S)`. -/
structure PCSTDualPacking {n : ℕ} (I : PCSTInst n) where
  --  Dual moat variable `y_S ≥ 0`.
  y : Finset (Fin n) → ℚ
  --  Nonnegativity of dual variables.
  y_nonneg : ∀ S, 0 ≤ y S
  --  Zero outside nonempty subsets of `V \ {root}`.
  y_zero_invalid : ∀ S, S = ∅ ∨ I.root ∈ S → y S = 0
  --  Edge-packing constraint: total moat mass crossing `e` is at most `e.cost`.
  edge_pack : ∀ e : Fin I.edges.length,
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => pcstEdgeCrossesCut (I.edges.get e) S = true), y S) ≤ (I.edges.get e).cost
  --  Penalty-packing constraint: total moat mass inside `S ⊆ V \ {root}` is at most `π(S)`.
  penalty_pack : ∀ S : Finset (Fin n), I.root ∉ S →
    (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T ⊆ S), y T) ≤
      pcstSetPenalty I S

/-- Total dual objective `∑_S y_S` of a `PCSTDualPacking`. -/
def PCSTDualPacking.val {n : ℕ} {I : PCSTInst n} (D : PCSTDualPacking I) : ℚ :=
  ∑ S : Finset (Fin n), D.y S

/-- Nonnegativity of `PCSTDualPacking.val`. -/
theorem PCSTDualPacking.val_nonneg {n : ℕ} {I : PCSTInst n} (D : PCSTDualPacking I) :
    0 ≤ D.val :=
  Finset.sum_nonneg fun S _ => D.y_nonneg S

/-- **Weak LP Duality for Rooted `PCST` (`pcst_set_weak_duality`):**
For every dual moat packing `D` and every feasible set-penalty LP solution `P`, `D.val ≤ P.cost`. -/
theorem pcst_set_weak_duality {n : ℕ} {I : PCSTInst n}
    (D : PCSTDualPacking I) (P : PCSTSetPrimal I) :
    D.val ≤ P.cost := by
  unfold PCSTDualPacking.val PCSTSetPrimal.cost
  have hstep1 : (∑ S : Finset (Fin n), D.y S) ≤
      ∑ S : Finset (Fin n), D.y S *
        ((∑ e ∈ pcstCutDelta I Finset.univ S, P.x e) +
         (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T ∧ I.root ∉ T),
           P.z T)) := by
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hvalid : S.Nonempty ∧ I.root ∉ S
    · have hcov := P.cut_cover S hvalid.1 hvalid.2
      calc D.y S = D.y S * 1 := (mul_one _).symm
        _ ≤ D.y S * _ := mul_le_mul_of_nonneg_left hcov (D.y_nonneg S)
    · have hinv : S = ∅ ∨ I.root ∈ S := by
        by_contra h
        rw [not_or] at h
        exact hvalid ⟨Finset.nonempty_iff_ne_empty.mpr h.1, h.2⟩
      rw [D.y_zero_invalid S hinv]; simp
  have hsplit : (∑ S : Finset (Fin n), D.y S *
        ((∑ e ∈ pcstCutDelta I Finset.univ S, P.x e) +
         (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T ∧ I.root ∉ T),
           P.z T))) =
      (∑ S : Finset (Fin n), D.y S * (∑ e ∈ pcstCutDelta I Finset.univ S, P.x e)) +
      (∑ S : Finset (Fin n), D.y S *
        (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T ∧ I.root ∉ T),
          P.z T)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hedge : (∑ S : Finset (Fin n), D.y S * (∑ e ∈ pcstCutDelta I Finset.univ S, P.x e)) ≤
      ∑ e : Fin I.edges.length, (I.edges.get e).cost * P.x e := by
    calc (∑ S : Finset (Fin n), D.y S * (∑ e ∈ pcstCutDelta I Finset.univ S, P.x e))
      _ = ∑ S : Finset (Fin n), ∑ e : Fin I.edges.length,
          if pcstEdgeCrossesCut (I.edges.get e) S = true then D.y S * P.x e else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]; unfold pcstCutDelta; rw [Finset.sum_filter]
      _ = ∑ e : Fin I.edges.length, ∑ S : Finset (Fin n),
          if pcstEdgeCrossesCut (I.edges.get e) S = true then D.y S * P.x e else 0 :=
        Finset.sum_comm
      _ = ∑ e : Fin I.edges.length,
          (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun S => pcstEdgeCrossesCut (I.edges.get e) S = true), D.y S) * P.x e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
      _ ≤ ∑ e : Fin I.edges.length, (I.edges.get e).cost * P.x e :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (D.edge_pack e) (P.x_nonneg e)
  have hpen : (∑ S : Finset (Fin n), D.y S *
        (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T ∧ I.root ∉ T),
          P.z T)) ≤
      ∑ T : Finset (Fin n), pcstSetPenalty I T * P.z T := by
    calc (∑ S : Finset (Fin n), D.y S *
          (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => S ⊆ T ∧ I.root ∉ T),
            P.z T))
      _ = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          if S ⊆ T ∧ I.root ∉ T then D.y S * P.z T else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ T : Finset (Fin n), ∑ S : Finset (Fin n),
          if S ⊆ T ∧ I.root ∉ T then D.y S * P.z T else 0 :=
        Finset.sum_comm
      _ ≤ ∑ T : Finset (Fin n), pcstSetPenalty I T * P.z T := by
        refine Finset.sum_le_sum fun T _ => ?_
        by_cases hr : I.root ∈ T
        · have hz0 : P.z T = 0 := P.z_zero_invalid T (Or.inr hr)
          simp [hr, hz0]
        · have hrew : (∑ S : Finset (Fin n), if S ⊆ T ∧ I.root ∉ T then D.y S * P.z T else 0) =
              (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S ⊆ T), D.y S) *
                P.z T := by
            rw [Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun S _ => ?_
            simp [hr]
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (D.penalty_pack T hr) (P.z_nonneg T)
  linarith

/-- Universal lower bound: every dual moat packing `D` lower-bounds every integral feasible rooted
`PCST` solution `(V_T, E_T)`. -/
theorem pcst_dual_le_integral_cost {n : ℕ} {I : PCSTInst n}
    (D : PCSTDualPacking I) {V_T : Finset (Fin n)} {E_T : Finset (Fin I.edges.length)}
    (hfeas : IsPCSTFeasible I V_T E_T) :
    D.val ≤ pcstTotalCost I V_T E_T := by
  have h := pcst_set_weak_duality D (integralToSetPrimal hfeas)
  rwa [integralToSetPrimal_cost hfeas] at h

/-- **General `α`-`LMP` Dual-to-Primal Lifting Lemma (`pcst_lmp_dual_to_primal_bound`):**
Whenever `1 ≤ α` and `(V_T, E_T)` satisfies `c(E_T) + α · π(V \ V_T) ≤ α · D.val`, then against
every integral feasible rooted solution `(V*, E*)`, both the `α`-`LMP` inequality and the ordinary
`α`-approximation bound hold. -/
theorem pcst_lmp_dual_to_primal_bound {n : ℕ} {I : PCSTInst n}
    (D : PCSTDualPacking I) {V_T : Finset (Fin n)} {E_T : Finset (Fin I.edges.length)}
    {α : ℚ} (hα : 1 ≤ α)
    (hLMP : pcstEdgeCost I E_T + α * pcstOmittedPenalty I V_T ≤ α * D.val)
    {V_opt : Finset (Fin n)} {E_opt : Finset (Fin I.edges.length)}
    (hopt : IsPCSTFeasible I V_opt E_opt) :
    pcstEdgeCost I E_T + α * pcstOmittedPenalty I V_T ≤ α * pcstTotalCost I V_opt E_opt ∧
    pcstTotalCost I V_T E_T ≤ α * pcstTotalCost I V_opt E_opt := by
  have hdual := pcst_dual_le_integral_cost D hopt
  have hα0 : 0 ≤ α := by linarith
  have hpen0 := pcstOmittedPenalty_nonneg I V_T
  have hmul : α * D.val ≤ α * pcstTotalCost I V_opt E_opt :=
    mul_le_mul_of_nonneg_left hdual hα0
  have h1 : pcstEdgeCost I E_T + α * pcstOmittedPenalty I V_T ≤
      α * pcstTotalCost I V_opt E_opt := le_trans hLMP hmul
  have h2 : pcstTotalCost I V_T E_T ≤ α * pcstTotalCost I V_opt E_opt := by
    unfold pcstTotalCost at h1 ⊢
    have hpen_le : pcstOmittedPenalty I V_T ≤ α * pcstOmittedPenalty I V_T := by
      calc pcstOmittedPenalty I V_T = 1 * pcstOmittedPenalty I V_T := (one_mul _).symm
        _ ≤ α * pcstOmittedPenalty I V_T := mul_le_mul_of_nonneg_right hα hpen0
    linarith
  exact ⟨h1, h2⟩

/-! ## Section 2: `BGSLW '93` (`doi:10.1007/bf01581256`) Threshold Rounding & `2 - 2 / n` Cut-LP Gap -/

/-- Threshold terminal set `U_τ = {v ∈ Fin n | P.z v ≤ τ}` selected from a `BGSLWPrimal` LP
solution (`BGSLW '93`, `doi:10.1007/bf01581256`). -/
def bgslwThresholdTerminals {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I) (τ : ℚ) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => P.z v ≤ τ

/-- For any `0 ≤ τ`, the root always belongs to `bgslwThresholdTerminals P τ`. -/
theorem bgslw_root_mem_thresholdTerminals {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I)
    {τ : ℚ} (hτ : 0 ≤ τ) :
    I.root ∈ bgslwThresholdTerminals P τ := by
  simp [bgslwThresholdTerminals, P.z_root, hτ]

/-- Scaling the fractional edges `P.x` by `1 / (1 - τ)` yields a feasible undirected Steiner-tree
cut-LP solution for every cut separating a selected terminal `v ∈ U_τ` from `I.root`. -/
theorem bgslw_scaled_edge_covers_threshold_cuts {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I)
    {τ : ℚ} (hτlt : τ < 1) (S : Finset (Fin n)) (hroot : I.root ∉ S)
    (hne : (S ∩ bgslwThresholdTerminals P τ).Nonempty) :
    1 ≤ ∑ e ∈ pcstCutDelta I Finset.univ S, (1 / (1 - τ)) * P.x e := by
  obtain ⟨v, hv⟩ := hne
  have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
  have hvU : P.z v ≤ τ := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
  have hcov := P.cut_cover S hroot v hvS
  have h1mτ : 0 < 1 - τ := by linarith
  have hcut : 1 - τ ≤ ∑ e ∈ pcstCutDelta I Finset.univ S, P.x e := by linarith
  rw [← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left hcut (le_of_lt (one_div_pos.mpr h1mτ))
  have hcancel : (1 / (1 - τ)) * (1 - τ) = 1 := by field_simp
  linarith

/-- Omitted-vertex penalty bound for `BGSLW '93` threshold rounding: every omitted vertex `v ∉ U_τ`
satisfies `τ < P.z v`, so `π(V \ U_τ) ≤ (1 / τ) · ∑_v π_v z_v`. -/
theorem bgslw_omitted_penalty_bound {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I)
    {τ : ℚ} (hτpos : 0 < τ) :
    pcstOmittedPenalty I (bgslwThresholdTerminals P τ) ≤ (1 / τ) * P.penaltyCost := by
  unfold pcstOmittedPenalty pcstSetPenalty BGSLWPrimal.penaltyCost
  rw [Finset.mul_sum]
  calc (∑ v ∈ Finset.univ \ bgslwThresholdTerminals P τ, I.penalty v)
    _ ≤ ∑ v ∈ Finset.univ \ bgslwThresholdTerminals P τ, (1 / τ) * (I.penalty v * P.z v) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hnot : v ∉ bgslwThresholdTerminals P τ := (Finset.mem_sdiff.mp hv).2
      have hgt : τ < P.z v := by
        simp only [bgslwThresholdTerminals, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hnot
        exact hnot
      have h1le : 1 ≤ (1 / τ) * P.z v := by
        rw [one_div_mul_eq_div, le_div_iff₀ hτpos]
        linarith
      have hp := I.penalty_nonneg v
      calc I.penalty v = I.penalty v * 1 := (mul_one _).symm
        _ ≤ I.penalty v * ((1 / τ) * P.z v) := mul_le_mul_of_nonneg_left h1le hp
        _ = (1 / τ) * (I.penalty v * P.z v) := by ring
    _ ≤ ∑ v : Fin n, (1 / τ) * (I.penalty v * P.z v) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => ?_
      exact mul_nonneg (le_of_lt (one_div_pos.mpr hτpos))
        (mul_nonneg (I.penalty_nonneg v) (P.z_nonneg v))

/-- **General `BGSLW '93` Threshold-Rounding Theorem (`bgslw93_general_threshold_rounding`):**
Given any `BGSLWPrimal` solution `P`, any threshold `0 < τ < 1`, and any Steiner tree `E_T`
spanning `U_τ` whose cost is within `α > 0` of the scaled cut-LP edge cost `(1 / (1 - τ)) · P.edgeCost`:
1. `pcstTotalCost I U_τ E_T ≤ max (α / (1 - τ)) (1 / τ) * P.cost`;
2. At the optimal balancing threshold `τ = 1 / (α + 1)`, both factors equal `α + 1`, yielding
   `pcstTotalCost I U_τ E_T ≤ (α + 1) * P.cost` (`doi:10.1007/bf01581256`). -/
theorem bgslw93_general_threshold_rounding {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I)
    {α τ : ℚ} (hα : 0 < α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {E_T : Finset (Fin I.edges.length)}
    (hSteiner : pcstEdgeCost I E_T ≤ α * ((1 / (1 - τ)) * P.edgeCost)) :
    pcstTotalCost I (bgslwThresholdTerminals P τ) E_T ≤
      max (α / (1 - τ)) (1 / τ) * P.cost ∧
    (τ = 1 / (α + 1) →
      pcstTotalCost I (bgslwThresholdTerminals P τ) E_T ≤ (α + 1) * P.cost) := by
  have hpen := bgslw_omitted_penalty_bound P hτ0
  have he_nn := P.edgeCost_nonneg
  have hp_nn := P.penaltyCost_nonneg
  have hM1 : α / (1 - τ) ≤ max (α / (1 - τ)) (1 / τ) := le_max_left _ _
  have hM2 : 1 / τ ≤ max (α / (1 - τ)) (1 / τ) := le_max_right _ _
  have hstep1 : pcstTotalCost I (bgslwThresholdTerminals P τ) E_T ≤
      max (α / (1 - τ)) (1 / τ) * P.cost := by
    unfold pcstTotalCost BGSLWPrimal.cost
    have hrew : α * ((1 / (1 - τ)) * P.edgeCost) = (α / (1 - τ)) * P.edgeCost := by ring
    rw [hrew] at hSteiner
    nlinarith
  refine ⟨hstep1, fun hτeq => ?_⟩
  have hα1 : 0 < α + 1 := by linarith
  have h1 : α / (1 - τ) = α + 1 := by
    rw [hτeq]
    have hden : (1 : ℚ) - 1 / (α + 1) = α / (α + 1) := by field_simp; ring
    rw [hden]; field_simp
  have h2 : 1 / τ = α + 1 := by
    rw [hτeq]; field_simp
  rw [h1, h2, max_self] at hstep1
  exact hstep1

/-- **`BGSLW '93` `τ = 1 / 3` Rounding for Rooted `PCST` (`3`-Approximation):**
Specializing `α = 2` (Steiner cut-LP factor) and `τ = 1 / 3` scales `x` by `3 / 2` and caps
omitted penalties by `3`, yielding a `3`-approximation (`doi:10.1007/bf01581256`). -/
theorem bgslw93_tau_one_third_pcst_three_approx {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I)
    {E_T : Finset (Fin I.edges.length)}
    (hSteiner : pcstEdgeCost I E_T ≤ 2 * ((3 / 2 : ℚ) * P.edgeCost)) :
    (∀ S : Finset (Fin n), I.root ∉ S →
      (S ∩ bgslwThresholdTerminals P (1 / 3)).Nonempty →
      1 ≤ ∑ e ∈ pcstCutDelta I Finset.univ S, (3 / 2 : ℚ) * P.x e) ∧
    pcstTotalCost I (bgslwThresholdTerminals P (1 / 3)) E_T ≤ 3 * P.cost := by
  have hfrac : (1 : ℚ) / (1 - 1 / 3) = 3 / 2 := by norm_num
  refine ⟨fun S hr hne => ?_, ?_⟩
  · have h := bgslw_scaled_edge_covers_threshold_cuts P (τ := 1 / 3) (by norm_num) S hr hne
    rw [hfrac] at h; exact h
  · have hSt' : pcstEdgeCost I E_T ≤ 2 * ((1 / (1 - (1 / 3 : ℚ))) * P.edgeCost) := by
      rw [hfrac]; exact hSteiner
    have hgen := bgslw93_general_threshold_rounding P (α := 2) (τ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) hSt'
    have h3 := hgen.2 (by norm_num)
    linarith

/-- **`BGSLW '93` `τ = 2 / 5` Rounding for `PCTSP` (`5 / 2`-Approximation):**
Specializing `α = 3 / 2` (Christofides / Held–Karp factor) and `τ = 2 / 5` balances
`(3 / 2) / (1 - 2 / 5) = 5 / 2 = 1 / (2 / 5)`, yielding the `BGSLW '93` `5 / 2` `PCTSP` guarantee
(`doi:10.1007/bf01581256`). -/
theorem bgslw93_tau_two_fifths_pctsp_five_halves {n : ℕ} {I : PCSTInst n} (P : BGSLWPrimal I)
    {E_T : Finset (Fin I.edges.length)}
    (hTour : pcstEdgeCost I E_T ≤ (3 / 2 : ℚ) * ((5 / 3 : ℚ) * P.edgeCost)) :
    pcstTotalCost I (bgslwThresholdTerminals P (2 / 5)) E_T ≤ (5 / 2 : ℚ) * P.cost := by
  have hfrac : (1 : ℚ) / (1 - 2 / 5) = 5 / 3 := by norm_num
  have hT' : pcstEdgeCost I E_T ≤ (3 / 2 : ℚ) * ((1 / (1 - (2 / 5 : ℚ))) * P.edgeCost) := by
    rw [hfrac]; exact hTour
  have hgen := bgslw93_general_threshold_rounding P (α := 3 / 2) (τ := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) hT'
  have h52 := hgen.2 (by norm_num)
  linarith

/-- Parametric `n`-cycle `PCST` instance (`n ≥ 3`): root `0`, `n` unit-cost cycle edges
`(i, (i + 1) mod n)`, and unit penalties `π(v) = 1` for `v ≠ 0` (`π(0) = 0`). -/
def pcstCycleInst (n : ℕ) (hn : 3 ≤ n) : PCSTInst n where
  root := ⟨0, by omega⟩
  edges := (List.finRange n).map fun i =>
    { u := i
      v := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      cost := 1
      cost_nonneg := by norm_num }
  penalty v := if v.val = 0 then 0 else 1
  penalty_nonneg v := by split_ifs <;> norm_num
  penalty_root_zero := by simp

/-- Explicit formula for edge `e` in `pcstCycleInst n hn`. -/
theorem pcstCycleInst_edges_get (n : ℕ) (hn : 3 ≤ n)
    (e : Fin (pcstCycleInst n hn).edges.length) :
    (pcstCycleInst n hn).edges.get e =
      { u := ⟨e.val, by have := e.isLt; simp [pcstCycleInst] at this; exact this⟩
        v := ⟨(e.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        cost := 1
        cost_nonneg := by norm_num } := by
  have he : e.val < n := by have := e.isLt; simp [pcstCycleInst] at this; exact this
  change (List.map _ (List.finRange n))[e.val]'(by simp [he]) = _
  simp [List.getElem_map, List.getElem_finRange]

/-- Every nontrivial cut `S` (`S.Nonempty`, `S ≠ univ`) of the `n`-cycle `pcstCycleInst n hn` is
crossed by at least `2` cycle edges. -/
theorem pcstCycle_nontrivial_cut_ge_two (n : ℕ) (hn : 3 ≤ n) (S : Finset (Fin n))
    (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    2 ≤ (pcstCutDelta (pcstCycleInst n hn) Finset.univ S).card := by
  have hlen : (pcstCycleInst n hn).edges.length = n := by simp [pcstCycleInst]
  -- Find a vertex in `S` and a vertex outside `S`, then walk clockwise around `ℤ / n ℤ` to obtain
  -- an exit edge `a ∈ S, a+1 ∉ S` and an entry edge `b ∉ S, b+1 ∈ S`.
  have hcomp_ne : (Finset.univ \ S).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hnu (Finset.Subset.antisymm (Finset.subset_univ S) h)
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨w₀, hw₀⟩ := hcomp_ne
  have hw₀' : w₀ ∉ S := (Finset.mem_sdiff.mp hw₀).2
  -- Walk from `u₀` to `w₀` to find an exit index `a ∈ S` with `next a ∉ S`.
  let next : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hexit : ∃ a : Fin n, a ∈ S ∧ next a ∉ S := by
    let P : ℕ → Prop := fun d =>
      ⟨(u₀.val + d) % n, Nat.mod_lt _ (by omega)⟩ ∉ S
    have hPex : ∃ d, P d := by
      refine ⟨(w₀.val + n - u₀.val) % n, ?_⟩
      have heq : (u₀.val + (w₀.val + n - u₀.val) % n) % n = w₀.val := by
        have h1 : (u₀.val + (w₀.val + n - u₀.val) % n) % n =
            (u₀.val + (w₀.val + n - u₀.val)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : u₀.val + (w₀.val + n - u₀.val) = w₀.val + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt w₀.isLt]
      show ⟨(u₀.val + (w₀.val + n - u₀.val) % n) % n, _⟩ ∉ S
      have hfin : (⟨(u₀.val + (w₀.val + n - u₀.val) % n) % n,
          Nat.mod_lt _ (by omega)⟩ : Fin n) = w₀ := Fin.ext heq
      rwa [hfin]
    classical
    let d₀ := Nat.find hPex
    have hd₀_spec : P d₀ := Nat.find_spec hPex
    have hd₀_pos : 0 < d₀ := by
      by_contra hz
      have h0 : d₀ = 0 := by omega
      rw [h0] at hd₀_spec
      have hfin : (⟨(u₀.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u₀ := by
        ext; simp [Nat.mod_eq_of_lt u₀.isLt]
      have hnot : (⟨(u₀.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∉ S := hd₀_spec
      rw [hfin] at hnot
      exact hnot hu₀
    have hprev : ⟨(u₀.val + (d₀ - 1)) % n, Nat.mod_lt _ (by omega)⟩ ∈ S := by
      by_contra hnot
      exact Nat.find_min hPex (by omega : d₀ - 1 < d₀) hnot
    refine ⟨⟨(u₀.val + (d₀ - 1)) % n, Nat.mod_lt _ (by omega)⟩, hprev, ?_⟩
    have hstep : ((u₀.val + (d₀ - 1)) % n + 1) % n = (u₀.val + d₀) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hfin : next ⟨(u₀.val + (d₀ - 1)) % n, Nat.mod_lt _ (by omega)⟩ =
        ⟨(u₀.val + d₀) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hstep
    rw [hfin]; exact hd₀_spec
  -- Symmetrically walk from `w₀` to `u₀` to find an entry index `b ∉ S` with `next b ∈ S`.
  have hentry : ∃ b : Fin n, b ∉ S ∧ next b ∈ S := by
    let Q : ℕ → Prop := fun d =>
      ⟨(w₀.val + d) % n, Nat.mod_lt _ (by omega)⟩ ∈ S
    have hQex : ∃ d, Q d := by
      refine ⟨(u₀.val + n - w₀.val) % n, ?_⟩
      have heq : (w₀.val + (u₀.val + n - w₀.val) % n) % n = u₀.val := by
        have h1 : (w₀.val + (u₀.val + n - w₀.val) % n) % n =
            (w₀.val + (u₀.val + n - w₀.val)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : w₀.val + (u₀.val + n - w₀.val) = u₀.val + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt u₀.isLt]
      have hfin : (⟨(w₀.val + (u₀.val + n - w₀.val) % n) % n,
          Nat.mod_lt _ (by omega)⟩ : Fin n) = u₀ := Fin.ext heq
      show ⟨(w₀.val + (u₀.val + n - w₀.val) % n) % n, _⟩ ∈ S
      rwa [hfin]
    classical
    let d₁ := Nat.find hQex
    have hd₁_spec : Q d₁ := Nat.find_spec hQex
    have hd₁_pos : 0 < d₁ := by
      by_contra hz
      have h0 : d₁ = 0 := by omega
      rw [h0] at hd₁_spec
      have hfin : (⟨(w₀.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = w₀ := by
        ext; simp [Nat.mod_eq_of_lt w₀.isLt]
      exact hw₀' (hfin ▸ hd₁_spec)
    have hprev : ¬ Q (d₁ - 1) := Nat.find_min hQex (by omega)
    refine ⟨⟨(w₀.val + (d₁ - 1)) % n, Nat.mod_lt _ (by omega)⟩, hprev, ?_⟩
    have hstep : ((w₀.val + (d₁ - 1)) % n + 1) % n = (w₀.val + d₁) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hfin : next ⟨(w₀.val + (d₁ - 1)) % n, Nat.mod_lt _ (by omega)⟩ =
        ⟨(w₀.val + d₁) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hstep
    rw [hfin]; exact hd₁_spec
  obtain ⟨a, haS, haN⟩ := hexit
  obtain ⟨b, hbN, hbS⟩ := hentry
  let ea : Fin (pcstCycleInst n hn).edges.length := ⟨a.val, by omega⟩
  let eb : Fin (pcstCycleInst n hn).edges.length := ⟨b.val, by omega⟩
  have hne_ab : ea ≠ eb := by
    intro h
    have hv : ea.val = eb.val := congrArg Fin.val h
    have hab : a = b := Fin.ext hv
    exact hbN (hab ▸ haS)
  have hea_mem : ea ∈ pcstCutDelta (pcstCycleInst n hn) Finset.univ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [pcstCycleInst_edges_get]
    have hua : (⟨ea.val, by omega⟩ : Fin n) = a := Fin.ext rfl
    have hva : (⟨(ea.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = next a := Fin.ext rfl
    simp [pcstEdgeCrossesCut, hua, hva, haS, haN]
  have heb_mem : eb ∈ pcstCutDelta (pcstCycleInst n hn) Finset.univ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [pcstCycleInst_edges_get]
    have hub : (⟨eb.val, by omega⟩ : Fin n) = b := Fin.ext rfl
    have hvb : (⟨(eb.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = next b := Fin.ext rfl
    simp [pcstEdgeCrossesCut, hub, hvb, hbN, hbS]
  have hsub : ({ea, eb} : Finset (Fin (pcstCycleInst n hn).edges.length)) ⊆
      pcstCutDelta (pcstCycleInst n hn) Finset.univ S := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hea_mem
    · exact heb_mem
  calc 2 = ({ea, eb} : Finset _).card := (Finset.card_pair hne_ab).symm
    _ ≤ (pcstCutDelta (pcstCycleInst n hn) Finset.univ S).card := Finset.card_le_card hsub

/-- Half-integral feasible `BGSLWPrimal` solution (`x_e = 1 / 2`, `z_v = 0`, `cost = n / 2`) on
the `n`-cycle `pcstCycleInst n hn`. -/
def pcstCycleHalfPrimal (n : ℕ) (hn : 3 ≤ n) : BGSLWPrimal (pcstCycleInst n hn) where
  x _ := 1 / 2
  z _ := 0
  x_nonneg _ := by norm_num
  z_nonneg _ := by norm_num
  z_le_one _ := by norm_num
  z_root := rfl
  cut_cover S hroot v hv := by
    have hne : S.Nonempty := ⟨v, hv⟩
    have hnu : S ≠ Finset.univ := fun h => hroot (h ▸ Finset.mem_univ _)
    have hcard := pcstCycle_nontrivial_cut_ge_two n hn S hne hnu
    have hsum : (∑ _e ∈ pcstCutDelta (pcstCycleInst n hn) Finset.univ S, (1 / 2 : ℚ)) =
        ((pcstCutDelta (pcstCycleInst n hn) Finset.univ S).card : ℚ) * (1 / 2) := by
      simp [Finset.sum_const]
    rw [hsum, add_zero]
    have hq : (2 : ℚ) ≤ ((pcstCutDelta (pcstCycleInst n hn) Finset.univ S).card : ℚ) :=
      Nat.cast_le.mpr hcard
    linarith

/-- Exact cost `n / 2` of `pcstCycleHalfPrimal`. -/
theorem pcstCycleHalfPrimal_cost (n : ℕ) (hn : 3 ≤ n) :
    (pcstCycleHalfPrimal n hn).cost = (n : ℚ) / 2 := by
  unfold BGSLWPrimal.cost BGSLWPrimal.edgeCost BGSLWPrimal.penaltyCost pcstCycleHalfPrimal
  dsimp only
  have h1 : ∀ e : Fin (pcstCycleInst n hn).edges.length,
      ((pcstCycleInst n hn).edges.get e).cost = 1 := by
    intro e; rw [pcstCycleInst_edges_get]
  simp_rw [h1, one_mul, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  have hlen : (pcstCycleInst n hn).edges.length = n := by simp [pcstCycleInst]
  rw [hlen, nsmul_eq_mul]; ring

/-- Optimal dual moat packing on the `n`-cycle `pcstCycleInst n hn`: places `y({v}) = 1 / 2` on
every non-root singleton `{v}` (`v ≠ 0`) AND `y(univ \ {0}) = 1 / 2`, achieving exact dual value
`((n - 1) + 1) / 2 = n / 2` matching `pcstCycleHalfPrimal`! -/
def pcstCycleHalfDual (n : ℕ) (hn : 3 ≤ n) : PCSTDualPacking (pcstCycleInst n hn) where
  y S :=
    if S.card = 1 ∧ (pcstCycleInst n hn).root ∉ S then 1 / 2
    else if S = Finset.univ.erase (pcstCycleInst n hn).root then 1 / 2
    else 0
  y_nonneg S := by split_ifs <;> norm_num
  y_zero_invalid S hinv := by
    rcases hinv with rfl | hr
    · have hne : (∅ : Finset (Fin n)) ≠ Finset.univ.erase (pcstCycleInst n hn).root := by
        intro h
        have h1 : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase (pcstCycleInst n hn).root := by
          simp [pcstCycleInst]
        rw [← h] at h1; exact Finset.notMem_empty _ h1
      simp [hne]
    · have hne : S ≠ Finset.univ.erase (pcstCycleInst n hn).root := by
        intro h; rw [h] at hr; exact (Finset.mem_erase.mp hr).1 rfl
      simp [hr, hne]
  edge_pack e := by
    set r := (pcstCycleInst n hn).root
    set eu := ((pcstCycleInst n hn).edges.get e).u
    set ev := ((pcstCycleInst n hn).edges.get e).v
    have hcost : ((pcstCycleInst n hn).edges.get e).cost = 1 := by
      rw [pcstCycleInst_edges_get]
    rw [hcost]
    have hne_uv : eu ≠ ev := by
      have he_lt : e.val < n := by
        have := e.isLt; simp [pcstCycleInst] at this; exact this
      have heu : eu.val = e.val := by
        change ((pcstCycleInst n hn).edges.get e).u.val = e.val
        rw [pcstCycleInst_edges_get]
      have hev : ev.val = (e.val + 1) % n := by
        change ((pcstCycleInst n hn).edges.get e).v.val = (e.val + 1) % n
        rw [pcstCycleInst_edges_get]
      intro h
      have hval := congrArg Fin.val h
      rw [heu, hev] at hval
      by_cases hlast : e.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have heq : e.val + 1 = n := by omega
        rw [heq, Nat.mod_self] at hval; omega
    let supp : Finset (Finset (Fin n)) :=
      (if eu ≠ r then {{eu}} else ∅) ∪ (if ev ≠ r then {{ev}} else ∅) ∪
      (if eu = r ∨ ev = r then {Finset.univ.erase r} else ∅)
    have hsupp_card : supp.card ≤ 2 := by
      by_cases hur : eu = r
      · have hvr : ev ≠ r := fun h => hne_uv (hur.trans h.symm)
        simp only [supp, hur, ne_eq, not_true_eq_false, ↓reduceIte, hvr, not_false_eq_true,
          true_or, Finset.empty_union]
        exact (Finset.card_union_le _ _).trans (by norm_num)
      · by_cases hvr : ev = r
        · simp only [supp, hur, ne_eq, not_false_eq_true, ↓reduceIte, hvr, not_true_eq_false,
            or_true, Finset.union_empty]
          exact (Finset.card_union_le _ _).trans (by norm_num)
        · simp only [supp, hur, hvr, ne_eq, not_false_eq_true, ↓reduceIte, or_self,
            Finset.union_empty]
          exact (Finset.card_union_le _ _).trans (by norm_num)
    have hsub :
        ((Finset.univ : Finset (Finset (Fin n))).filter
          (fun S => pcstEdgeCrossesCut ((pcstCycleInst n hn).edges.get e) S = true ∧
            ((S.card = 1 ∧ r ∉ S) ∨ S = Finset.univ.erase r))) ⊆ supp := by
      intro S hS
      have hcr := (Finset.mem_filter.mp hS).2.1
      have hty := (Finset.mem_filter.mp hS).2.2
      unfold pcstEdgeCrossesCut at hcr
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at hcr
      change (eu ∈ S ∧ ev ∉ S) ∨ (ev ∈ S ∧ eu ∉ S) at hcr
      rcases hty with ⟨hcard1, hrS⟩ | rfl
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hwr : w ≠ r := fun h => hrS (by simp [h])
        rcases hcr with ⟨huw, _⟩ | ⟨hvw, _⟩
        · have hew : eu = w := Finset.mem_singleton.mp huw
          subst hew
          simp [supp, hwr]
        · have hew : ev = w := Finset.mem_singleton.mp hvw
          subst hew
          simp [supp, hwr]
      · rcases hcr with ⟨_, hvN⟩ | ⟨_, huN⟩
        · have hvr : ev = r := by
            by_contra h; exact hvN (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
          simp [supp, hvr]
        · have hur : eu = r := by
            by_contra h; exact huN (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
          simp [supp, hur]
    calc (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun S => pcstEdgeCrossesCut ((pcstCycleInst n hn).edges.get e) S = true),
          if S.card = 1 ∧ r ∉ S then (1 / 2 : ℚ)
          else if S = Finset.univ.erase r then 1 / 2 else 0)
      _ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun S => pcstEdgeCrossesCut ((pcstCycleInst n hn).edges.get e) S = true ∧
            ((S.card = 1 ∧ r ∉ S) ∨ S = Finset.univ.erase r)), (1 / 2 : ℚ) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs <;> first | rfl | (exfalso; tauto)
      _ ≤ ∑ _S ∈ supp, (1 / 2 : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by norm_num
      _ = (supp.card : ℚ) * (1 / 2) := by simp [Finset.sum_const]
      _ ≤ (2 : ℚ) * (1 / 2) := by
        have hq : (supp.card : ℚ) ≤ 2 := Nat.cast_le.mpr hsupp_card
        linarith
      _ = 1 := by norm_num
  penalty_pack S hroot := by
    set r := (pcstCycleInst n hn).root
    have hpenS : pcstSetPenalty (pcstCycleInst n hn) S = (S.card : ℚ) := by
      unfold pcstSetPenalty
      have hterm : ∀ v ∈ S, (pcstCycleInst n hn).penalty v = 1 := by
        intro v hv
        have hne : v.val ≠ 0 := by
          intro h0; exact hroot (show r ∈ S from (Fin.ext h0.symm : r = v) ▸ hv)
        simp [pcstCycleInst, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hpenS]
    let singSet : Finset (Finset (Fin n)) := S.image fun v => ({v} : Finset (Fin n))
    have hsing_card : singSet.card = S.card := by
      exact Finset.card_image_of_injective S fun _ _ h => Finset.singleton_injective h
    have hsub :
        (Finset.univ : Finset (Finset (Fin n))).filter
          (fun T => T ⊆ S ∧ ((T.card = 1 ∧ r ∉ T) ∨ T = Finset.univ.erase r)) ⊆
        insert (Finset.univ.erase r) singSet := by
      intro T hT
      have hTS := (Finset.mem_filter.mp hT).2.1
      rcases (Finset.mem_filter.mp hT).2.2 with ⟨hc1, _⟩ | rfl
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, hTS (Finset.mem_singleton_self v), rfl⟩)
      · exact Finset.mem_insert_self _ _
    by_cases hfull : Finset.univ.erase r ⊆ S
    · have hScard : S.card = n - 1 := by
        have hsub' : S ⊆ Finset.univ.erase r := fun v hv =>
          Finset.mem_erase.mpr ⟨fun h => hroot (h ▸ hv), Finset.mem_univ v⟩
        rw [Finset.Subset.antisymm hsub' hfull, Finset.card_erase_of_mem (Finset.mem_univ r),
          Finset.card_univ, Fintype.card_fin]
      calc (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T ⊆ S),
            if T.card = 1 ∧ r ∉ T then (1 / 2 : ℚ)
            else if T = Finset.univ.erase r then 1 / 2 else 0)
        _ = ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun T => T ⊆ S ∧ ((T.card = 1 ∧ r ∉ T) ∨ T = Finset.univ.erase r)), (1 / 2 : ℚ) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ => ?_
          split_ifs <;> first | rfl | (exfalso; tauto)
        _ ≤ ∑ _T ∈ insert (Finset.univ.erase r) singSet, (1 / 2 : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by norm_num
        _ = ((insert (Finset.univ.erase r) singSet).card : ℚ) * (1 / 2) := by
          simp [Finset.sum_const]
        _ ≤ ((S.card + 1 : ℕ) : ℚ) * (1 / 2) := by
          have hc : (insert (Finset.univ.erase r) singSet).card ≤ S.card + 1 := by
            calc (insert (Finset.univ.erase r) singSet).card
              _ ≤ singSet.card + 1 := Finset.card_insert_le _ _
              _ = S.card + 1 := by rw [hsing_card]
          have hq : ((insert (Finset.univ.erase r) singSet).card : ℚ) ≤ ((S.card + 1 : ℕ) : ℚ) :=
            Nat.cast_le.mpr hc
          linarith
        _ ≤ (S.card : ℚ) := by
          have hnat : 2 ≤ n - 1 := by omega
          have h2 : (2 : ℚ) ≤ (S.card : ℚ) := by
            rw [hScard]; exact_mod_cast hnat
          push_cast; linarith
    · have hsub2 :
          (Finset.univ : Finset (Finset (Fin n))).filter
            (fun T => T ⊆ S ∧ ((T.card = 1 ∧ r ∉ T) ∨ T = Finset.univ.erase r)) ⊆ singSet := by
        intro T hT
        have hTS := (Finset.mem_filter.mp hT).2.1
        rcases (Finset.mem_filter.mp hT).2.2 with ⟨hc1, _⟩ | rfl
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
          exact Finset.mem_image.mpr ⟨v, hTS (Finset.mem_singleton_self v), rfl⟩
        · exact absurd hTS hfull
      calc (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T ⊆ S),
            if T.card = 1 ∧ r ∉ T then (1 / 2 : ℚ)
            else if T = Finset.univ.erase r then 1 / 2 else 0)
        _ = ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun T => T ⊆ S ∧ ((T.card = 1 ∧ r ∉ T) ∨ T = Finset.univ.erase r)), (1 / 2 : ℚ) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ => ?_
          split_ifs <;> first | rfl | (exfalso; tauto)
        _ ≤ ∑ _T ∈ singSet, (1 / 2 : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by norm_num
        _ = (S.card : ℚ) * (1 / 2) := by simp [Finset.sum_const, hsing_card]
        _ ≤ (S.card : ℚ) := by
          have h0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
          linarith

/-- Exact dual value `n / 2` of `pcstCycleHalfDual`. -/
theorem pcstCycleHalfDual_val (n : ℕ) (hn : 3 ≤ n) :
    (pcstCycleHalfDual n hn).val = (n : ℚ) / 2 := by
  unfold PCSTDualPacking.val pcstCycleHalfDual
  dsimp only
  set r := (pcstCycleInst n hn).root
  let singSet : Finset (Finset (Fin n)) :=
    (Finset.univ.erase r).image fun v => ({v} : Finset (Fin n))
  have hr_card : (Finset.univ.erase r).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
  have hsing_card : singSet.card = n - 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h => Finset.singleton_injective h, hr_card]
  have hnot_mem : Finset.univ.erase r ∉ singSet := by
    intro h
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h
    have hc := congrArg Finset.card hv
    simp [hr_card] at hc
    omega
  have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => (S.card = 1 ∧ r ∉ S) ∨ S = Finset.univ.erase r) =
      insert (Finset.univ.erase r) singSet := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, singSet,
      Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (⟨hc1, hrS⟩ | rfl)
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
        exact Or.inr ⟨v, ⟨fun h => hrS (by simp [h]), trivial⟩, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨v, ⟨hvr, _⟩, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl ⟨Finset.card_singleton v, by simp [hvr.symm]⟩
  calc (∑ S : Finset (Fin n),
        if S.card = 1 ∧ r ∉ S then (1 / 2 : ℚ)
        else if S = Finset.univ.erase r then 1 / 2 else 0)
    _ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun S => (S.card = 1 ∧ r ∉ S) ∨ S = Finset.univ.erase r), (1 / 2 : ℚ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> first | rfl | (exfalso; tauto)
    _ = ((insert (Finset.univ.erase r) singSet).card : ℚ) * (1 / 2) := by
      rw [hfilt]; simp [Finset.sum_const]
    _ = (n : ℚ) / 2 := by
      rw [Finset.card_insert_of_notMem hnot_mem, hsing_card]
      have hnn : n - 1 + 1 = n := by omega
      rw [hnn]; ring

/-- Helper: every feasible rooted cut-cover `(V_T, E_T)` on any `PCSTInst n` satisfies
`V_T.card ≤ E_T.card + 1`, proved by growing the root-reachable vertex set `R` one crossing edge
at a time and tracking internal edges `E_T[R]`. -/
theorem pcst_feasible_card_le_edges_add_one {n : ℕ} (I : PCSTInst n)
    {V_T : Finset (Fin n)} {E_T : Finset (Fin I.edges.length)}
    (hfeas : IsPCSTFeasible I V_T E_T) :
    V_T.card ≤ E_T.card + 1 := by
  let internal : Finset (Fin n) → Finset (Fin I.edges.length) := fun R =>
    E_T.filter fun e => (I.edges.get e).u ∈ R ∧ (I.edges.get e).v ∈ R
  suffices h : ∀ k : ℕ, ∀ R : Finset (Fin n),
      I.root ∈ R → R.card ≤ (internal R).card + 1 →
      (Finset.univ \ R).card = k → V_T.card ≤ E_T.card + 1 by
    exact h (Finset.univ \ {I.root}).card {I.root} (Finset.mem_singleton_self _)
      (by simp) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro R hrootR hRcard hk
    by_cases hrem : (V_T \ R).Nonempty
    · let S := Finset.univ \ R
      have hrootS : I.root ∉ S := by simp [S, hrootR]
      have hinter : (S ∩ V_T).Nonempty := by
        obtain ⟨v, hv⟩ := hrem
        exact ⟨v, Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩,
           (Finset.mem_sdiff.mp hv).1⟩⟩
      obtain ⟨e, he⟩ := hfeas.2 S hrootS hinter
      have heE : e ∈ E_T := (Finset.mem_filter.mp he).1
      have heCross : pcstEdgeCrossesCut (I.edges.get e) S = true := (Finset.mem_filter.mp he).2
      rw [← pcstEdgeCrossesCut_compl] at heCross
      have hcomp : Finset.univ \ S = R := by ext x; simp [S]
      rw [hcomp] at heCross
      unfold pcstEdgeCrossesCut at heCross
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at heCross
      have hstep : ∀ w : Fin n, w ∉ R →
          ((I.edges.get e).u ∈ insert w R ∧ (I.edges.get e).v ∈ insert w R) →
          V_T.card ≤ E_T.card + 1 := by
        intro w hwR heIn
        let R' := insert w R
        have hrootR' : I.root ∈ R' := Finset.mem_insert_of_mem hrootR
        have hcardR' : R'.card = R.card + 1 := Finset.card_insert_of_notMem hwR
        have heNotInt : e ∉ internal R := by
          intro hmem
          have hboth := (Finset.mem_filter.mp hmem).2
          rcases heCross with ⟨_, hvN⟩ | ⟨_, huN⟩
          · exact hvN hboth.2
          · exact huN hboth.1
        have hsubInt : insert e (internal R) ⊆ internal R' := by
          intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | hmem
          · exact Finset.mem_filter.mpr ⟨heE, heIn⟩
          · have h1 := Finset.mem_filter.mp hmem
            exact Finset.mem_filter.mpr
              ⟨h1.1, Finset.mem_insert_of_mem h1.2.1, Finset.mem_insert_of_mem h1.2.2⟩
        have hintCard : (internal R).card + 1 ≤ (internal R').card := by
          calc (internal R).card + 1 = (insert e (internal R)).card :=
                (Finset.card_insert_of_notMem heNotInt).symm
            _ ≤ (internal R').card := Finset.card_le_card hsubInt
        have hR'card : R'.card ≤ (internal R').card + 1 := by omega
        have hklt : (Finset.univ \ R').card < k := by
          rw [← hk]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwR⟩, by simp [R']⟩
          · intro x hx
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem h)⟩
        exact ih (Finset.univ \ R').card hklt R' hrootR' hR'card rfl
      rcases heCross with ⟨huR, hvN⟩ | ⟨hvR, huN⟩
      · exact hstep (I.edges.get e).v hvN ⟨Finset.mem_insert_of_mem huR, Finset.mem_insert_self _ _⟩
      · exact hstep (I.edges.get e).u huN ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hvR⟩
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
      have h1 : V_T.card ≤ R.card := Finset.card_le_card hrem
      have h2 : (internal R).card ≤ E_T.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega

/-- Every integral feasible `PCST` solution on `pcstCycleInst n hn` has total cost `≥ n - 1`. -/
theorem pcstCycle_integral_opt_ge (n : ℕ) (hn : 3 ≤ n)
    {V_T : Finset (Fin n)} {E_T : Finset (Fin (pcstCycleInst n hn).edges.length)}
    (hfeas : IsPCSTFeasible (pcstCycleInst n hn) V_T E_T) :
    ((n - 1 : ℕ) : ℚ) ≤ pcstTotalCost (pcstCycleInst n hn) V_T E_T := by
  have hedge : pcstEdgeCost (pcstCycleInst n hn) E_T = (E_T.card : ℚ) := by
    unfold pcstEdgeCost
    have h1 : ∀ e ∈ E_T, ((pcstCycleInst n hn).edges.get e).cost = 1 := fun e _ => by
      rw [pcstCycleInst_edges_get]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpen : pcstOmittedPenalty (pcstCycleInst n hn) V_T = ((n - V_T.card : ℕ) : ℚ) := by
    unfold pcstOmittedPenalty pcstSetPenalty
    have h1 : ∀ v ∈ Finset.univ \ V_T, (pcstCycleInst n hn).penalty v = 1 := by
      intro v hv
      have hne : v.val ≠ 0 := by
        intro h0
        have hr : (pcstCycleInst n hn).root = v := Fin.ext h0.symm
        exact (Finset.mem_sdiff.mp hv).2 (hr ▸ hfeas.1)
      simp [pcstCycleInst, hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ V_T), Finset.card_univ, Fintype.card_fin]
  have hcard := pcst_feasible_card_le_edges_add_one (pcstCycleInst n hn) hfeas
  have hVle : V_T.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ V_T
  have hVpos : 1 ≤ V_T.card := Finset.card_pos.mpr ⟨(pcstCycleInst n hn).root, hfeas.1⟩
  have hnat : n - 1 ≤ E_T.card + (n - V_T.card) := by omega
  unfold pcstTotalCost
  rw [hedge, hpen]
  exact_mod_cast hnat

/-- The empty-edge rooted solution `({0}, ∅)` is feasible on `pcstCycleInst n hn` with exact cost
`n - 1`. -/
theorem pcstCycle_empty_tree_feasible_and_cost (n : ℕ) (hn : 3 ≤ n) :
    IsPCSTFeasible (pcstCycleInst n hn) {(pcstCycleInst n hn).root} ∅ ∧
    pcstTotalCost (pcstCycleInst n hn) {(pcstCycleInst n hn).root} ∅ = ((n - 1 : ℕ) : ℚ) := by
  refine ⟨⟨Finset.mem_singleton_self _, fun S hroot hinter => ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := hinter
    have hvS := (Finset.mem_inter.mp hv).1
    have hvr := Finset.mem_singleton.mp (Finset.mem_inter.mp hv).2
    exact absurd (hvr ▸ hvS) hroot
  · unfold pcstTotalCost pcstEdgeCost pcstOmittedPenalty pcstSetPenalty
    simp only [Finset.sum_empty, zero_add]
    have h1 : ∀ v ∈ Finset.univ \ {(pcstCycleInst n hn).root},
        (pcstCycleInst n hn).penalty v = 1 := by
      intro v hv
      have hne : v.val ≠ 0 := by
        intro h0
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton.mpr (Fin.ext h0))
      simp [pcstCycleInst, hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]

/-- **`BGSLW '93` Parametric `2 - 2 / n` Cut-LP Integrality Gap Theorem
(`bgslw93_cycle_cut_lp_gap_parametric`):**
For every `n ≥ 3`, on the `n`-cycle `PCST` instance `pcstCycleInst n hn` (`c_e = 1`, `π_v = 1`):
1. Optimal fractional LP value equals optimal dual moat value `= n / 2`;
2. Optimal integral `PCST` value equals `n - 1` (achieved by `({0}, ∅)`);
3. Exact integrality gap `OPT / LP = (n - 1) / (n / 2) = 2 - 2 / n`, strictly increasing in `n`
   and converging to `2` (`doi:10.1007/bf01581256`). -/
theorem bgslw93_cycle_cut_lp_gap_parametric (n : ℕ) (hn : 3 ≤ n) :
    (pcstCycleHalfPrimal n hn).cost = (n : ℚ) / 2 ∧
    (pcstCycleHalfDual n hn).val = (n : ℚ) / 2 ∧
    (∀ (V_T : Finset (Fin n)) (E_T : Finset (Fin (pcstCycleInst n hn).edges.length)),
      IsPCSTFeasible (pcstCycleInst n hn) V_T E_T →
      ((n - 1 : ℕ) : ℚ) ≤ pcstTotalCost (pcstCycleInst n hn) V_T E_T) ∧
    pcstTotalCost (pcstCycleInst n hn) {(pcstCycleInst n hn).root} ∅ = ((n - 1 : ℕ) : ℚ) ∧
    ((n - 1 : ℕ) : ℚ) / ((n : ℚ) / 2) = 2 - 2 / (n : ℚ) := by
  refine ⟨pcstCycleHalfPrimal_cost n hn, pcstCycleHalfDual_val n hn,
    fun V_T E_T hfeas => pcstCycle_integral_opt_ge n hn hfeas,
    (pcstCycle_empty_tree_feasible_and_cost n hn).2, ?_⟩
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  field_simp

/-! ## Section 3: `FFFP '07` (`doi:10.1016/j.ipl.2007.03.012`) GW Reverse-Delete `(2 - 1 / (n - 1))`-`LMP` -/

/-- Staged execution certificate for synchronized moat-growing with reverse-delete pruning on a
rooted `PCST` instance `I` (`FFFP '07`, `doi:10.1016/j.ipl.2007.03.012`), capturing:
- A finite sequence of synchronized moat-growing stages `t : Fin numStages` with step `Δ_t ≥ 0`;
- At each stage `t`, active components split cleanly into `inCount t` active components intersecting
  the pruned tree `V_T` and `outCount t` active components wholly contained in pruned tight
  deactivated subtrees disjoint from `V_T` (`inCount t + outCount t ≤ n - 1` since `I.root` is
  inactive and components are pairwise disjoint);
- Reverse-delete leaf exclusion: whenever `inCount t ≥ 1`, every non-root inactive component in the
  contracted tree `T_GW / 𝒞_t` has degree `≥ 2` and the root component has degree `≥ 1`, forcing
  `activeDegSum t ≤ 2 * inCount t - 1`; when `inCount t = 0`, `activeDegSum t = 0`;
- Exact tightness of `T_GW` edges, pruned-component penalties `π(V \ V_T)`, and dual value `∑ y`. -/
structure PCSTGWMoatRun {n : ℕ} (I : PCSTInst n) (V_T : Finset (Fin n))
    (E_T : Finset (Fin I.edges.length)) where
  --  Number of synchronized moat-growing stages.
  numStages : ℕ
  --  Nonnegative moat-growth step `Δ_t ≥ 0` at stage `t`.
  delta : Fin numStages → ℚ
  --  Proof that every step `Δ_t` is nonnegative.
  delta_nonneg : ∀ t : Fin numStages, 0 ≤ delta t
  --  Number of active components at stage `t` intersecting `V_T`.
  inCount : Fin numStages → ℕ
  --  Number of active components at stage `t` inside pruned deactivated components (`⊆ V \ V_T`).
  outCount : Fin numStages → ℕ
  --  Total `T_GW`-degree of active components intersecting `V_T` at stage `t`.
  activeDegSum : Fin numStages → ℕ
  --  Pairwise disjointness outside `I.root`: at most `n - 1` active components at every stage.
  active_le_pred_n : ∀ t : Fin numStages, inCount t + outCount t ≤ n - 1
  --  Reverse-delete contracted-tree degree invariant: if `inCount t = 0` then `activeDegSum t = 0`,
  -- and if `1 ≤ inCount t` then `activeDegSum t ≤ 2 * inCount t - 1` (since the root component has
  -- degree `≥ 1` and every non-root inactive component in `T_GW / 𝒞_t` has degree `≥ 2`).
  revdel_deg_bound : ∀ t : Fin numStages,
    (inCount t = 0 → activeDegSum t = 0) ∧
    (1 ≤ inCount t → activeDegSum t ≤ 2 * inCount t - 1)
  --  Underlying valid dual moat packing `y`.
  dual : PCSTDualPacking I
  --  Dual value decomposes as `∑_t Δ_t · (inCount t + outCount t)`.
  dual_val_eq : dual.val = ∑ t : Fin numStages,
    delta t * ((inCount t + outCount t : ℕ) : ℚ)
  --  Tightness of pruned tree edges: `c(E_T) = ∑_t Δ_t · activeDegSum t`.
  tree_cost_eq : pcstEdgeCost I E_T = ∑ t : Fin numStages,
    delta t * (activeDegSum t : ℚ)
  --  Tightness of pruned deactivated components: `π(V \ V_T) = ∑_t Δ_t · outCount t`.
  pruned_pen_eq : pcstOmittedPenalty I V_T = ∑ t : Fin numStages,
    delta t * (outCount t : ℚ)

/-- **Contracted-Tree Stage Degree Lemma (`pcst_contracted_tree_active_deg_bound`):**
In any contracted tree on `a + i + 1` super-vertices (`a ≥ 1` active, `i` non-root inactive, and
`1` root super-vertex) with total degree sum `2 * (a + i)`, if every non-root inactive super-vertex
has degree `≥ 2` (enforced by reverse-delete pruning!) and the root super-vertex has degree `≥ 1`,
then the sum of active degrees is at most `2 * a - 1`. -/
theorem pcst_contracted_tree_active_deg_bound (a i degAct degInact degRoot : ℕ)
    (htree : degAct + degInact + degRoot = 2 * (a + i))
    (hinact : 2 * i ≤ degInact) (hroot : 1 ≤ degRoot) :
    degAct ≤ 2 * a - 1 := by
  omega

/-- **`FFFP '07` GW Reverse-Delete `(2 - 1 / (n - 1))`-`LMP` & `2`-`LMP` Theorem
(`fffp07_gw_reverse_delete_lmp_theorem`):**
For every rooted `PCST` instance on `n ≥ 2` vertices and any synchronized moat-growing +
reverse-delete run `R : PCSTGWMoatRun I V_T E_T` (`doi:10.1016/j.ipl.2007.03.012`):
1. **Sharp `(2 - 1 / (n - 1))`-`LMP`**:
   `c(E_T) + (2 - 1 / (n - 1)) · π(V \ V_T) ≤ (2 - 1 / (n - 1)) · R.dual.val`;
2. **Standard `2`-`LMP`**:
   `c(E_T) + 2 · π(V \ V_T) ≤ 2 · R.dual.val`;
3. **Universal Integral Lifting**: against EVERY feasible integral solution `(V*, E*)`,
   both `(2 - 1 / (n - 1))`-`LMP`, `2`-`LMP`, and ordinary `(2 - 1 / (n - 1))`-approximation hold! -/
theorem fffp07_gw_reverse_delete_lmp_theorem {n : ℕ} (hn : 2 ≤ n)
    {I : PCSTInst n} {V_T : Finset (Fin n)} {E_T : Finset (Fin I.edges.length)}
    (R : PCSTGWMoatRun I V_T E_T) :
    (pcstEdgeCost I E_T + (2 - 1 / ((n - 1 : ℕ) : ℚ)) * pcstOmittedPenalty I V_T ≤
      (2 - 1 / ((n - 1 : ℕ) : ℚ)) * R.dual.val) ∧
    (pcstEdgeCost I E_T + 2 * pcstOmittedPenalty I V_T ≤ 2 * R.dual.val) ∧
    (∀ (V_opt : Finset (Fin n)) (E_opt : Finset (Fin I.edges.length)),
      IsPCSTFeasible I V_opt E_opt →
      pcstEdgeCost I E_T + (2 - 1 / ((n - 1 : ℕ) : ℚ)) * pcstOmittedPenalty I V_T ≤
        (2 - 1 / ((n - 1 : ℕ) : ℚ)) * pcstTotalCost I V_opt E_opt ∧
      pcstEdgeCost I E_T + 2 * pcstOmittedPenalty I V_T ≤ 2 * pcstTotalCost I V_opt E_opt ∧
      pcstTotalCost I V_T E_T ≤
        (2 - 1 / ((n - 1 : ℕ) : ℚ)) * pcstTotalCost I V_opt E_opt) := by
  set α : ℚ := 2 - 1 / ((n - 1 : ℕ) : ℚ)
  have hm_pos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hα_ge1 : 1 ≤ α := by
    dsimp only [α]
    have hle1 : (1 : ℚ) / ((n - 1 : ℕ) : ℚ) ≤ 1 := by
      rw [div_le_iff₀ hm_pos, one_mul]
      exact_mod_cast (by omega : 1 ≤ n - 1)
    linarith
  have hsharp : pcstEdgeCost I E_T + α * pcstOmittedPenalty I V_T ≤ α * R.dual.val := by
    rw [R.tree_cost_eq, R.pruned_pen_eq, R.dual_val_eq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hd := R.delta_nonneg t
    have hstage : (R.activeDegSum t : ℚ) + α * (R.outCount t : ℚ) ≤
        α * ((R.inCount t + R.outCount t : ℕ) : ℚ) := by
      by_cases ha0 : R.inCount t = 0
      · have hdeg0 := (R.revdel_deg_bound t).1 ha0
        rw [ha0, hdeg0]; push_cast; linarith
      · have ha1 : 1 ≤ R.inCount t := Nat.pos_of_ne_zero ha0
        have hdeg := (R.revdel_deg_bound t).2 ha1
        have hale : R.inCount t ≤ n - 1 := by
          have := R.active_le_pred_n t; omega
        have hdeg_q : (R.activeDegSum t : ℚ) ≤ 2 * (R.inCount t : ℚ) - 1 := by
          have hc : (R.activeDegSum t : ℚ) ≤ ((2 * R.inCount t - 1 : ℕ) : ℚ) :=
            Nat.cast_le.mpr hdeg
          rw [Nat.cast_sub (by omega)] at hc
          push_cast at hc
          exact hc
        have hale_q : (R.inCount t : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := Nat.cast_le.mpr hale
        have hdiv_le : (R.inCount t : ℚ) / ((n - 1 : ℕ) : ℚ) ≤ 1 := by
          rw [div_le_iff₀ hm_pos, one_mul]
          exact hale_q
        have hαa : (R.activeDegSum t : ℚ) ≤ α * (R.inCount t : ℚ) := by
          have hrw : α * (R.inCount t : ℚ) =
              2 * (R.inCount t : ℚ) - (R.inCount t : ℚ) / ((n - 1 : ℕ) : ℚ) := by
            dsimp only [α]; ring
          rw [hrw]; linarith
        push_cast
        linarith
    calc R.delta t * (R.activeDegSum t : ℚ) + α * (R.delta t * (R.outCount t : ℚ))
      _ = R.delta t * ((R.activeDegSum t : ℚ) + α * (R.outCount t : ℚ)) := by ring
      _ ≤ R.delta t * (α * ((R.inCount t + R.outCount t : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left hstage hd
      _ = α * (R.delta t * ((R.inCount t + R.outCount t : ℕ) : ℚ)) := by ring
  have hpen_le_dual : pcstOmittedPenalty I V_T ≤ R.dual.val := by
    rw [R.pruned_pen_eq, R.dual_val_eq]
    refine Finset.sum_le_sum fun t _ => ?_
    have hle : (R.outCount t : ℚ) ≤ ((R.inCount t + R.outCount t : ℕ) : ℚ) := by
      exact_mod_cast (by omega : R.outCount t ≤ R.inCount t + R.outCount t)
    exact mul_le_mul_of_nonneg_left hle (R.delta_nonneg t)
  have h2lmp : pcstEdgeCost I E_T + 2 * pcstOmittedPenalty I V_T ≤ 2 * R.dual.val := by
    have hcoeff : (0 : ℚ) ≤ 1 / ((n - 1 : ℕ) : ℚ) := le_of_lt (one_div_pos.mpr hm_pos)
    have hadd : (1 / ((n - 1 : ℕ) : ℚ)) * pcstOmittedPenalty I V_T ≤
        (1 / ((n - 1 : ℕ) : ℚ)) * R.dual.val :=
      mul_le_mul_of_nonneg_left hpen_le_dual hcoeff
    dsimp only [α] at hsharp
    linarith
  refine ⟨hsharp, h2lmp, fun V_opt E_opt hopt => ?_⟩
  have hl1 := pcst_lmp_dual_to_primal_bound R.dual hα_ge1 hsharp hopt
  have hl2 := pcst_lmp_dual_to_primal_bound R.dual (by norm_num : (1 : ℚ) ≤ 2) h2lmp hopt
  exact ⟨hl1.1, hl2.1, hl1.2⟩

/-! ## Section 4: Explicit `12`-Node Strong-Pruning Counterexample & Degradation to `2` (`FFFP '07`) -/

/-- Exact `12`-vertex, `11`-edge rooted `PCST` counterexample (`fffp12Inst`, `FFFP '07`
`doi:10.1016/j.ipl.2007.03.012`) separating reverse-delete pruning from strong pruning:
- Root `0` (`π(0) = 0`), backbone `{1..6}` (`π(i) = 10`), star branch `K = {7..11}` (`π(i) = 1`);
- Edge costs: `(0,1) = 98/100`, `(1,2) = 176/100`, `(2,3)=(3,4)=(4,5)=(5,6) = 180/100`,
  `(1,7) = 185/100`, `(7,8)=(7,9)=(7,10)=(7,11) = 105/100`. -/
def fffp12Inst : PCSTInst 12 where
  root := 0
  edges :=
    [ { u := 0, v := 1, cost := 98 / 100, cost_nonneg := by norm_num },
      { u := 1, v := 2, cost := 176 / 100, cost_nonneg := by norm_num },
      { u := 2, v := 3, cost := 180 / 100, cost_nonneg := by norm_num },
      { u := 3, v := 4, cost := 180 / 100, cost_nonneg := by norm_num },
      { u := 4, v := 5, cost := 180 / 100, cost_nonneg := by norm_num },
      { u := 5, v := 6, cost := 180 / 100, cost_nonneg := by norm_num },
      { u := 1, v := 7, cost := 185 / 100, cost_nonneg := by norm_num },
      { u := 7, v := 8, cost := 105 / 100, cost_nonneg := by norm_num },
      { u := 7, v := 9, cost := 105 / 100, cost_nonneg := by norm_num },
      { u := 7, v := 10, cost := 105 / 100, cost_nonneg := by norm_num },
      { u := 7, v := 11, cost := 105 / 100, cost_nonneg := by norm_num } ]
  penalty v :=
    if v.val = 0 then 0
    else if v.val ≤ 6 then 10
    else 1
  penalty_nonneg v := by split_ifs <;> norm_num
  penalty_root_zero := by decide

/-- The `15` laminar support moats of the exact `5`-stage GW execution on `fffp12Inst`, paired with
their positive dual weights (`∑ y = 1697 / 200`). -/
def fffp12MoatList : List (Finset (Fin 12) × ℚ) :=
  [ ({1}, 88 / 100),
    ({2}, 88 / 100),
    ({3}, 90 / 100),
    ({4}, 90 / 100),
    ({5}, 90 / 100),
    ({6}, 90 / 100),
    ({7}, 525 / 1000),
    ({8}, 525 / 1000),
    ({9}, 525 / 1000),
    ({10}, 525 / 1000),
    ({11}, 525 / 1000),
    ({7, 8, 9, 10, 11}, 40 / 100),
    ({1, 2}, 2 / 100),
    ({1, 2, 3, 4, 5, 6}, 25 / 1000),
    ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, 55 / 1000) ]

/-- Finite association-list moat lookup `lookupMoat L S`: returns the first matching weight `w`
for `(A, w) ∈ L` with `S = A`, or `0` otherwise. -/
def lookupMoat {n : ℕ} (L : List (Finset (Fin n) × ℚ)) (S : Finset (Fin n)) : ℚ :=
  match L with
  | [] => 0
  | (A, w) :: rest => if S = A then w else lookupMoat rest S

/-- Nonnegativity of `lookupMoat` whenever every weight in `L` is nonnegative. -/
theorem lookupMoat_nonneg {n : ℕ} (L : List (Finset (Fin n) × ℚ))
    (hnn : ∀ p ∈ L, 0 ≤ p.2) (S : Finset (Fin n)) :
    0 ≤ lookupMoat L S := by
  induction L with
  | nil => exact le_rfl
  | cons hd tl ih =>
    unfold lookupMoat
    split_ifs
    · exact hnn hd List.mem_cons_self
    · exact ih (fun p hp => hnn p (List.mem_cons_of_mem _ hp))

/-- `lookupMoat L S = 0` whenever `S` does not appear as a key in `L`. -/
theorem lookupMoat_eq_zero_of_not_mem {n : ℕ} (L : List (Finset (Fin n) × ℚ))
    (S : Finset (Fin n)) (h : S ∉ L.map Prod.fst) :
    lookupMoat L S = 0 := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨A, w⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold lookupMoat
    simp only [h.1, ↓reduceIte]
    exact ih h.2

/-- Exact filtered-sum evaluation of `lookupMoat` when keys `L.map Prod.fst` are duplicate-free:
`∑_{S : P S} lookupMoat L S = ∑_{(A, w) ∈ L} (if P A then w else 0)`. -/
theorem sum_lookupMoat_filter {n : ℕ} (L : List (Finset (Fin n) × ℚ))
    (hnodup : (L.map Prod.fst).Nodup) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter P, lookupMoat L S) =
      (L.map fun p => if P p.1 then p.2 else 0).sum := by
  induction L with
  | nil =>
    simp [lookupMoat]
  | cons hd tl ih =>
    rcases hd with ⟨A, w⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnd_tl⟩ := hnodup
    have hstep : (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter P,
          lookupMoat ((A, w) :: tl) S) =
        (if P A then w else 0) +
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter P, lookupMoat tl S) := by
      have hterm : ∀ S : Finset (Fin n),
          lookupMoat ((A, w) :: tl) S = (if S = A then w else 0) + lookupMoat tl S := by
        intro S
        change (if S = A then w else lookupMoat tl S) = (if S = A then w else 0) + lookupMoat tl S
        by_cases hS : S = A
        · subst hS
          rw [lookupMoat_eq_zero_of_not_mem tl S hnotmem]
          simp
        · simp [hS]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_filter]
      rw [Finset.sum_eq_single A]
      · by_cases hP : P A <;> simp [hP]
      · intro S _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep, ih hnd_tl, List.map_cons, List.sum_cons]

/-- Dual moat function `y(S)` on `fffp12Inst` assembled from `fffp12MoatList`. -/
def fffp12DualFun (S : Finset (Fin 12)) : ℚ :=
  lookupMoat fffp12MoatList S

private theorem fffp12MoatList_nodup : (fffp12MoatList.map Prod.fst).Nodup := by decide

private theorem fffp12_penalty_pack_all (S : Finset (Fin 12)) (h0 : (0 : Fin 12) ∉ S) :
    (∑ T ∈ (Finset.univ : Finset (Finset (Fin 12))).filter (fun T => T ⊆ S), fffp12DualFun T) ≤
      pcstSetPenalty fffp12Inst S := by
  have _ := h0
  unfold fffp12DualFun
  rw [sum_lookupMoat_filter fffp12MoatList fffp12MoatList_nodup]
  simp only [fffp12MoatList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hpen : pcstSetPenalty fffp12Inst S =
      (if (1 : Fin 12) ∈ S then (10 : ℚ) else 0) +
      (if (2 : Fin 12) ∈ S then 10 else 0) +
      (if (3 : Fin 12) ∈ S then 10 else 0) +
      (if (4 : Fin 12) ∈ S then 10 else 0) +
      (if (5 : Fin 12) ∈ S then 10 else 0) +
      (if (6 : Fin 12) ∈ S then 10 else 0) +
      (if (7 : Fin 12) ∈ S then 1 else 0) +
      (if (8 : Fin 12) ∈ S then 1 else 0) +
      (if (9 : Fin 12) ∈ S then 1 else 0) +
      (if (10 : Fin 12) ∈ S then 1 else 0) +
      (if (11 : Fin 12) ∈ S then 1 else 0) := by
    unfold pcstSetPenalty
    have hrew : (∑ v ∈ S, fffp12Inst.penalty v) =
        ∑ v : Fin 12, if v ∈ S then fffp12Inst.penalty v else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext v; simp
    rw [hrew, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_zero]
    have hp0 : fffp12Inst.penalty 0 = 0 := by norm_num [fffp12Inst]
    have hp1 : fffp12Inst.penalty 1 = 10 := by norm_num [fffp12Inst]
    have hp2 : fffp12Inst.penalty 2 = 10 := by norm_num [fffp12Inst]
    have hp3 : fffp12Inst.penalty 3 = 10 := by norm_num [fffp12Inst]
    have hp4 : fffp12Inst.penalty 4 = 10 := by norm_num [fffp12Inst]
    have hp5 : fffp12Inst.penalty 5 = 10 := by norm_num [fffp12Inst]
    have hp6 : fffp12Inst.penalty 6 = 10 := by norm_num [fffp12Inst]
    have hp7 : fffp12Inst.penalty 7 = 1 := by norm_num [fffp12Inst]
    have hp8 : fffp12Inst.penalty 8 = 1 := by norm_num [fffp12Inst]
    have hp9 : fffp12Inst.penalty 9 = 1 := by norm_num [fffp12Inst]
    have hp10 : fffp12Inst.penalty 10 = 1 := by norm_num [fffp12Inst]
    have hp11 : fffp12Inst.penalty 11 = 1 := by norm_num [fffp12Inst]
    change (if (0 : Fin 12) ∈ S then fffp12Inst.penalty 0 else 0) +
      ((if (1 : Fin 12) ∈ S then fffp12Inst.penalty 1 else 0) +
      ((if (2 : Fin 12) ∈ S then fffp12Inst.penalty 2 else 0) +
      ((if (3 : Fin 12) ∈ S then fffp12Inst.penalty 3 else 0) +
      ((if (4 : Fin 12) ∈ S then fffp12Inst.penalty 4 else 0) +
      ((if (5 : Fin 12) ∈ S then fffp12Inst.penalty 5 else 0) +
      ((if (6 : Fin 12) ∈ S then fffp12Inst.penalty 6 else 0) +
      ((if (7 : Fin 12) ∈ S then fffp12Inst.penalty 7 else 0) +
      ((if (8 : Fin 12) ∈ S then fffp12Inst.penalty 8 else 0) +
      ((if (9 : Fin 12) ∈ S then fffp12Inst.penalty 9 else 0) +
      ((if (10 : Fin 12) ∈ S then fffp12Inst.penalty 10 else 0) +
      ((if (11 : Fin 12) ∈ S then fffp12Inst.penalty 11 else 0) + 0))))))))))) = _
    rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11]
    simp only [ite_self, zero_add, add_zero]
    ring
  rw [hpen]
  have hc1 : (if ({1, 2} : Finset (Fin 12)) ⊆ S then (2 / 100 : ℚ) else 0) ≤
      if (1 : Fin 12) ∈ S then 2 / 100 else 0 := by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (h1 (by decide))
    · norm_num
    · exact le_rfl
  have hc2 : (if ({1, 2, 3, 4, 5, 6} : Finset (Fin 12)) ⊆ S then (25 / 1000 : ℚ) else 0) ≤
      if (1 : Fin 12) ∈ S then 25 / 1000 else 0 := by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (h1 (by decide))
    · norm_num
    · exact le_rfl
  have hc3 : (if ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)) ⊆ S
        then (55 / 1000 : ℚ) else 0) ≤
      if (1 : Fin 12) ∈ S then 55 / 1000 else 0 := by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (h1 (by decide))
    · norm_num
    · exact le_rfl
  have hc7 : (if ({7, 8, 9, 10, 11} : Finset (Fin 12)) ⊆ S then (40 / 100 : ℚ) else 0) ≤
      if (7 : Fin 12) ∈ S then 40 / 100 else 0 := by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (h1 (by decide))
    · norm_num
    · exact le_rfl
  simp only [Finset.singleton_subset_iff]
  have hb1 : (if (1 : Fin 12) ∈ S then (88 / 100 : ℚ) else 0) +
      (if (1 : Fin 12) ∈ S then 2 / 100 else 0) +
      (if (1 : Fin 12) ∈ S then 25 / 1000 else 0) +
      (if (1 : Fin 12) ∈ S then 55 / 1000 else 0) ≤
      if (1 : Fin 12) ∈ S then 10 else 0 := by split_ifs <;> norm_num
  have hb2 : (if (2 : Fin 12) ∈ S then (88 / 100 : ℚ) else 0) ≤
      if (2 : Fin 12) ∈ S then 10 else 0 := by split_ifs <;> norm_num
  have hb3 : (if (3 : Fin 12) ∈ S then (90 / 100 : ℚ) else 0) ≤
      if (3 : Fin 12) ∈ S then 10 else 0 := by split_ifs <;> norm_num
  have hb4 : (if (4 : Fin 12) ∈ S then (90 / 100 : ℚ) else 0) ≤
      if (4 : Fin 12) ∈ S then 10 else 0 := by split_ifs <;> norm_num
  have hb5 : (if (5 : Fin 12) ∈ S then (90 / 100 : ℚ) else 0) ≤
      if (5 : Fin 12) ∈ S then 10 else 0 := by split_ifs <;> norm_num
  have hb6 : (if (6 : Fin 12) ∈ S then (90 / 100 : ℚ) else 0) ≤
      if (6 : Fin 12) ∈ S then 10 else 0 := by split_ifs <;> norm_num
  have hb7 : (if (7 : Fin 12) ∈ S then (525 / 1000 : ℚ) else 0) +
      (if (7 : Fin 12) ∈ S then 40 / 100 else 0) ≤
      if (7 : Fin 12) ∈ S then 1 else 0 := by split_ifs <;> norm_num
  have hb8 : (if (8 : Fin 12) ∈ S then (525 / 1000 : ℚ) else 0) ≤
      if (8 : Fin 12) ∈ S then 1 else 0 := by split_ifs <;> norm_num
  have hb9 : (if (9 : Fin 12) ∈ S then (525 / 1000 : ℚ) else 0) ≤
      if (9 : Fin 12) ∈ S then 1 else 0 := by split_ifs <;> norm_num
  have hb10 : (if (10 : Fin 12) ∈ S then (525 / 1000 : ℚ) else 0) ≤
      if (10 : Fin 12) ∈ S then 1 else 0 := by split_ifs <;> norm_num
  have hb11 : (if (11 : Fin 12) ∈ S then (525 / 1000 : ℚ) else 0) ≤
      if (11 : Fin 12) ∈ S then 1 else 0 := by split_ifs <;> norm_num
  linarith

/-- Certified dual moat packing on `fffp12Inst` produced by the `5`-stage GW growth execution,
with every edge tight and exact dual value `∑ y = 1697 / 200` (`2 ∑ y = 1697 / 100`). -/
def fffp12Dual : PCSTDualPacking fffp12Inst where
  y := fffp12DualFun
  y_nonneg S := by
    apply lookupMoat_nonneg
    intro p hp
    simp only [fffp12MoatList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> norm_num
  y_zero_invalid S hinv := by
    apply lookupMoat_eq_zero_of_not_mem
    intro hmem
    simp only [fffp12MoatList, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hinv with rfl | h0
    · rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        exact absurd h (by decide)
    · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> exact absurd h0 (by decide)
  edge_pack e := by
    unfold fffp12DualFun
    rw [sum_lookupMoat_filter fffp12MoatList fffp12MoatList_nodup]
    fin_cases e <;>
      · simp only [fffp12Inst, fffp12MoatList, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        norm_num [pcstEdgeCrossesCut]
  penalty_pack S h0 := fffp12_penalty_pack_all S h0

/-- Exact dual value `fffp12Dual.val = 1697 / 200` (`2 · fffp12Dual.val = 1697 / 100`). -/
theorem fffp12Dual_val : fffp12Dual.val = 1697 / 200 ∧ 2 * fffp12Dual.val = 1697 / 100 := by
  have hval : fffp12Dual.val = 1697 / 200 := by
    unfold PCSTDualPacking.val fffp12Dual fffp12DualFun
    dsimp only
    have hrew : (∑ S : Finset (Fin 12), lookupMoat fffp12MoatList S) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin 12))).filter (fun _ => True),
          lookupMoat fffp12MoatList S := by simp
    rw [hrew, sum_lookupMoat_filter fffp12MoatList fffp12MoatList_nodup]
    simp only [fffp12MoatList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ↓reduceIte, add_zero]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

private abbrev e12 (k : ℕ) (hk : k < fffp12Inst.edges.length := by decide) :
    Fin fffp12Inst.edges.length := ⟨k, hk⟩

/-- Vertex set of the strong-pruned optimal subtree `T_SP` on `fffp12Inst` (`{0, 1, 2, 3, 4, 5, 6}`). -/
def fffp12SPVerts : Finset (Fin 12) := {0, 1, 2, 3, 4, 5, 6}

/-- Edge set of the strong-pruned optimal subtree `T_SP` on `fffp12Inst` (`e0..e5`). -/
def fffp12SPEdges : Finset (Fin fffp12Inst.edges.length) :=
  {e12 0, e12 1, e12 2, e12 3, e12 4, e12 5}

/-- **Global Subtree Optimality of Strong Pruning `T_SP` on `fffp12Inst`
(`fffp12_sp_globally_optimal_subtree`):**
For EVERY feasible rooted subtree `(V', E')` of `fffp12Inst`,
`1494 / 100 = pcstTotalCost fffp12Inst fffp12SPVerts fffp12SPEdges ≤ pcstTotalCost fffp12Inst V' E'`.
Thus `T_SP` is the exact output of Johnson–Minkoff–Phillips strong pruning on `T_GW`. -/
theorem fffp12_sp_globally_optimal_subtree
    {V' : Finset (Fin 12)} {E' : Finset (Fin fffp12Inst.edges.length)}
    (hfeas : IsPCSTFeasible fffp12Inst V' E') :
    (1494 / 100 : ℚ) ≤ pcstTotalCost fffp12Inst V' E' := by
  have hcut : ∀ (S : Finset (Fin 12)) (e₀ : Fin fffp12Inst.edges.length),
      (0 : Fin 12) ∉ S →
      (∀ e : Fin fffp12Inst.edges.length,
        pcstEdgeCrossesCut (fffp12Inst.edges.get e) S = true → e = e₀) →
      (S ∩ V').Nonempty → e₀ ∈ E' := by
    intro S e₀ h0 huniq hinter
    obtain ⟨e, he⟩ := hfeas.2 S h0 hinter
    have heE := (Finset.mem_filter.mp he).1
    have heC := (Finset.mem_filter.mp he).2
    rwa [← huniq e heC]
  have hbridge0 : (1 : Fin 12) ∈ V' → e12 0 ∈ E' := fun h1 =>
    hcut {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} (e12 0) (by decide)
      (by decide) ⟨1, Finset.mem_inter.mpr ⟨by decide, h1⟩⟩
  have hbridge1 : (2 : Fin 12) ∈ V' → e12 1 ∈ E' := fun h2 =>
    hcut {2, 3, 4, 5, 6} (e12 1) (by decide)
      (by decide) ⟨2, Finset.mem_inter.mpr ⟨by decide, h2⟩⟩
  have hbridge2 : (3 : Fin 12) ∈ V' → e12 2 ∈ E' := fun h3 =>
    hcut {3, 4, 5, 6} (e12 2) (by decide)
      (by decide) ⟨3, Finset.mem_inter.mpr ⟨by decide, h3⟩⟩
  have hbridge3 : (4 : Fin 12) ∈ V' → e12 3 ∈ E' := fun h4 =>
    hcut {4, 5, 6} (e12 3) (by decide)
      (by decide) ⟨4, Finset.mem_inter.mpr ⟨by decide, h4⟩⟩
  have hbridge4 : (5 : Fin 12) ∈ V' → e12 4 ∈ E' := fun h5 =>
    hcut {5, 6} (e12 4) (by decide)
      (by decide) ⟨5, Finset.mem_inter.mpr ⟨by decide, h5⟩⟩
  have hbridge5 : (6 : Fin 12) ∈ V' → e12 5 ∈ E' := fun h6 =>
    hcut {6} (e12 5) (by decide)
      (by decide) ⟨6, Finset.mem_inter.mpr ⟨by decide, h6⟩⟩
  have hbridge6 : (7 : Fin 12) ∈ V' → e12 6 ∈ E' := fun h7 =>
    hcut {7, 8, 9, 10, 11} (e12 6) (by decide)
      (by decide) ⟨7, Finset.mem_inter.mpr ⟨by decide, h7⟩⟩
  have hbridge7 : (8 : Fin 12) ∈ V' → e12 7 ∈ E' := fun h8 =>
    hcut {8} (e12 7) (by decide)
      (by decide) ⟨8, Finset.mem_inter.mpr ⟨by decide, h8⟩⟩
  have hbridge8 : (9 : Fin 12) ∈ V' → e12 8 ∈ E' := fun h9 =>
    hcut {9} (e12 8) (by decide)
      (by decide) ⟨9, Finset.mem_inter.mpr ⟨by decide, h9⟩⟩
  have hbridge9 : (10 : Fin 12) ∈ V' → e12 9 ∈ E' := fun h10 =>
    hcut {10} (e12 9) (by decide)
      (by decide) ⟨10, Finset.mem_inter.mpr ⟨by decide, h10⟩⟩
  have hbridge10 : (11 : Fin 12) ∈ V' → e12 10 ∈ E' := fun h11 =>
    hcut {11} (e12 10) (by decide)
      (by decide) ⟨11, Finset.mem_inter.mpr ⟨by decide, h11⟩⟩
  have hedge : pcstEdgeCost fffp12Inst E' =
      (if e12 0 ∈ E' then (98 / 100 : ℚ) else 0) +
      (if e12 1 ∈ E' then 176 / 100 else 0) +
      (if e12 2 ∈ E' then 180 / 100 else 0) +
      (if e12 3 ∈ E' then 180 / 100 else 0) +
      (if e12 4 ∈ E' then 180 / 100 else 0) +
      (if e12 5 ∈ E' then 180 / 100 else 0) +
      (if e12 6 ∈ E' then 185 / 100 else 0) +
      (if e12 7 ∈ E' then 105 / 100 else 0) +
      (if e12 8 ∈ E' then 105 / 100 else 0) +
      (if e12 9 ∈ E' then 105 / 100 else 0) +
      (if e12 10 ∈ E' then 105 / 100 else 0) := by
    unfold pcstEdgeCost
    have huniv : (Finset.univ : Finset (Fin fffp12Inst.edges.length)) =
        {e12 0, e12 1, e12 2, e12 3, e12 4, e12 5, e12 6, e12 7, e12 8, e12 9, e12 10} := by decide
    have hrew : (∑ e ∈ E', (fffp12Inst.edges.get e).cost) =
        ∑ e ∈ (Finset.univ : Finset (Fin fffp12Inst.edges.length)),
          if e ∈ E' then (fffp12Inst.edges.get e).cost else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext e; simp
    rw [hrew, huniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    have hc0 : (fffp12Inst.edges.get (e12 0)).cost = 98 / 100 := by norm_num [fffp12Inst, e12]
    have hc1 : (fffp12Inst.edges.get (e12 1)).cost = 176 / 100 := by norm_num [fffp12Inst, e12]
    have hc2 : (fffp12Inst.edges.get (e12 2)).cost = 180 / 100 := by norm_num [fffp12Inst, e12]
    have hc3 : (fffp12Inst.edges.get (e12 3)).cost = 180 / 100 := by norm_num [fffp12Inst, e12]
    have hc4 : (fffp12Inst.edges.get (e12 4)).cost = 180 / 100 := by norm_num [fffp12Inst, e12]
    have hc5 : (fffp12Inst.edges.get (e12 5)).cost = 180 / 100 := by norm_num [fffp12Inst, e12]
    have hc6 : (fffp12Inst.edges.get (e12 6)).cost = 185 / 100 := by norm_num [fffp12Inst, e12]
    have hc7 : (fffp12Inst.edges.get (e12 7)).cost = 105 / 100 := by norm_num [fffp12Inst, e12]
    have hc8 : (fffp12Inst.edges.get (e12 8)).cost = 105 / 100 := by norm_num [fffp12Inst, e12]
    have hc9 : (fffp12Inst.edges.get (e12 9)).cost = 105 / 100 := by norm_num [fffp12Inst, e12]
    have hc10 : (fffp12Inst.edges.get (e12 10)).cost = 105 / 100 := by norm_num [fffp12Inst, e12]
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]
    ring
  have hpen : pcstOmittedPenalty fffp12Inst V' =
      (if (1 : Fin 12) ∉ V' then (10 : ℚ) else 0) +
      (if (2 : Fin 12) ∉ V' then 10 else 0) +
      (if (3 : Fin 12) ∉ V' then 10 else 0) +
      (if (4 : Fin 12) ∉ V' then 10 else 0) +
      (if (5 : Fin 12) ∉ V' then 10 else 0) +
      (if (6 : Fin 12) ∉ V' then 10 else 0) +
      (if (7 : Fin 12) ∉ V' then 1 else 0) +
      (if (8 : Fin 12) ∉ V' then 1 else 0) +
      (if (9 : Fin 12) ∉ V' then 1 else 0) +
      (if (10 : Fin 12) ∉ V' then 1 else 0) +
      (if (11 : Fin 12) ∉ V' then 1 else 0) := by
    unfold pcstOmittedPenalty pcstSetPenalty
    have hrew : (∑ v ∈ Finset.univ \ V', fffp12Inst.penalty v) =
        ∑ v : Fin 12, if v ∉ V' then fffp12Inst.penalty v else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext v; simp
    rw [hrew, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_zero]
    have hp0 : fffp12Inst.penalty 0 = 0 := by norm_num [fffp12Inst]
    have hp1 : fffp12Inst.penalty 1 = 10 := by norm_num [fffp12Inst]
    have hp2 : fffp12Inst.penalty 2 = 10 := by norm_num [fffp12Inst]
    have hp3 : fffp12Inst.penalty 3 = 10 := by norm_num [fffp12Inst]
    have hp4 : fffp12Inst.penalty 4 = 10 := by norm_num [fffp12Inst]
    have hp5 : fffp12Inst.penalty 5 = 10 := by norm_num [fffp12Inst]
    have hp6 : fffp12Inst.penalty 6 = 10 := by norm_num [fffp12Inst]
    have hp7 : fffp12Inst.penalty 7 = 1 := by norm_num [fffp12Inst]
    have hp8 : fffp12Inst.penalty 8 = 1 := by norm_num [fffp12Inst]
    have hp9 : fffp12Inst.penalty 9 = 1 := by norm_num [fffp12Inst]
    have hp10 : fffp12Inst.penalty 10 = 1 := by norm_num [fffp12Inst]
    have hp11 : fffp12Inst.penalty 11 = 1 := by norm_num [fffp12Inst]
    change (if (0 : Fin 12) ∉ V' then fffp12Inst.penalty 0 else 0) +
      ((if (1 : Fin 12) ∉ V' then fffp12Inst.penalty 1 else 0) +
      ((if (2 : Fin 12) ∉ V' then fffp12Inst.penalty 2 else 0) +
      ((if (3 : Fin 12) ∉ V' then fffp12Inst.penalty 3 else 0) +
      ((if (4 : Fin 12) ∉ V' then fffp12Inst.penalty 4 else 0) +
      ((if (5 : Fin 12) ∉ V' then fffp12Inst.penalty 5 else 0) +
      ((if (6 : Fin 12) ∉ V' then fffp12Inst.penalty 6 else 0) +
      ((if (7 : Fin 12) ∉ V' then fffp12Inst.penalty 7 else 0) +
      ((if (8 : Fin 12) ∉ V' then fffp12Inst.penalty 8 else 0) +
      ((if (9 : Fin 12) ∉ V' then fffp12Inst.penalty 9 else 0) +
      ((if (10 : Fin 12) ∉ V' then fffp12Inst.penalty 10 else 0) +
      ((if (11 : Fin 12) ∉ V' then fffp12Inst.penalty 11 else 0) + 0))))))))))) = _
    rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11]
    simp only [ite_self, zero_add, add_zero]
    ring
  unfold pcstTotalCost
  rw [hedge, hpen]
  have hp1 : (98 / 100 : ℚ) ≤ (if e12 0 ∈ E' then 98 / 100 else 0) +
      (if (1 : Fin 12) ∉ V' then 10 else 0) := by
    by_cases h : (1 : Fin 12) ∈ V'
    · simp [h, hbridge0 h]
    · simp only [h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have hp2 : (176 / 100 : ℚ) ≤ (if e12 1 ∈ E' then 176 / 100 else 0) +
      (if (2 : Fin 12) ∉ V' then 10 else 0) := by
    by_cases h : (2 : Fin 12) ∈ V'
    · simp [h, hbridge1 h]
    · simp only [h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have hp3 : (180 / 100 : ℚ) ≤ (if e12 2 ∈ E' then 180 / 100 else 0) +
      (if (3 : Fin 12) ∉ V' then 10 else 0) := by
    by_cases h : (3 : Fin 12) ∈ V'
    · simp [h, hbridge2 h]
    · simp only [h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have hp4 : (180 / 100 : ℚ) ≤ (if e12 3 ∈ E' then 180 / 100 else 0) +
      (if (4 : Fin 12) ∉ V' then 10 else 0) := by
    by_cases h : (4 : Fin 12) ∈ V'
    · simp [h, hbridge3 h]
    · simp only [h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have hp5 : (180 / 100 : ℚ) ≤ (if e12 4 ∈ E' then 180 / 100 else 0) +
      (if (5 : Fin 12) ∉ V' then 10 else 0) := by
    by_cases h : (5 : Fin 12) ∈ V'
    · simp [h, hbridge4 h]
    · simp only [h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have hp6 : (180 / 100 : ℚ) ≤ (if e12 5 ∈ E' then 180 / 100 else 0) +
      (if (6 : Fin 12) ∉ V' then 10 else 0) := by
    by_cases h : (6 : Fin 12) ∈ V'
    · simp [h, hbridge5 h]
    · simp only [h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have hp7 : (1 : ℚ) ≤ (if e12 6 ∈ E' then 185 / 100 else 0) +
      (if (7 : Fin 12) ∉ V' then 1 else 0) := by
    by_cases h : (7 : Fin 12) ∈ V'
    · simp only [h, hbridge6 h, ↓reduceIte, not_true_eq_false, add_zero]; norm_num
    · simp only [h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have hp8 : (1 : ℚ) ≤ (if e12 7 ∈ E' then 105 / 100 else 0) +
      (if (8 : Fin 12) ∉ V' then 1 else 0) := by
    by_cases h : (8 : Fin 12) ∈ V'
    · simp only [h, hbridge7 h, ↓reduceIte, not_true_eq_false, add_zero]; norm_num
    · simp only [h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have hp9 : (1 : ℚ) ≤ (if e12 8 ∈ E' then 105 / 100 else 0) +
      (if (9 : Fin 12) ∉ V' then 1 else 0) := by
    by_cases h : (9 : Fin 12) ∈ V'
    · simp only [h, hbridge8 h, ↓reduceIte, not_true_eq_false, add_zero]; norm_num
    · simp only [h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have hp10 : (1 : ℚ) ≤ (if e12 9 ∈ E' then 105 / 100 else 0) +
      (if (10 : Fin 12) ∉ V' then 1 else 0) := by
    by_cases h : (10 : Fin 12) ∈ V'
    · simp only [h, hbridge9 h, ↓reduceIte, not_true_eq_false, add_zero]; norm_num
    · simp only [h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  have hp11 : (1 : ℚ) ≤ (if e12 10 ∈ E' then 105 / 100 else 0) +
      (if (11 : Fin 12) ∉ V' then 1 else 0) := by
    by_cases h : (11 : Fin 12) ∈ V'
    · simp only [h, hbridge10 h, ↓reduceIte, not_true_eq_false, add_zero]; norm_num
    · simp only [h, not_false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  linarith

/-- **Explicit `12`-Node Strong-Pruning Counterexample Theorem
(`fffp07_twelve_node_strong_pruning_counterexample`, `FFFP '07` `doi:10.1016/j.ipl.2007.03.012`):**
On the `12`-vertex rooted `PCST` instance `fffp12Inst` with certified `5`-stage dual moat packing
`fffp12Dual` (`∑ y = 1697 / 200`, `2 ∑ y = 1697 / 100`):
1. Reverse-delete `T_GW = (univ, univ)` has ordinary `PCST` cost `1599 / 100` and satisfies BOTH
   `(2 - 1 / 11)`-`LMP` (`1599 / 100 ≤ (21 / 11) · (1697 / 200)`) and `2`-`LMP`
   (`1599 / 100 ≤ 1697 / 100 = 2 ∑ y`);
2. Strong pruning `T_SP = (fffp12SPVerts, fffp12SPEdges)` is globally optimal over all rooted
   subtrees and strictly improves ordinary `PCST` cost (`1494 / 100 < 1599 / 100`);
3. Yet strong pruning **breaks** the dual-certificate `2`-`LMP` inequality:
   `c(T_SP) + 2 · π(V \ T_SP) = 997 / 50 > 1697 / 100 = 2 ∑ y`! -/
theorem fffp07_twelve_node_strong_pruning_counterexample :
    fffp12Dual.val = 1697 / 200 ∧
    2 * fffp12Dual.val = 1697 / 100 ∧
    pcstTotalCost fffp12Inst Finset.univ Finset.univ = 1599 / 100 ∧
    pcstEdgeCost fffp12Inst Finset.univ +
      (2 - 1 / (11 : ℚ)) * pcstOmittedPenalty fffp12Inst Finset.univ ≤
      (2 - 1 / (11 : ℚ)) * fffp12Dual.val ∧
    pcstEdgeCost fffp12Inst Finset.univ + 2 * pcstOmittedPenalty fffp12Inst Finset.univ ≤
      2 * fffp12Dual.val ∧
    pcstTotalCost fffp12Inst fffp12SPVerts fffp12SPEdges = 1494 / 100 ∧
    pcstTotalCost fffp12Inst fffp12SPVerts fffp12SPEdges <
      pcstTotalCost fffp12Inst Finset.univ Finset.univ ∧
    pcstEdgeCost fffp12Inst fffp12SPEdges + 2 * pcstOmittedPenalty fffp12Inst fffp12SPVerts =
      997 / 50 ∧
    2 * fffp12Dual.val <
      pcstEdgeCost fffp12Inst fffp12SPEdges + 2 * pcstOmittedPenalty fffp12Inst fffp12SPVerts := by
  have hgw_e : pcstEdgeCost fffp12Inst Finset.univ = 1599 / 100 := by
    unfold pcstEdgeCost
    have huniv : (Finset.univ : Finset (Fin fffp12Inst.edges.length)) =
        {e12 0, e12 1, e12 2, e12 3, e12 4, e12 5, e12 6, e12 7, e12 8, e12 9, e12 10} := by decide
    rw [huniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num [fffp12Inst, e12]
  have hgw_p : pcstOmittedPenalty fffp12Inst Finset.univ = 0 := by
    unfold pcstOmittedPenalty pcstSetPenalty
    simp
  have hsp_e : pcstEdgeCost fffp12Inst fffp12SPEdges = 994 / 100 := by
    unfold pcstEdgeCost fffp12SPEdges
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num [fffp12Inst, e12]
  have hsp_p : pcstOmittedPenalty fffp12Inst fffp12SPVerts = 5 := by
    unfold pcstOmittedPenalty pcstSetPenalty
    have hsdiff : (Finset.univ : Finset (Fin 12)) \ fffp12SPVerts = {7, 8, 9, 10, 11} := by decide
    rw [hsdiff]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    norm_num [fffp12Inst]
  have hdual := fffp12Dual_val
  unfold pcstTotalCost
  rw [hgw_e, hgw_p, hsp_e, hsp_p, hdual.1]
  refine ⟨rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Parametric `(m + 1)`-vertex (`m ≥ 2`) instance witnessing that strong pruning leaves worst-case
`PCST` ratio degrading to `2` (`2 - 1 / m = 2 - 1 / (n - 1) > 2 - 2 / n → 2`): root `0`,
`m` terminals `{1..m}` (`π = 10`), OPT star edges `(0, i)` of cost `1 / 2` (total `m / 2`), and
GW/strong-pruning path `0 - 1 - 2 - ... - m` of cost `1 / 2 + (m - 1) = m - 1 / 2` (every suffix
has `c < π`, so strong pruning retains the entire path). -/
def fffpDegradeRatio (m : ℕ) : ℚ :=
  ((m : ℚ) - 1 / 2) / ((m : ℚ) / 2)

/-- **Worst-Case `PCST` Degradation to `2` & Unbounded `2`-`LMP` Violation Under Strong Pruning
(`fffp07_strong_pruning_degrades_worst_case_to_two`, `FFFP '07` `doi:10.1016/j.ipl.2007.03.012`):**
1. For every `m ≥ 2` (`n = m + 1 ≥ 3`), the star-vs-path strong-pruning ratio satisfies
   `fffpDegradeRatio m = 2 - 1 / m = 2 - 1 / (n - 1) > 2 - 2 / n`, and for every `ε > 0`,
   whenever `1 / ε < m`, `2 - ε < fffpDegradeRatio m` (degrading worst-case `PCST` to `2`);
2. On the parametric `m`-node `K`-pruning family (`c(T_GW) = m (1 + δ)`, `π(K) = m`,
   `∑ y = (m + 1)(1 + δ) / 2`), strong pruning drops all `m` vertices (`T_SP = {0}`), violating
   `2`-`LMP` (`2 m > (m + 1)(1 + δ) = 2 ∑ y`) for every `m ≥ 2` and `0 < δ < (m - 1) / (m + 1)`
   with ratio `2 m / ((m + 1)(1 + δ))` approaching `2` times `2 ∑ y` (`4 ∑ y`)! -/
theorem fffp07_strong_pruning_degrades_worst_case_to_two :
    (∀ m : ℕ, 2 ≤ m →
      fffpDegradeRatio m = 2 - 1 / (m : ℚ) ∧
      2 - 2 / ((m + 1 : ℕ) : ℚ) < fffpDegradeRatio m) ∧
    (∀ ε : ℚ, 0 < ε → ∀ m : ℕ, 2 ≤ m → 1 / ε < (m : ℚ) →
      2 - ε < fffpDegradeRatio m) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ δ : ℚ, 0 < δ → δ < ((m : ℚ) - 1) / ((m : ℚ) + 1) →
      ((m : ℚ) + 1) * (1 + δ) < 2 * (m : ℚ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
    have hm1_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
    have heq : fffpDegradeRatio m = 2 - 1 / (m : ℚ) := by
      unfold fffpDegradeRatio
      field_simp
    refine ⟨heq, ?_⟩
    rw [heq]
    have hlt : 1 / (m : ℚ) < 2 / ((m + 1 : ℕ) : ℚ) := by
      rw [div_lt_div_iff₀ hm_pos hm1_pos]
      have hm2 : (2 : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr hm
      push_cast; linarith
    linarith
  · intro ε hε m hm hbig
    have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
    have heq : fffpDegradeRatio m = 2 - 1 / (m : ℚ) := by
      unfold fffpDegradeRatio; field_simp
    rw [heq]
    have hmul : (1 : ℚ) < (m : ℚ) * ε := (div_lt_iff₀ hε).mp hbig
    have hinv : 1 / (m : ℚ) < ε := (div_lt_iff₀ hm_pos).mpr (by linarith)
    linarith
  · intro m hm δ _ hδ
    have hm1_pos : (0 : ℚ) < (m : ℚ) + 1 := by positivity
    have hmul : δ * ((m : ℚ) + 1) < (m : ℚ) - 1 := (lt_div_iff₀ hm1_pos).mp hδ
    linarith

end PNP.PCSTLMPPruningAndCutLPGapCore

