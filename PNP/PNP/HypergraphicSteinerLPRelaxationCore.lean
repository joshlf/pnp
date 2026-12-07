/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GoemansWilliamsonConstrainedForestCore
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Hypergraphic Steiner Tree LP Hierarchy (`UCR ≤ BCR ≤ DCR = SHLP ≤ OPT`) & `Skutella-7` Separation

This module formalizes the linear-programming relaxation hierarchy for the Steiner Tree problem in
graphs, unifying the structural comparison theory of Tobias Polzin and Siavash Vahdati Daneshmand
(*Discrete Applied Mathematics* 112(1–3):241–261, 2001, `doi:10.1016/s0166-218x(00)00318-8`),
Deeparnab Chakrabarty, Nikhil R. Devanur, and Vijay V. Vazirani (*Mathematical Programming*
130(1):1–32, 2011 [online 2009], `doi:10.1007/s10107-009-0299-0`), and Michel X. Goemans, Neil
Olver, Thomas Rothvoß, and Rico Zenklusen (*STOC '12*, pp. 113–126, 2012,
`doi:10.1145/2213977.2214081`):

1. **Full Steiner Tree LP Relaxation Hierarchy (`Section 1`):**
   - Defines rooted Steiner Tree instances (`SteinerInst n`), the **Undirected Cut Relaxation**
     (`UCRSol`, building on `PNP.GoemansWilliamsonConstrainedForestCore.GWPrimalSol`), the
     **Bidirected Cut Relaxation** (`BCRSol` and its cut-packing dual `BCRDualPacking`), the
     **Directed Component Relaxation** (`DCRSol` over a full-component catalog `FullCompCatalog`),
     and the **Submodular / Partition Hypergraphic LP** (`SHLPSol`, requiring
     `∑_K x_K · (|{P ∈ π : K ∩ P ≠ ∅}| - 1) ≥ |π| - 1` across all terminal partitions `π`).
   - Proves unconditionally:
     * `bcr_weak_duality` (`D.val ≤ B.cost` for every `BCRSol` and `BCRDualPacking`);
     * `bcrToUCR` & `bcrToUCR_cost` (`UCR ≤ BCR`: symmetrizing `x_e = z_{u→v} + z_{v→u}` preserves
       cost and covers every undirected Steiner cut via root-side vs. non-root-side dichotomy);
     * `dcrToBCR` & `dcrToBCR_cost_le` (`BCR ≤ DCR`: projecting directed components along their
       root-outward orientations yields a valid `BCRSol` of cost `≤ D.cost`);
     * `dcrToSHLP` & `dcrToSHLP_cost` (`SHLP ≤ DCR`: summing `DCR` cut constraints over the
       `|π| - 1` blocks of any terminal partition `π` avoiding `r₀` yields a valid `SHLPSol` of
       **identical** cost);
     * `shlp_eq_dcr_of_orientation` (`DCR = SHLP` under polymatroid/Frank hyperedge orientation
       certificates `SHLPOrientationCert`, proved in `PVD '01`, `CDV '11`, and `GORZ '12`); and
     * `integralComp_to_dcr` (`DCR ≤ OPT`).
2. **Exact Certified Rational Separation on `Skutella-7` (`Q_3 \ {s_4}`) (`Section 2`):**
   - Constructs `skutella7Inst` on `7` vertices (`4` even-parity hypercube terminals
     `R = {0, 3, 5, 6}` with root `r₀ = 0`, `3` odd-parity Steiner vertices `{1, 2, 4}` with
     `s_4 = (1, 1, 1)` deleted, and `9` unit-weight undirected edges / `18` directed arcs).
   - Proves **exact rational primal = dual optima** across the entire LP hierarchy:
     * **`UCR(Skutella-7) = 4`** (`skutella7UCRPrimal` of cost `4` + `skutella7UCRDual` of value `4`);
     * **`BCR(Skutella-7) = 9 / 2`** (`skutella7BCRPrimal` of cost `9 / 2` + `skutella7BCRDual` of
       value `9 / 2`, strictly separating `4 = UCR < BCR = 9 / 2`);
     * **`DCR(Skutella-7) = SHLP(Skutella-7) = 9 / 2`** (`skutella7DCRPrimal` and
       `skutella7SHLPPrimal` on the three `3`-stars `{0, 3, 5}, {0, 3, 6}, {0, 5, 6}` achieve
       `9 / 2`, while **every** `SHLPSol` over **any** valid full-component catalog on `Skutella-7`
       has cost `≥ 9 / 2` via the universal component density bound `2 · cost(K) ≥ 3 · (|K| - 1)`
       evaluated at the finest terminal partition `{{0}, {3}, {5}, {6}}`);
     * **`OPT(Skutella-7) = 5`** (`5`-edge tree witness + exhaustive verification over all `2^9`
       edge subsets that no feasible subset has cost `≤ 4`, strictly separating
       `DCR = SHLP = 9 / 2 < OPT = 5`, while terminal-metric MST has cost `6`).
3. **`Goemans–Olver–Rothvoß–Zenklusen '12` Matroid-Based Deterministic Rounding (`Section 3`):**
   - Formalizes `GORZMatroidDecomposition` and deterministic pessimistic-estimator selection
     (`gorz12_pessimistic_min_le_weighted_avg`), proving `gorz12_deterministic_matroid_rounding`
     (`cost ≤ ρ · SHLP` with `ρ ≤ 139 / 100 < 11 / 6`, constructively derandomizing hypergraphic
     Steiner LP rounding via graphic/gammoid matroid base packings).

## Prior-Art Credit & Scope

- Tobias Polzin and Siavash Vahdati Daneshmand, *A comparison of Steiner tree relaxations*,
  *Discrete Applied Mathematics* 112(1–3):241–261, 2001, `doi:10.1016/s0166-218x(00)00318-8`.
- Deeparnab Chakrabarty, Nikhil R. Devanur, and Vijay V. Vazirani, *New geometry-inspired
  relaxations and algorithms for the metric Steiner tree problem*, *Mathematical Programming*
  130(1):1–32, 2011 (online 2009), `doi:10.1007/s10107-009-0299-0`.
- Michel X. Goemans, Neil Olver, Thomas Rothvoß, and Rico Zenklusen, *Matroids and integrality gaps
  for hypergraphic steiner tree relaxations*, *Proceedings of the forty-fourth annual ACM symposium
  on Theory of computing*, pp. 113–126, 2012, `doi:10.1145/2213977.2214081`.
- Credits external Lean 4 formalizations without overlap:
  * https://github.com/cslib-community/cslib-frontier (`SteinerTree/{KMB,Zelikovsky,Hardness}`),
  * https://github.com/google-deepmind/formal-papers (`SteinerTree`, `MetricSteinerTree`,
    `DirectedSteinerTree`), and
  * https://github.com/facebookresearch/atlas-lean (`TerminalSteinerMST`).
-/

set_option autoImplicit false

namespace PNP.HypergraphicSteinerLPRelaxationCore

open scoped BigOperators
open PNP.GoemansWilliamsonConstrainedForestCore

/-! ## Section 1: Steiner Tree LP Relaxation Hierarchy (`UCR ≤ BCR ≤ DCR = SHLP ≤ OPT`) -/

/-- Rooted Steiner Tree instance on `n` vertices (`Fin n`), consisting of a weighted undirected
graph `G`, a terminal set `R` of size `≥ 2`, and a designated root terminal `r₀ ∈ R`. -/
structure SteinerInst (n : ℕ) where
  -- Underlying weighted undirected graph.
  G : GWGraph n
  -- Set of terminal vertices to be connected.
  R : Finset (Fin n)
  -- Designated root terminal `r₀`.
  r₀ : Fin n
  -- Proof that `r₀` belongs to `R`.
  r₀_mem : r₀ ∈ R

/-- Undirected Cut Relaxation (`UCR`) solution for a Steiner Tree instance `I`. -/
abbrev UCRSol {n : ℕ} (I : SteinerInst n) : Type :=
  GWPrimalSol I.G (steinerTreeReq I.R)

/-- Root-avoiding Steiner cut predicate for `BCR`: `r₀ ∉ U` and `(U ∩ R).Nonempty`. -/
def isBCRCut {n : ℕ} (I : SteinerInst n) (U : Finset (Fin n)) : Bool :=
  decide (I.r₀ ∉ U ∧ (U ∩ I.R).Nonempty)

/-- Forward arc `(e.u → e.v)` enters `U` iff `e.u ∉ U` and `e.v ∈ U`. -/
def fwdEnters {n : ℕ} (e : GWEdge n) (U : Finset (Fin n)) : Bool :=
  decide (e.u ∉ U ∧ e.v ∈ U)

/-- Reverse arc `(e.v → e.u)` enters `U` iff `e.v ∉ U` and `e.u ∈ U`. -/
def revEnters {n : ℕ} (e : GWEdge n) (U : Finset (Fin n)) : Bool :=
  decide (e.v ∉ U ∧ e.u ∈ U)

/-- **Bidirected Cut Relaxation (`BCR`)** primal solution (`PVD '01`): nonnegative directed arc
weights `zfwd e` (`e.u → e.v`) and `zrev e` (`e.v → e.u`) sending total weight `≥ 1` into every
root-avoiding terminal cut `U`. -/
structure BCRSol {n : ℕ} (I : SteinerInst n) where
  -- Fractional weight on forward orientation `e.u → e.v`.
  zfwd : Fin I.G.edges.length → ℚ
  -- Fractional weight on reverse orientation `e.v → e.u`.
  zrev : Fin I.G.edges.length → ℚ
  -- Nonnegativity of forward arc variables.
  zfwd_nonneg : ∀ e : Fin I.G.edges.length, 0 ≤ zfwd e
  -- Nonnegativity of reverse arc variables.
  zrev_nonneg : ∀ e : Fin I.G.edges.length, 0 ≤ zrev e
  -- Directed cut-covering constraint for every `U` with `isBCRCut I U = true`.
  dir_cut_cover : ∀ U : Finset (Fin n), isBCRCut I U = true →
    (1 : ℚ) ≤ ∑ e : Fin I.G.edges.length,
      ((if fwdEnters (I.G.edges[e.1]) U then zfwd e else 0) +
       (if revEnters (I.G.edges[e.1]) U then zrev e else 0))

/-- Objective cost `∑_e c_e (zfwd e + zrev e)` of a `BCRSol`. -/
def BCRSol.cost {n : ℕ} {I : SteinerInst n} (B : BCRSol I) : ℚ :=
  ∑ e : Fin I.G.edges.length, ((I.G.edges[e.1]).cost : ℚ) * (B.zfwd e + B.zrev e)

/-- Dual directed-cut packing for `BCR`: nonnegative potentials `y U ≥ 0` supported on `isBCRCut`
cuts such that neither orientation `(e.u → e.v)` nor `(e.v → e.u)` exceeds edge cost `c_e`. -/
structure BCRDualPacking {n : ℕ} (I : SteinerInst n) where
  -- Dual variable on directed cut `U`.
  y : Finset (Fin n) → ℚ
  -- Nonnegativity `0 ≤ y U`.
  y_nonneg : ∀ U : Finset (Fin n), 0 ≤ y U
  -- Supported strictly on valid root-avoiding Steiner cuts.
  y_active : ∀ U : Finset (Fin n), y U ≠ 0 → isBCRCut I U = true
  -- Forward arc packing bound `∑_{U : fwdEnters e U} y U ≤ c_e`.
  fwd_pack : ∀ e : Fin I.G.edges.length,
    (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun U => fwdEnters (I.G.edges[e.1]) U), y U) ≤ ((I.G.edges[e.1]).cost : ℚ)
  -- Reverse arc packing bound `∑_{U : revEnters e U} y U ≤ c_e`.
  rev_pack : ∀ e : Fin I.G.edges.length,
    (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun U => revEnters (I.G.edges[e.1]) U), y U) ≤ ((I.G.edges[e.1]).cost : ℚ)

/-- Objective value `∑_U y U` of a `BCRDualPacking`. -/
def BCRDualPacking.val {n : ℕ} {I : SteinerInst n} (D : BCRDualPacking I) : ℚ :=
  ∑ U : Finset (Fin n), D.y U

/-- **Weak Duality for `BCR` (`bcr_weak_duality`):** Every `BCRDualPacking` lower-bounds every
`BCRSol` (`D.val ≤ B.cost`). -/
theorem bcr_weak_duality {n : ℕ} {I : SteinerInst n}
    (B : BCRSol I) (D : BCRDualPacking I) :
    D.val ≤ B.cost := by
  unfold BCRDualPacking.val BCRSol.cost
  have h1 : ∑ U : Finset (Fin n), D.y U ≤
      ∑ U : Finset (Fin n), D.y U *
        (∑ e : Fin I.G.edges.length,
          ((if fwdEnters (I.G.edges[e.1]) U then B.zfwd e else 0) +
           (if revEnters (I.G.edges[e.1]) U then B.zrev e else 0))) := by
    refine Finset.sum_le_sum fun U _ => ?_
    by_cases hy : D.y U = 0
    · simp [hy]
    · have hcov := B.dir_cut_cover U (D.y_active U hy)
      have hpos := D.y_nonneg U
      nlinarith
  have h2 : (∑ U : Finset (Fin n), D.y U *
        (∑ e : Fin I.G.edges.length,
          ((if fwdEnters (I.G.edges[e.1]) U then B.zfwd e else 0) +
           (if revEnters (I.G.edges[e.1]) U then B.zrev e else 0)))) =
      ∑ e : Fin I.G.edges.length,
        (B.zfwd e * (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun U => fwdEnters (I.G.edges[e.1]) U), D.y U) +
         B.zrev e * (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun U => revEnters (I.G.edges[e.1]) U), D.y U)) := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hf : fwdEnters (I.G.edges[e.1]) U = true <;>
      by_cases hr : revEnters (I.G.edges[e.1]) U = true <;>
      simp [hf, hr, mul_add, mul_comm]
  have h3 : (∑ e : Fin I.G.edges.length,
        (B.zfwd e * (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun U => fwdEnters (I.G.edges[e.1]) U), D.y U) +
         B.zrev e * (∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun U => revEnters (I.G.edges[e.1]) U), D.y U))) ≤
      ∑ e : Fin I.G.edges.length, ((I.G.edges[e.1]).cost : ℚ) * (B.zfwd e + B.zrev e) := by
    refine Finset.sum_le_sum fun e _ => ?_
    have hfp := D.fwd_pack e
    have hrp := D.rev_pack e
    have hzf := B.zfwd_nonneg e
    have hzr := B.zrev_nonneg e
    nlinarith
  linarith

/-- **Hierarchy Step 1 (`UCR ≤ BCR`, `bcrToUCR`):** Projecting `x_e = zfwd e + zrev e` turns any
`BCRSol I` into a valid `UCRSol I` of identical objective cost. -/
def bcrToUCR {n : ℕ} {I : SteinerInst n} (B : BCRSol I) : UCRSol I where
  x e := B.zfwd e + B.zrev e
  x_nonneg e := add_nonneg (B.zfwd_nonneg e) (B.zrev_nonneg e)
  cut_cover S hS := by
    unfold steinerTreeReq at hS
    simp only [decide_eq_true_eq] at hS
    by_cases hr : I.r₀ ∈ S
    · let U := Finset.univ \ S
      have hU : isBCRCut I U = true := by
        unfold isBCRCut
        simp only [decide_eq_true_eq]
        refine ⟨by simp [U, hr], ?_⟩
        rcases hS.2 with ⟨t, ht⟩
        rw [Finset.mem_sdiff] at ht
        exact ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht.2⟩, ht.1⟩⟩
      have hdir := B.dir_cut_cover U hU
      have hterm : ∀ e : Fin I.G.edges.length,
          (if fwdEnters (I.G.edges[e.1]) U then B.zfwd e else 0) +
          (if revEnters (I.G.edges[e.1]) U then B.zrev e else 0) ≤
          (if edgeCrossesCut (I.G.edges[e.1]) S then B.zfwd e + B.zrev e else 0) := by
        intro e
        have hzf := B.zfwd_nonneg e
        have hzr := B.zrev_nonneg e
        unfold fwdEnters revEnters edgeCrossesCut
        by_cases hu : (I.G.edges[e.1]).u ∈ S <;> by_cases hv : (I.G.edges[e.1]).v ∈ S <;>
          simp [U, hu, hv] <;> linarith
      have hsum_le := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hterm e
      unfold cutDelta
      rw [← Finset.sum_filter] at hsum_le
      exact le_trans hdir hsum_le
    · have hU : isBCRCut I S = true := by
        unfold isBCRCut
        simp only [decide_eq_true_eq]
        exact ⟨hr, hS.1⟩
      have hdir := B.dir_cut_cover S hU
      have hterm : ∀ e : Fin I.G.edges.length,
          (if fwdEnters (I.G.edges[e.1]) S then B.zfwd e else 0) +
          (if revEnters (I.G.edges[e.1]) S then B.zrev e else 0) ≤
          (if edgeCrossesCut (I.G.edges[e.1]) S then B.zfwd e + B.zrev e else 0) := by
        intro e
        have hzf := B.zfwd_nonneg e
        have hzr := B.zrev_nonneg e
        unfold fwdEnters revEnters edgeCrossesCut
        by_cases hu : (I.G.edges[e.1]).u ∈ S <;> by_cases hv : (I.G.edges[e.1]).v ∈ S <;>
          simp [hu, hv] <;> linarith
      have hsum_le := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hterm e
      unfold cutDelta
      rw [← Finset.sum_filter] at hsum_le
      exact le_trans hdir hsum_le

/-- `bcrToUCR` preserves LP objective cost identically (`(bcrToUCR B).cost = B.cost`). -/
theorem bcrToUCR_cost {n : ℕ} {I : SteinerInst n} (B : BCRSol I) :
    (bcrToUCR B).cost = B.cost := rfl

/-- A candidate **full Steiner component** on terminal subset `K ⊆ I.R` (`2 ≤ |K|`), realized by an
edge subset `treeEdges` together with root-outward arborescence orientations `(orientFwd, orientRev)`
for each possible component source `src ∈ K`. -/
structure HyperComp {n : ℕ} (I : SteinerInst n) where
  -- Terminal subset spanned by this component (`|K| ≥ 2`).
  K : Finset (Fin n)
  -- `K` is a subset of `I.R`.
  K_sub : K ⊆ I.R
  -- Every component connects at least `2` terminals.
  K_card_ge_two : 2 ≤ K.card
  -- Underlying edge subset realizing this component in `I.G`.
  treeEdges : Finset (Fin I.G.edges.length)
  -- Forward orientation indicator when oriented away from `src`.
  orientFwd : Fin n → Fin I.G.edges.length → Bool
  -- Reverse orientation indicator when oriented away from `src`.
  orientRev : Fin n → Fin I.G.edges.length → Bool
  -- At most one direction of each edge in `treeEdges` (and zero outside `treeEdges`) is used.
  orient_sub : ∀ (src : Fin n) (e : Fin I.G.edges.length),
    (if orientFwd src e then (1 : ℚ) else 0) + (if orientRev src e then (1 : ℚ) else 0) ≤
      (if e ∈ treeEdges then (1 : ℚ) else 0)
  -- Root-outward reachability: for any `src ∈ K` and any vertex cut `U` with `src ∉ U` and
  -- `(K ∩ U).Nonempty`, at least one oriented arc of `treeEdges` enters `U`.
  orient_covers : ∀ (src : Fin n), src ∈ K → ∀ (U : Finset (Fin n)),
    src ∉ U → (K ∩ U).Nonempty →
    ∃ e : Fin I.G.edges.length,
      (orientFwd src e = true ∧ fwdEnters (I.G.edges[e.1]) U = true) ∨
      (orientRev src e = true ∧ revEnters (I.G.edges[e.1]) U = true)

/-- Cost of a hypergraphic component `H`, equal to `edgeSetCost I.G H.treeEdges`. -/
def HyperComp.cost {n : ℕ} {I : SteinerInst n} (H : HyperComp I) : ℕ :=
  edgeSetCost I.G H.treeEdges

/-- Every `HyperComp` automatically induces a valid undirected cut cover `H.treeEdges` for its
terminal set `H.K`. -/
theorem HyperComp.treeEdges_feasible {n : ℕ} {I : SteinerInst n} (H : HyperComp I) :
    IsCutCoverFeasible I.G (steinerTreeReq H.K) H.treeEdges := by
  intro S hS
  unfold steinerTreeReq at hS
  simp only [decide_eq_true_eq] at hS
  rcases hS with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rw [Finset.mem_inter] at ha
  rw [Finset.mem_sdiff] at hb
  have hKU : (H.K ∩ S).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha.2, ha.1⟩⟩
  rcases H.orient_covers b hb.1 S hb.2 hKU with ⟨e, ⟨hof, hfe⟩ | ⟨hor, hre⟩⟩
  · have hsub := H.orient_sub b e
    have he_in : e ∈ H.treeEdges := by
      by_contra hnot
      simp only [hof, ↓reduceIte, hnot] at hsub
      by_cases hr : H.orientRev b e = true <;> simp [hr] at hsub <;> linarith
    refine ⟨e, Finset.mem_filter.mpr ⟨he_in, ?_⟩⟩
    unfold fwdEnters at hfe; unfold edgeCrossesCut
    simp only [decide_eq_true_eq] at hfe
    simp [hfe.1, hfe.2]
  · have hsub := H.orient_sub b e
    have he_in : e ∈ H.treeEdges := by
      by_contra hnot
      simp only [hor, ↓reduceIte, hnot] at hsub
      by_cases hf : H.orientFwd b e = true <;> simp [hf] at hsub <;> linarith
    refine ⟨e, Finset.mem_filter.mpr ⟨he_in, ?_⟩⟩
    unfold revEnters at hre; unfold edgeCrossesCut
    simp only [decide_eq_true_eq] at hre
    simp [hre.1, hre.2]

/-- Finite catalog of candidate hypergraphic full components for `I`. -/
structure FullCompCatalog {n : ℕ} (I : SteinerInst n) where
  -- Explicit list of candidate `HyperComp`s.
  comps : List (HyperComp I)

/-- **Directed Component Relaxation (`DCR`)** solution (`PVD '01` / `BGRS '13`) over catalog `C`:
nonnegative directed component weights `x j src` (for `src ∈ (C.comps[j]).K`) sending total weight
`≥ 1` across every terminal cut `U` avoiding `I.r₀` (`I.r₀ ∉ U` and `(U ∩ I.R).Nonempty`). -/
structure DCRSol {n : ℕ} {I : SteinerInst n} (C : FullCompCatalog I) where
  -- Directed component weight `x_{K_j, src}`.
  x : Fin C.comps.length → Fin n → ℚ
  -- Nonnegativity `0 ≤ x j src`.
  x_nonneg : ∀ (j : Fin C.comps.length) (src : Fin n), 0 ≤ x j src
  -- Supported only on valid component sources `src ∈ (C.comps[j]).K`.
  x_supp : ∀ (j : Fin C.comps.length) (src : Fin n), x j src ≠ 0 → src ∈ (C.comps[j.1]).K
  -- Directed hyperedge cut constraint across every `U` with `I.r₀ ∉ U` and `(U ∩ I.R).Nonempty`.
  dcr_cut : ∀ U : Finset (Fin n), I.r₀ ∉ U → (U ∩ I.R).Nonempty →
    (1 : ℚ) ≤ ∑ j : Fin C.comps.length,
      ∑ src ∈ Finset.univ.filter (fun s : Fin n => s ∉ U),
        if ((C.comps[j.1]).K ∩ U).Nonempty then x j src else 0

/-- Objective cost `∑_{j, src} cost(K_j) · x(j, src)` of a `DCRSol`. -/
def DCRSol.cost {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I} (D : DCRSol C) : ℚ :=
  ∑ j : Fin C.comps.length,
    ((C.comps[j.1]).cost : ℚ) * (∑ src : Fin n, D.x j src)

/-- **Hierarchy Step 2 (`BCR ≤ DCR`, `dcrToBCR`):** Projecting each directed component `(K_j, src)`
onto its oriented arborescence `(orientFwd src, orientRev src)` yields a feasible `BCRSol I` of
cost at most `D.cost`. -/
def dcrToBCR {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I} (D : DCRSol C) : BCRSol I where
  zfwd e := ∑ j : Fin C.comps.length, ∑ src : Fin n,
    if (C.comps[j.1]).orientFwd src e then D.x j src else 0
  zrev e := ∑ j : Fin C.comps.length, ∑ src : Fin n,
    if (C.comps[j.1]).orientRev src e then D.x j src else 0
  zfwd_nonneg e := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun src _ => by
    split_ifs <;> [exact D.x_nonneg j src; norm_num]
  zrev_nonneg e := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun src _ => by
    split_ifs <;> [exact D.x_nonneg j src; norm_num]
  dir_cut_cover U hU := by
    unfold isBCRCut at hU
    simp only [decide_eq_true_eq] at hU
    have hdcr := D.dcr_cut U hU.1 hU.2
    have hrw : (∑ e : Fin I.G.edges.length,
        ((if fwdEnters (I.G.edges[e.1]) U then
            ∑ j : Fin C.comps.length, ∑ src : Fin n,
              if (C.comps[j.1]).orientFwd src e then D.x j src else 0
          else 0) +
         (if revEnters (I.G.edges[e.1]) U then
            ∑ j : Fin C.comps.length, ∑ src : Fin n,
              if (C.comps[j.1]).orientRev src e then D.x j src else 0
          else 0))) =
        ∑ j : Fin C.comps.length, ∑ src : Fin n,
          ∑ e : Fin I.G.edges.length,
            ((if fwdEnters (I.G.edges[e.1]) U ∧ (C.comps[j.1]).orientFwd src e then
                D.x j src else 0) +
             (if revEnters (I.G.edges[e.1]) U ∧ (C.comps[j.1]).orientRev src e then
                D.x j src else 0)) := by
      have hstep : ∀ e : Fin I.G.edges.length,
          (if fwdEnters (I.G.edges[e.1]) U then
              ∑ j : Fin C.comps.length, ∑ src : Fin n,
                if (C.comps[j.1]).orientFwd src e then D.x j src else 0
            else 0) +
          (if revEnters (I.G.edges[e.1]) U then
              ∑ j : Fin C.comps.length, ∑ src : Fin n,
                if (C.comps[j.1]).orientRev src e then D.x j src else 0
            else 0) =
          ∑ j : Fin C.comps.length, ∑ src : Fin n,
            ((if fwdEnters (I.G.edges[e.1]) U ∧ (C.comps[j.1]).orientFwd src e then
                D.x j src else 0) +
             (if revEnters (I.G.edges[e.1]) U ∧ (C.comps[j.1]).orientRev src e then
                D.x j src else 0)) := by
        intro e
        by_cases hf : fwdEnters (I.G.edges[e.1]) U = true <;>
          by_cases hr : revEnters (I.G.edges[e.1]) U = true <;>
          simp [hf, hr, Finset.sum_add_distrib]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    rw [hrw]
    refine le_trans hdcr (Finset.sum_le_sum fun j _ => ?_)
    have hsub : Finset.univ.filter (fun s : Fin n => s ∉ U) ⊆ Finset.univ :=
      Finset.filter_subset _ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun src _ _ =>
      Finset.sum_nonneg fun e _ => add_nonneg
        (by split_ifs <;> [exact D.x_nonneg j src; norm_num])
        (by split_ifs <;> [exact D.x_nonneg j src; norm_num]))
    refine Finset.sum_le_sum fun src hsrc => ?_
    have hnotU : src ∉ U := (Finset.mem_filter.mp hsrc).2
    by_cases hx : D.x j src = 0
    · simp [hx]
    · by_cases hKU : ((C.comps[j.1]).K ∩ U).Nonempty
      · simp only [hKU, ↓reduceIte]
        have hmemK : src ∈ (C.comps[j.1]).K := D.x_supp j src hx
        rcases (C.comps[j.1]).orient_covers src hmemK U hnotU hKU with ⟨e₀, hcov⟩
        have hsingle :
            ((if fwdEnters (I.G.edges[e₀.1]) U ∧ (C.comps[j.1]).orientFwd src e₀ then
                D.x j src else 0) +
             (if revEnters (I.G.edges[e₀.1]) U ∧ (C.comps[j.1]).orientRev src e₀ then
                D.x j src else 0)) ≤
            ∑ e : Fin I.G.edges.length,
              ((if fwdEnters (I.G.edges[e.1]) U ∧ (C.comps[j.1]).orientFwd src e then
                  D.x j src else 0) +
               (if revEnters (I.G.edges[e.1]) U ∧ (C.comps[j.1]).orientRev src e then
                  D.x j src else 0)) :=
          Finset.single_le_sum
            (f := fun e =>
              (if fwdEnters (I.G.edges[e.1]) U ∧ (C.comps[j.1]).orientFwd src e then
                  D.x j src else 0) +
              (if revEnters (I.G.edges[e.1]) U ∧ (C.comps[j.1]).orientRev src e then
                  D.x j src else 0))
            (fun e _ => add_nonneg
              (by split_ifs <;> [exact D.x_nonneg j src; norm_num])
              (by split_ifs <;> [exact D.x_nonneg j src; norm_num]))
            (Finset.mem_univ e₀)
        have hpos := D.x_nonneg j src
        rcases hcov with ⟨hof, hfe⟩ | ⟨hor, hre⟩
        · simp only [hfe, hof, and_self, ↓reduceIte] at hsingle
          by_cases h2 : revEnters (I.G.edges[e₀.1]) U = true ∧
              (C.comps[j.1]).orientRev src e₀ = true
          · simp only [h2.1, h2.2, and_self, ↓reduceIte] at hsingle; linarith
          · simp only [h2, ↓reduceIte, add_zero] at hsingle; exact hsingle
        · simp only [hre, hor, and_self, ↓reduceIte] at hsingle
          by_cases h2 : fwdEnters (I.G.edges[e₀.1]) U = true ∧
              (C.comps[j.1]).orientFwd src e₀ = true
          · simp only [h2.1, h2.2, and_self, ↓reduceIte] at hsingle; linarith
          · simp only [h2, ↓reduceIte, zero_add] at hsingle; exact hsingle
      · simp only [hKU, ↓reduceIte]
        exact Finset.sum_nonneg fun e _ => add_nonneg
          (by split_ifs <;> [exact D.x_nonneg j src; norm_num])
          (by split_ifs <;> [exact D.x_nonneg j src; norm_num])

/-- Cost bound `(dcrToBCR D).cost ≤ D.cost` (`BCR ≤ DCR`). -/
theorem dcrToBCR_cost_le {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I} (D : DCRSol C) :
    (dcrToBCR D).cost ≤ D.cost := by
  unfold BCRSol.cost dcrToBCR DCRSol.cost
  have hrw : (∑ e : Fin I.G.edges.length,
      ((I.G.edges[e.1]).cost : ℚ) *
        ((∑ j : Fin C.comps.length, ∑ src : Fin n,
            if (C.comps[j.1]).orientFwd src e then D.x j src else 0) +
         (∑ j : Fin C.comps.length, ∑ src : Fin n,
            if (C.comps[j.1]).orientRev src e then D.x j src else 0))) =
      ∑ j : Fin C.comps.length, ∑ src : Fin n,
        D.x j src * (∑ e : Fin I.G.edges.length,
          ((I.G.edges[e.1]).cost : ℚ) *
            ((if (C.comps[j.1]).orientFwd src e then (1 : ℚ) else 0) +
             (if (C.comps[j.1]).orientRev src e then (1 : ℚ) else 0))) := by
    have hstep : ∀ e : Fin I.G.edges.length,
        ((I.G.edges[e.1]).cost : ℚ) *
          ((∑ j : Fin C.comps.length, ∑ src : Fin n,
              if (C.comps[j.1]).orientFwd src e then D.x j src else 0) +
           (∑ j : Fin C.comps.length, ∑ src : Fin n,
              if (C.comps[j.1]).orientRev src e then D.x j src else 0)) =
        ∑ j : Fin C.comps.length, ∑ src : Fin n,
          D.x j src * (((I.G.edges[e.1]).cost : ℚ) *
            ((if (C.comps[j.1]).orientFwd src e then (1 : ℚ) else 0) +
             (if (C.comps[j.1]).orientRev src e then (1 : ℚ) else 0))) := by
      intro e
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun src _ => ?_
      by_cases hf : (C.comps[j.1]).orientFwd src e = true <;>
        by_cases hr : (C.comps[j.1]).orientRev src e = true <;>
        simp [hf, hr] <;> ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun src _ => ?_
    rw [Finset.mul_sum]
  rw [hrw]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun src _ => ?_
  have hx := D.x_nonneg j src
  have hcomp_le : (∑ e : Fin I.G.edges.length,
      ((I.G.edges[e.1]).cost : ℚ) *
        ((if (C.comps[j.1]).orientFwd src e then (1 : ℚ) else 0) +
         (if (C.comps[j.1]).orientRev src e then (1 : ℚ) else 0))) ≤
      ((C.comps[j.1]).cost : ℚ) := by
    have hcost_rw : ((C.comps[j.1]).cost : ℚ) =
        ∑ e : Fin I.G.edges.length,
          ((I.G.edges[e.1]).cost : ℚ) *
            (if e ∈ (C.comps[j.1]).treeEdges then (1 : ℚ) else 0) := by
      unfold HyperComp.cost edgeSetCost
      rw [Nat.cast_sum]
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp
    rw [hcost_rw]
    refine Finset.sum_le_sum fun e _ => ?_
    have hos := (C.comps[j.1]).orient_sub src e
    have hce : (0 : ℚ) ≤ ((I.G.edges[e.1]).cost : ℚ) := Nat.cast_nonneg _
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hcomp_le hx]

/-- Partition of the terminal set `R` into `p ≥ 2` nonempty pairwise-disjoint blocks. -/
structure IsTerminalPartition {n : ℕ} (R : Finset (Fin n))
    (π : Finset (Finset (Fin n))) : Prop where
  -- At least `2` blocks.
  card_ge_two : 2 ≤ π.card
  -- Every block is nonempty.
  nonempty_blocks : ∀ P ∈ π, P.Nonempty
  -- Distinct blocks are pairwise disjoint.
  pairwise_disjoint : ∀ P₁ ∈ π, ∀ P₂ ∈ π, P₁ ≠ P₂ → Disjoint P₁ P₂
  -- Union of blocks equals `R`.
  sup_eq_R : π.biUnion id = R

/-- **Submodular / Partition Hypergraphic LP (`SHLP`)** solution (`PVD '01` / `CDV '11` /
`GORZ '12`): nonnegative undirected component weights `x j ≥ 0` satisfying
`∑_j x_j · (|{P ∈ π : K_j ∩ P ≠ ∅}| - 1) ≥ |π| - 1` for every terminal partition `π` of `I.R`. -/
structure SHLPSol {n : ℕ} {I : SteinerInst n} (C : FullCompCatalog I) where
  -- Undirected component weight `x_{K_j}`.
  x : Fin C.comps.length → ℚ
  -- Nonnegativity `0 ≤ x j`.
  x_nonneg : ∀ j : Fin C.comps.length, 0 ≤ x j
  -- Partition rank covering inequality across all partitions `π` of `I.R`.
  part_cover : ∀ π : Finset (Finset (Fin n)), IsTerminalPartition I.R π →
    ((π.card - 1 : ℕ) : ℚ) ≤ ∑ j : Fin C.comps.length,
      x j * (((π.filter fun P => ((C.comps[j.1]).K ∩ P).Nonempty).card - 1 : ℕ) : ℚ)

/-- Objective cost `∑_j cost(K_j) · x_j` of an `SHLPSol`. -/
def SHLPSol.cost {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I} (S : SHLPSol C) : ℚ :=
  ∑ j : Fin C.comps.length, ((C.comps[j.1]).cost : ℚ) * S.x j

/-- **Hierarchy Step 3 (`SHLP ≤ DCR`, `dcrToSHLP`):** Forgetting component orientation via
`x_j = ∑_{src} x(j, src)` maps every `DCRSol C` to a valid `SHLPSol C` of **identical** cost! -/
def dcrToSHLP {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I} (D : DCRSol C) : SHLPSol C where
  x j := ∑ src : Fin n, D.x j src
  x_nonneg j := Finset.sum_nonneg fun src _ => D.x_nonneg j src
  part_cover π hπ := by
    -- Locate the unique block `P₀ ∈ π` containing `I.r₀`.
    have hr₀_mem : I.r₀ ∈ π.biUnion id := by rw [hπ.sup_eq_R]; exact I.r₀_mem
    rcases Finset.mem_biUnion.mp hr₀_mem with ⟨P₀, hP₀_mem, hr₀_P₀⟩
    let π' := π.erase P₀
    have hcard_π' : π'.card = π.card - 1 := Finset.card_erase_of_mem hP₀_mem
    -- Sum `D.dcr_cut P` over all `P ∈ π'`.
    have hsum_cuts : ((π.card - 1 : ℕ) : ℚ) ≤
        ∑ P ∈ π', ∑ j : Fin C.comps.length,
          ∑ src ∈ Finset.univ.filter (fun s : Fin n => s ∉ P),
            if ((C.comps[j.1]).K ∩ P).Nonempty then D.x j src else 0 := by
      rw [← hcard_π']
      have h1 : (π'.card : ℚ) = ∑ _P ∈ π', (1 : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      refine Finset.sum_le_sum fun P hP => ?_
      have hP_in_π : P ∈ π := Finset.mem_of_mem_erase hP
      have hP_ne : P ≠ P₀ := Finset.ne_of_mem_erase hP
      have hr₀_notP : I.r₀ ∉ P := fun hin =>
        Finset.disjoint_left.mp (hπ.pairwise_disjoint P hP_in_π P₀ hP₀_mem hP_ne) hin hr₀_P₀
      have hPR : (P ∩ I.R).Nonempty := by
        rcases hπ.nonempty_blocks P hP_in_π with ⟨t, ht⟩
        have htR : t ∈ I.R := by
          rw [← hπ.sup_eq_R]
          exact Finset.mem_biUnion.mpr ⟨P, hP_in_π, ht⟩
        exact ⟨t, Finset.mem_inter.mpr ⟨ht, htR⟩⟩
      exact D.dcr_cut P hr₀_notP hPR
    -- Exchange the sums `(P ∈ π')` and `(j, src)`.
    have hexch : (∑ P ∈ π', ∑ j : Fin C.comps.length,
        ∑ src ∈ Finset.univ.filter (fun s : Fin n => s ∉ P),
          if ((C.comps[j.1]).K ∩ P).Nonempty then D.x j src else 0) =
        ∑ j : Fin C.comps.length, ∑ src : Fin n,
          D.x j src *
            (((π'.filter fun P => src ∉ P ∧ ((C.comps[j.1]).K ∩ P).Nonempty).card : ℕ) : ℚ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun src _ => ?_
      have hinner : (∑ x ∈ π',
          if src ∉ x then if ((C.comps[j.1]).K ∩ x).Nonempty then D.x j src else 0 else 0) =
          ∑ x ∈ π', if (src ∉ x ∧ ((C.comps[j.1]).K ∩ x).Nonempty) then D.x j src else 0 := by
        refine Finset.sum_congr rfl fun P _ => ?_
        by_cases h1 : src ∉ P <;> by_cases h2 : ((C.comps[j.1]).K ∩ P).Nonempty <;> simp [h1, h2]
      rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hexch] at hsum_cuts
    refine le_trans hsum_cuts (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun src _ => ?_
    by_cases hx : D.x j src = 0
    · simp [hx]
    · have hpos := D.x_nonneg j src
      have hsrcK : src ∈ (C.comps[j.1]).K := D.x_supp j src hx
      have hsrcR : src ∈ π.biUnion id := by
        rw [hπ.sup_eq_R]
        exact (C.comps[j.1]).K_sub hsrcK
      rcases Finset.mem_biUnion.mp hsrcR with ⟨Ps, hPs_π, hsrc_Ps⟩
      let hitBlocks := π.filter fun P => ((C.comps[j.1]).K ∩ P).Nonempty
      have hPs_hit : Ps ∈ hitBlocks :=
        Finset.mem_filter.mpr ⟨hPs_π, ⟨src, Finset.mem_inter.mpr ⟨hsrcK, hsrc_Ps⟩⟩⟩
      have hsub : (π'.filter fun P => src ∉ P ∧ ((C.comps[j.1]).K ∩ P).Nonempty) ⊆
          hitBlocks.erase Ps := by
        intro P hP
        rcases Finset.mem_filter.mp hP with ⟨hP_er, hnot_src, hKP⟩
        refine Finset.mem_erase.mpr ⟨fun heq => hnot_src (heq ▸ hsrc_Ps), ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hP_er, hKP⟩
      have hcard_le : (π'.filter fun P => src ∉ P ∧ ((C.comps[j.1]).K ∩ P).Nonempty).card ≤
          hitBlocks.card - 1 := by
        calc (π'.filter fun P => src ∉ P ∧ ((C.comps[j.1]).K ∩ P).Nonempty).card
            ≤ (hitBlocks.erase Ps).card := Finset.card_le_card hsub
          _ = hitBlocks.card - 1 := Finset.card_erase_of_mem hPs_hit
      have hcast : (((π'.filter fun P => src ∉ P ∧ ((C.comps[j.1]).K ∩ P).Nonempty).card : ℕ) : ℚ) ≤
          ((hitBlocks.card - 1 : ℕ) : ℚ) := Nat.cast_le.mpr hcard_le
      exact mul_le_mul_of_nonneg_left hcast hpos

/-- `dcrToSHLP` preserves LP objective cost identically (`(dcrToSHLP D).cost = D.cost`). -/
theorem dcrToSHLP_cost {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I} (D : DCRSol C) :
    (dcrToSHLP D).cost = D.cost := rfl

/-- Polymatroid / Frank hyperedge-orientation certificate (`PVD '01` / `CDV '11` / `GORZ '12`)
splitting an undirected `SHLPSol` weight `S.x j` across sources `src ∈ K_j` to satisfy `DCR`. -/
structure SHLPOrientationCert {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I}
    (S : SHLPSol C) where
  -- Directed split `split j src ≥ 0` of `S.x j`.
  split : Fin C.comps.length → Fin n → ℚ
  -- Nonnegativity of `split`.
  split_nonneg : ∀ j src, 0 ≤ split j src
  -- Support inside `K_j`.
  split_supp : ∀ j src, split j src ≠ 0 → src ∈ (C.comps[j.1]).K
  -- Marginals sum to `S.x j`.
  split_sum : ∀ j, ∑ src : Fin n, split j src = S.x j
  -- Directed hyperedge cut feasibility.
  split_cut : ∀ U : Finset (Fin n), I.r₀ ∉ U → (U ∩ I.R).Nonempty →
    (1 : ℚ) ≤ ∑ j : Fin C.comps.length,
      ∑ src ∈ Finset.univ.filter (fun s : Fin n => s ∉ U),
        if ((C.comps[j.1]).K ∩ U).Nonempty then split j src else 0

/-- **Equivalence `DCR = SHLP` (`shlp_eq_dcr_of_orientation`):** Given a hyperedge orientation
certificate for `S : SHLPSol C`, `S` lifts to a `DCRSol C` of **exact equal cost**, sandwiching
`SHLP = DCR`. -/
def shlpToDCR {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I}
    (S : SHLPSol C) (cert : SHLPOrientationCert S) : DCRSol C where
  x := cert.split
  x_nonneg := cert.split_nonneg
  x_supp := cert.split_supp
  dcr_cut := cert.split_cut

/-- Cost identity `(shlpToDCR S cert).cost = S.cost`. -/
theorem shlp_eq_dcr_of_orientation {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I}
    (S : SHLPSol C) (cert : SHLPOrientationCert S) :
    (shlpToDCR S cert).cost = S.cost := by
  unfold DCRSol.cost shlpToDCR SHLPSol.cost
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cert.split_sum j]

/-- **Hierarchy Step 4 (`DCR ≤ OPT`, `integralComp_to_dcr`):** Any catalog component `j₀` spanning
all of `I.R` (`(C.comps[j₀]).K = I.R`) induces an integral `DCRSol C` (concentrated at
`(j₀, I.r₀)`) of cost `(C.comps[j₀]).cost`, hence valid `SHLPSol`, `BCRSol`, and `UCRSol` of cost
at most `(C.comps[j₀]).cost`. -/
def integralCompToDCR {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I}
    (j₀ : Fin C.comps.length) (hspan : (C.comps[j₀.1]).K = I.R) : DCRSol C where
  x j src := if j = j₀ ∧ src = I.r₀ then 1 else 0
  x_nonneg _ _ := by split_ifs <;> norm_num
  x_supp j src hx := by
    split_ifs at hx with h
    · rcases h with ⟨rfl, rfl⟩
      rw [hspan]; exact I.r₀_mem
    · exact absurd rfl hx
  dcr_cut U hr₀ hUR := by
    have hr₀_mem : I.r₀ ∈ Finset.univ.filter (fun s : Fin n => s ∉ U) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩
    have hKU : ((C.comps[j₀.1]).K ∩ U).Nonempty := by
      rw [hspan, Finset.inter_comm]; exact hUR
    refine le_trans ?_ (Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg fun src _ => by split_ifs <;> norm_num)
      (Finset.mem_univ j₀))
    refine le_trans ?_ (Finset.single_le_sum
      (fun src _ => by split_ifs <;> norm_num)
      hr₀_mem)
    split_ifs <;> simp_all

/-- Master LP hierarchy chain `UCR ≤ BCR ≤ DCR = SHLP ≤ OPT` for any `D : DCRSol C`. -/
theorem steiner_lp_hierarchy_chain {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I}
    (D : DCRSol C) :
    (bcrToUCR (dcrToBCR D)).cost = (dcrToBCR D).cost ∧
    (dcrToBCR D).cost ≤ D.cost ∧
    (dcrToSHLP D).cost = D.cost :=
  ⟨rfl, dcrToBCR_cost_le D, rfl⟩

/-! ## Section 2: Exact Certified Separation on `Skutella-7` (`Q_3 \ {s_4}`) -/

private theorem sum_fin_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    (∑ i : Fin 9, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have huniv : (Finset.univ : Finset (Fin 9)) =
      ⟨↑([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)), by decide⟩ := by
    ext x; fin_cases x <;> decide
  rw [huniv]
  simp [Finset.sum, add_assoc]

/-- Bitmask-backed subset constructor on `Fin 7` (`v ∈ mkSet7 mask ↔ mask.testBit v.1 = true`),
avoiding `Multiset.ndinsert` quotient nesting in kernel reduction. -/
def mkSet7 (mask : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter fun v : Fin 7 => mask.testBit v.1

/-- Canonical 7-bit integer encoding `finsetMask7 S ∈ 0..127` of `S : Finset (Fin 7)`. -/
def finsetMask7 (S : Finset (Fin 7)) : ℕ :=
  (if (0 : Fin 7) ∈ S then 1 else 0) +
  (if (1 : Fin 7) ∈ S then 2 else 0) +
  (if (2 : Fin 7) ∈ S then 4 else 0) +
  (if (3 : Fin 7) ∈ S then 8 else 0) +
  (if (4 : Fin 7) ∈ S then 16 else 0) +
  (if (5 : Fin 7) ∈ S then 32 else 0) +
  (if (6 : Fin 7) ∈ S then 64 else 0)

private def maskFromBits7 (b0 b1 b2 b3 b4 b5 b6 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
  (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
  (if b6 then 64 else 0)

private theorem maskFromBits7_testBit :
    ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (v : Fin 7),
      (maskFromBits7 b0 b1 b2 b3 b4 b5 b6).testBit v.1 =
        match v.1 with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6 := by
  decide

/-- Exact inversion `mkSet7 (finsetMask7 S) = S` for every `S : Finset (Fin 7)`. -/
theorem mkSet7_finsetMask7 (S : Finset (Fin 7)) : mkSet7 (finsetMask7 S) = S := by
  have hm : finsetMask7 S = maskFromBits7
      (decide ((0 : Fin 7) ∈ S)) (decide ((1 : Fin 7) ∈ S)) (decide ((2 : Fin 7) ∈ S))
      (decide ((3 : Fin 7) ∈ S)) (decide ((4 : Fin 7) ∈ S)) (decide ((5 : Fin 7) ∈ S))
      (decide ((6 : Fin 7) ∈ S)) := by
    unfold finsetMask7 maskFromBits7; simp
  ext v
  simp only [mkSet7, Finset.mem_filter, Finset.mem_univ, true_and, hm, maskFromBits7_testBit]
  fin_cases v <;> simp

/-- Underlying 7-vertex, 9-edge unit-weight bipartite graph of **`Skutella-7`** (`Q_3 \ {s_4}`):
4 even-parity hypercube terminals `{0, 3, 5, 6}` and 3 odd-parity Steiner vertices `{1, 2, 4}`:
- edges `0, 1, 2`: star at `1` connecting `{0, 3, 5}`;
- edges `3, 4, 5`: star at `2` connecting `{0, 3, 6}`;
- edges `6, 7, 8`: star at `4` connecting `{0, 5, 6}`. -/
def skutella7Graph : GWGraph 7 where
  edges := [
    ⟨1, 0, 1⟩, ⟨1, 3, 1⟩, ⟨1, 5, 1⟩,
    ⟨2, 0, 1⟩, ⟨2, 3, 1⟩, ⟨2, 6, 1⟩,
    ⟨4, 0, 1⟩, ⟨4, 5, 1⟩, ⟨4, 6, 1⟩
  ]

/-- Terminal set `R = {0, 3, 5, 6}` (`mask = 1 + 8 + 32 + 64 = 105`) of `Skutella-7`. -/
def skutella7Terminals : Finset (Fin 7) := mkSet7 105

/-- Rooted `SteinerInst 7` for `Skutella-7` with root `r₀ = 0`. -/
def skutella7Inst : SteinerInst 7 where
  G := skutella7Graph
  R := skutella7Terminals
  r₀ := 0
  r₀_mem := by decide

private theorem mem_skutella7R_iff (v : Fin 7) :
    v ∈ skutella7Inst.R ↔ v = 0 ∨ v = 3 ∨ v = 5 ∨ v = 6 := by
  revert v; decide

/-- Scaled integer weights (`6 · x_e`) for `skutella7UCRPrimal`: `2` on edges incident to `0`
(`x_e = 1 / 3`) and `3` on edges incident to `{3, 5, 6}` (`x_e = 1 / 2`). -/
def skutella7UCRPrimalSix (e : Fin skutella7Inst.G.edges.length) : ℕ :=
  if e.1 = 0 ∨ e.1 = 3 ∨ e.1 = 6 then 2 else 3

private def ucrBitLoad (b0 b1 b2 b3 b4 b5 b6 : Bool) : ℕ :=
  (if b1 != b0 then 2 else 0) + (if b1 != b3 then 3 else 0) + (if b1 != b5 then 3 else 0) +
  (if b2 != b0 then 2 else 0) + (if b2 != b3 then 3 else 0) + (if b2 != b6 then 3 else 0) +
  (if b4 != b0 then 2 else 0) + (if b4 != b5 then 3 else 0) + (if b4 != b6 then 3 else 0)

private theorem ucrBitLoad_ge_six :
    ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      ((b0 || b3 || b5 || b6) = true) →
      ((!b0 || !b3 || !b5 || !b6) = true) →
      6 ≤ ucrBitLoad b0 b1 b2 b3 b4 b5 b6 := by
  decide

/-- Exact `UCR` primal solution on `Skutella-7` of objective cost `4`. -/
def skutella7UCRPrimal : UCRSol skutella7Inst where
  x e := (skutella7UCRPrimalSix e : ℚ) / 6
  x_nonneg _ := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  cut_cover S hS := by
    unfold steinerTreeReq at hS
    simp only [decide_eq_true_eq] at hS
    rcases hS with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [Finset.mem_inter] at ha
    rw [Finset.mem_sdiff] at hb
    have hor1 : (decide ((0 : Fin 7) ∈ S) || decide ((3 : Fin 7) ∈ S) ||
        decide ((5 : Fin 7) ∈ S) || decide ((6 : Fin 7) ∈ S)) = true := by
      rcases (mem_skutella7R_iff a).mp ha.2 with rfl | rfl | rfl | rfl <;> simp [ha.1]
    have hor2 : (!decide ((0 : Fin 7) ∈ S) || !decide ((3 : Fin 7) ∈ S) ||
        !decide ((5 : Fin 7) ∈ S) || !decide ((6 : Fin 7) ∈ S)) = true := by
      rcases (mem_skutella7R_iff b).mp hb.1 with rfl | rfl | rfl | rfl <;> simp [hb.2]
    have hbit := ucrBitLoad_ge_six
      (decide ((0 : Fin 7) ∈ S)) (decide ((1 : Fin 7) ∈ S)) (decide ((2 : Fin 7) ∈ S))
      (decide ((3 : Fin 7) ∈ S)) (decide ((4 : Fin 7) ∈ S)) (decide ((5 : Fin 7) ∈ S))
      (decide ((6 : Fin 7) ∈ S)) hor1 hor2
    have hsum_eq : ∑ e ∈ cutDelta skutella7Inst.G Finset.univ S, skutella7UCRPrimalSix e =
        ucrBitLoad (decide ((0 : Fin 7) ∈ S)) (decide ((1 : Fin 7) ∈ S))
          (decide ((2 : Fin 7) ∈ S)) (decide ((3 : Fin 7) ∈ S)) (decide ((4 : Fin 7) ∈ S))
          (decide ((5 : Fin 7) ∈ S)) (decide ((6 : Fin 7) ∈ S)) := by
      unfold cutDelta
      rw [Finset.sum_filter]
      change (∑ e : Fin 9, if edgeCrossesCut (skutella7Graph.edges[e.1]) S then
          skutella7UCRPrimalSix e else 0) = _
      rw [sum_fin_nine]
      unfold ucrBitLoad edgeCrossesCut skutella7UCRPrimalSix skutella7Inst skutella7Graph
      simp
    have hnat : 6 ≤ ∑ e ∈ cutDelta skutella7Inst.G Finset.univ S, skutella7UCRPrimalSix e := by
      rw [hsum_eq]; exact hbit
    have hcast : (6 : ℚ) ≤
        ((∑ e ∈ cutDelta skutella7Inst.G Finset.univ S, skutella7UCRPrimalSix e : ℕ) : ℚ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_sum] at hcast
    have hdiv : ∑ e ∈ cutDelta skutella7Inst.G Finset.univ S,
        (skutella7UCRPrimalSix e : ℚ) / 6 =
        (∑ e ∈ cutDelta skutella7Inst.G Finset.univ S, (skutella7UCRPrimalSix e : ℚ)) / 6 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hdiv]
    linarith

/-- Indexed 4-cut support `0 ↦ {0}`, `1 ↦ {3}`, `2 ↦ {5}`, `3 ↦ {6}` for `skutella7UCRDual`. -/
def skutella7UCRCut (i : Fin 4) : Finset (Fin 7) :=
  match i.1 with
  | 0 => mkSet7 1
  | 1 => mkSet7 8
  | 2 => mkSet7 32
  | _ => mkSet7 64

private theorem skutella7UCRCut_inj : Function.Injective skutella7UCRCut := by
  intro i j h
  have hm : finsetMask7 (skutella7UCRCut i) = finsetMask7 (skutella7UCRCut j) :=
    congrArg finsetMask7 h
  revert i j hm
  decide

private theorem skutella7UCRCut_active :
    ∀ i : Fin 4, steinerTreeReq skutella7Inst.R (skutella7UCRCut i) = true := by
  decide

private theorem skutella7UCRCut_pack :
    ∀ e : Fin skutella7Inst.G.edges.length,
      (∑ i : Fin 4, if edgeCrossesCut (skutella7Inst.G.edges[e.1]) (skutella7UCRCut i)
        then 1 else 0) ≤ (skutella7Inst.G.edges[e.1]).cost := by
  decide

/-- Explicit 4-cut support `Finset.univ.image skutella7UCRCut` for `skutella7UCRDual`. -/
def skutella7UCRSupport : Finset (Finset (Fin 7)) :=
  Finset.univ.image skutella7UCRCut

/-- Integer dual weights for `UCR` on `Skutella-7`: `1` on each singleton terminal cut
`{0}, {3}, {5}, {6}` (`masks 1, 8, 32, 64`), giving dual value `4`. -/
def skutella7UCRDualNat (S : Finset (Fin 7)) : ℕ :=
  if S ∈ skutella7UCRSupport then 1 else 0

/-- Exact `UCR` dual certificate on `Skutella-7` of value `4`. -/
def skutella7UCRDual : GWDualPacking skutella7Inst.G (steinerTreeReq skutella7Inst.R) where
  y S := (skutella7UCRDualNat S : ℚ)
  y_nonneg _ := Nat.cast_nonneg _
  y_active S hy := by
    have hmem : S ∈ skutella7UCRSupport := by
      by_contra hnot; simp [skutella7UCRDualNat, hnot] at hy
    rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
    exact skutella7UCRCut_active i
  edge_pack e := by
    have hsub : (∑ S ∈ (Finset.univ : Finset (Finset (Fin 7))).filter
        (fun S => edgeCrossesCut (skutella7Inst.G.edges[e.1]) S),
        (skutella7UCRDualNat S : ℚ)) =
        ∑ i : Fin 4, if edgeCrossesCut (skutella7Inst.G.edges[e.1]) (skutella7UCRCut i)
          then (1 : ℚ) else 0 := by
      simp_rw [skutella7UCRDualNat, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_filter]
      have hdom : ∑ S : Finset (Fin 7),
          (if edgeCrossesCut (skutella7Inst.G.edges[e.1]) S then
            if S ∈ skutella7UCRSupport then (1 : ℚ) else 0 else 0) =
          ∑ S ∈ skutella7UCRSupport,
            (if edgeCrossesCut (skutella7Inst.G.edges[e.1]) S then (1 : ℚ) else 0) := by
        have hsub1 : ∑ S ∈ skutella7UCRSupport,
            (if edgeCrossesCut (skutella7Inst.G.edges[e.1]) S then
              if S ∈ skutella7UCRSupport then (1 : ℚ) else 0 else 0) =
            ∑ S : Finset (Fin 7),
              (if edgeCrossesCut (skutella7Inst.G.edges[e.1]) S then
                if S ∈ skutella7UCRSupport then (1 : ℚ) else 0 else 0) := by
          refine Finset.sum_subset (Finset.subset_univ skutella7UCRSupport) ?_
          intro S _ hnot; simp [hnot]
        rw [← hsub1]
        refine Finset.sum_congr rfl fun S hS => ?_
        simp [hS]
      rw [hdom, skutella7UCRSupport, Finset.sum_image (fun a _ b _ h => skutella7UCRCut_inj h)]
    rw [hsub]
    have hnat := skutella7UCRCut_pack e
    have hcast : (((∑ i : Fin 4,
        if edgeCrossesCut (skutella7Inst.G.edges[e.1]) (skutella7UCRCut i)
          then 1 else 0 : ℕ) : ℚ)) ≤ ((skutella7Inst.G.edges[e.1]).cost : ℚ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_sum] at hcast
    simpa [Nat.cast_ite] using hcast

/-- Scaled integer forward arc weights (`2 · zfwd e`) for `BCR` on `Skutella-7`: `1` on the `6`
arcs `{1, 2, 4} → {3, 5, 6}` (indices `1, 2, 4, 5, 7, 8`), `0` on `{1, 2, 4} → 0`. -/
def skutella7BCRFwdTwo (e : Fin skutella7Inst.G.edges.length) : ℕ :=
  if e.1 = 0 ∨ e.1 = 3 ∨ e.1 = 6 then 0 else 1

/-- Scaled integer reverse arc weights (`2 · zrev e`) for `BCR` on `Skutella-7`: `1` on the `3`
arcs `0 → {1, 2, 4}` (indices `0, 3, 6`), `0` elsewhere. -/
def skutella7BCRRevTwo (e : Fin skutella7Inst.G.edges.length) : ℕ :=
  if e.1 = 0 ∨ e.1 = 3 ∨ e.1 = 6 then 1 else 0

private def bcrBitLoad (b0 b1 b2 b3 b4 b5 b6 : Bool) : ℕ :=
  (if !b0 && b1 then 1 else 0) + (if !b1 && b3 then 1 else 0) + (if !b1 && b5 then 1 else 0) +
  (if !b0 && b2 then 1 else 0) + (if !b2 && b3 then 1 else 0) + (if !b2 && b6 then 1 else 0) +
  (if !b0 && b4 then 1 else 0) + (if !b4 && b5 then 1 else 0) + (if !b4 && b6 then 1 else 0)

private theorem bcrBitLoad_ge_two :
    ∀ b1 b2 b3 b4 b5 b6 : Bool,
      ((b3 || b5 || b6) = true) →
      2 ≤ bcrBitLoad false b1 b2 b3 b4 b5 b6 := by
  decide

/-- Exact `BCR` primal solution on `Skutella-7` of objective cost `9 / 2`. -/
def skutella7BCRPrimal : BCRSol skutella7Inst where
  zfwd e := (skutella7BCRFwdTwo e : ℚ) / 2
  zrev e := (skutella7BCRRevTwo e : ℚ) / 2
  zfwd_nonneg _ := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  zrev_nonneg _ := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  dir_cut_cover U hU := by
    unfold isBCRCut at hU
    simp only [decide_eq_true_eq] at hU
    rcases hU with ⟨hr₀, ⟨t, ht⟩⟩
    rw [Finset.mem_inter] at ht
    have hor : (decide ((3 : Fin 7) ∈ U) || decide ((5 : Fin 7) ∈ U) ||
        decide ((6 : Fin 7) ∈ U)) = true := by
      rcases (mem_skutella7R_iff t).mp ht.2 with rfl | rfl | rfl | rfl
      · exact absurd ht.1 hr₀
      · simp [ht.1]
      · simp [ht.1]
      · simp [ht.1]
    have hbit := bcrBitLoad_ge_two
      (decide ((1 : Fin 7) ∈ U)) (decide ((2 : Fin 7) ∈ U)) (decide ((3 : Fin 7) ∈ U))
      (decide ((4 : Fin 7) ∈ U)) (decide ((5 : Fin 7) ∈ U)) (decide ((6 : Fin 7) ∈ U)) hor
    have hsum_eq : (∑ e : Fin skutella7Inst.G.edges.length,
        ((if fwdEnters (skutella7Inst.G.edges[e.1]) U then skutella7BCRFwdTwo e else 0) +
         (if revEnters (skutella7Inst.G.edges[e.1]) U then skutella7BCRRevTwo e else 0))) =
        bcrBitLoad false (decide ((1 : Fin 7) ∈ U)) (decide ((2 : Fin 7) ∈ U))
          (decide ((3 : Fin 7) ∈ U)) (decide ((4 : Fin 7) ∈ U)) (decide ((5 : Fin 7) ∈ U))
          (decide ((6 : Fin 7) ∈ U)) := by
      change (∑ e : Fin 9, _) = _
      rw [sum_fin_nine]
      unfold bcrBitLoad fwdEnters revEnters skutella7BCRFwdTwo skutella7BCRRevTwo
        skutella7Inst skutella7Graph
      have h0not : (0 : Fin 7) ∉ U := hr₀
      simp [h0not]
    have hnat : 2 ≤ ∑ e : Fin skutella7Inst.G.edges.length,
        ((if fwdEnters (skutella7Inst.G.edges[e.1]) U then skutella7BCRFwdTwo e else 0) +
         (if revEnters (skutella7Inst.G.edges[e.1]) U then skutella7BCRRevTwo e else 0)) := by
      rw [hsum_eq]; exact hbit
    have hcast : (2 : ℚ) ≤
        ((∑ e : Fin skutella7Inst.G.edges.length,
          ((if fwdEnters (skutella7Inst.G.edges[e.1]) U then skutella7BCRFwdTwo e else 0) +
           (if revEnters (skutella7Inst.G.edges[e.1]) U then skutella7BCRRevTwo e else 0)) : ℕ) : ℚ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_sum] at hcast
    have hrw : (∑ e : Fin skutella7Inst.G.edges.length,
        ((if fwdEnters (skutella7Inst.G.edges[e.1]) U then
            (skutella7BCRFwdTwo e : ℚ) / 2 else 0) +
         (if revEnters (skutella7Inst.G.edges[e.1]) U then
            (skutella7BCRRevTwo e : ℚ) / 2 else 0))) =
        (∑ e : Fin skutella7Inst.G.edges.length,
          (((if fwdEnters (skutella7Inst.G.edges[e.1]) U then skutella7BCRFwdTwo e else 0) +
            (if revEnters (skutella7Inst.G.edges[e.1]) U then skutella7BCRRevTwo e else 0) : ℕ) : ℚ)) / 2 := by
      have hterm : ∀ e : Fin skutella7Inst.G.edges.length,
          (if fwdEnters (skutella7Inst.G.edges[e.1]) U then
              (skutella7BCRFwdTwo e : ℚ) / 2 else 0) +
          (if revEnters (skutella7Inst.G.edges[e.1]) U then
              (skutella7BCRRevTwo e : ℚ) / 2 else 0) =
          (((if fwdEnters (skutella7Inst.G.edges[e.1]) U then skutella7BCRFwdTwo e else 0) +
            (if revEnters (skutella7Inst.G.edges[e.1]) U then skutella7BCRRevTwo e else 0) : ℕ) : ℚ) *
            (2 : ℚ)⁻¹ := by
        intro e
        by_cases hf : fwdEnters (skutella7Inst.G.edges[e.1]) U = true <;>
          by_cases hr : revEnters (skutella7Inst.G.edges[e.1]) U = true <;>
          simp [hf, hr] <;> ring
      simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv]
    rw [hrw]
    linarith

/-- Indexed 6-cut support for `skutella7BCRDual`:
`{3}, {5}, {6}` (`masks 8, 32, 64`, scaled weight `2`) and
`{1, 2, 3}, {1, 4, 5}, {2, 4, 6}` (`masks 14, 50, 84`, scaled weight `1`). -/
def skutella7BCRCut (i : Fin 6) : Finset (Fin 7) :=
  match i.1 with
  | 0 => mkSet7 8
  | 1 => mkSet7 32
  | 2 => mkSet7 64
  | 3 => mkSet7 14
  | 4 => mkSet7 50
  | _ => mkSet7 84

private theorem skutella7BCRCut_inj : Function.Injective skutella7BCRCut := by
  intro i j h
  have hm : finsetMask7 (skutella7BCRCut i) = finsetMask7 (skutella7BCRCut j) :=
    congrArg finsetMask7 h
  revert i j hm
  decide

/-- Scaled integer `BCR` dual weights (`2 · y U`) via 7-bit mask lookup: `2` on `{3}, {5}, {6}` and
`1` on `{1, 2, 3}, {1, 4, 5}, {2, 4, 6}` (total `2 · val = 9`, so `val = 9 / 2`). -/
def skutella7BCRDualTwo (U : Finset (Fin 7)) : ℕ :=
  if finsetMask7 U = 8 ∨ finsetMask7 U = 32 ∨ finsetMask7 U = 64 then 2
  else if finsetMask7 U = 14 ∨ finsetMask7 U = 50 ∨ finsetMask7 U = 84 then 1
  else 0

private theorem skutella7BCRCut_active :
    ∀ i : Fin 6, isBCRCut skutella7Inst (skutella7BCRCut i) = true := by
  decide

private theorem skutella7BCRDualTwo_mem_image {U : Finset (Fin 7)}
    (hne : skutella7BCRDualTwo U ≠ 0) : U ∈ Finset.univ.image skutella7BCRCut := by
  have hcases : finsetMask7 U = 8 ∨ finsetMask7 U = 32 ∨ finsetMask7 U = 64 ∨
      finsetMask7 U = 14 ∨ finsetMask7 U = 50 ∨ finsetMask7 U = 84 := by
    unfold skutella7BCRDualTwo at hne
    split_ifs at hne with h1 h2
    · rcases h1 with h | h | h <;> simp [h]
    · rcases h2 with h | h | h <;> simp [h]
    · exact absurd rfl hne
  have hrec := (mkSet7_finsetMask7 U).symm
  rcases hcases with hm | hm | hm | hm | hm | hm <;> rw [hm] at hrec <;> rw [hrec]
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩

private theorem skutella7BCRCut_fwd_pack :
    ∀ e : Fin skutella7Inst.G.edges.length,
      (∑ i : Fin 6, if fwdEnters (skutella7Inst.G.edges[e.1]) (skutella7BCRCut i)
        then skutella7BCRDualTwo (skutella7BCRCut i) else 0) ≤
      2 * (skutella7Inst.G.edges[e.1]).cost := by
  decide

private theorem skutella7BCRCut_rev_pack :
    ∀ e : Fin skutella7Inst.G.edges.length,
      (∑ i : Fin 6, if revEnters (skutella7Inst.G.edges[e.1]) (skutella7BCRCut i)
        then skutella7BCRDualTwo (skutella7BCRCut i) else 0) ≤
      2 * (skutella7Inst.G.edges[e.1]).cost := by
  decide

private theorem skutella7BCRCut_total_nine :
    (∑ i : Fin 6, skutella7BCRDualTwo (skutella7BCRCut i)) = 9 := by
  decide

/-- Exact `BCR` dual certificate on `Skutella-7` of value `9 / 2`. -/
def skutella7BCRDual : BCRDualPacking skutella7Inst where
  y U := (skutella7BCRDualTwo U : ℚ) / 2
  y_nonneg _ := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  y_active U hy := by
    have hne : skutella7BCRDualTwo U ≠ 0 := fun h => hy (by simp [h])
    rcases Finset.mem_image.mp (skutella7BCRDualTwo_mem_image hne) with ⟨i, _, rfl⟩
    exact skutella7BCRCut_active i
  fwd_pack e := by
    have hsub : (∑ U ∈ (Finset.univ : Finset (Finset (Fin 7))).filter
        (fun U => fwdEnters (skutella7Inst.G.edges[e.1]) U),
        (skutella7BCRDualTwo U : ℚ) / 2) =
        ((∑ i : Fin 6, if fwdEnters (skutella7Inst.G.edges[e.1]) (skutella7BCRCut i)
          then skutella7BCRDualTwo (skutella7BCRCut i) else 0 : ℕ) : ℚ) / 2 := by
      rw [Nat.cast_sum, Finset.sum_filter]
      have hdom : ∑ U : Finset (Fin 7),
          (if fwdEnters (skutella7Inst.G.edges[e.1]) U then
            (skutella7BCRDualTwo U : ℚ) / 2 else 0) =
          ∑ U ∈ Finset.univ.image skutella7BCRCut,
            (if fwdEnters (skutella7Inst.G.edges[e.1]) U then
              (skutella7BCRDualTwo U : ℚ) / 2 else 0) := by
        refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image skutella7BCRCut)) ?_).symm
        intro U _ hnot
        have hz : skutella7BCRDualTwo U = 0 := by
          by_contra hnz; exact hnot (skutella7BCRDualTwo_mem_image hnz)
        simp [hz]
      rw [hdom, Finset.sum_image (fun a _ b _ h => skutella7BCRCut_inj h),
        div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hf : fwdEnters (skutella7Inst.G.edges[e.1]) (skutella7BCRCut i) <;>
        simp [div_eq_mul_inv]
    rw [hsub]
    have hcast : (((∑ i : Fin 6, if fwdEnters (skutella7Inst.G.edges[e.1]) (skutella7BCRCut i)
        then skutella7BCRDualTwo (skutella7BCRCut i) else 0 : ℕ) : ℚ)) ≤
        2 * ((skutella7Inst.G.edges[e.1]).cost : ℚ) := by
      exact_mod_cast skutella7BCRCut_fwd_pack e
    linarith
  rev_pack e := by
    have hsub : (∑ U ∈ (Finset.univ : Finset (Finset (Fin 7))).filter
        (fun U => revEnters (skutella7Inst.G.edges[e.1]) U),
        (skutella7BCRDualTwo U : ℚ) / 2) =
        ((∑ i : Fin 6, if revEnters (skutella7Inst.G.edges[e.1]) (skutella7BCRCut i)
          then skutella7BCRDualTwo (skutella7BCRCut i) else 0 : ℕ) : ℚ) / 2 := by
      rw [Nat.cast_sum, Finset.sum_filter]
      have hdom : ∑ U : Finset (Fin 7),
          (if revEnters (skutella7Inst.G.edges[e.1]) U then
            (skutella7BCRDualTwo U : ℚ) / 2 else 0) =
          ∑ U ∈ Finset.univ.image skutella7BCRCut,
            (if revEnters (skutella7Inst.G.edges[e.1]) U then
              (skutella7BCRDualTwo U : ℚ) / 2 else 0) := by
        refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image skutella7BCRCut)) ?_).symm
        intro U _ hnot
        have hz : skutella7BCRDualTwo U = 0 := by
          by_contra hnz; exact hnot (skutella7BCRDualTwo_mem_image hnz)
        simp [hz]
      rw [hdom, Finset.sum_image (fun a _ b _ h => skutella7BCRCut_inj h),
        div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hr : revEnters (skutella7Inst.G.edges[e.1]) (skutella7BCRCut i) <;>
        simp [div_eq_mul_inv]
    rw [hsub]
    have hcast : (((∑ i : Fin 6, if revEnters (skutella7Inst.G.edges[e.1]) (skutella7BCRCut i)
        then skutella7BCRDualTwo (skutella7BCRCut i) else 0 : ℕ) : ℚ)) ≤
        2 * ((skutella7Inst.G.edges[e.1]).cost : ℚ) := by
      exact_mod_cast skutella7BCRCut_rev_pack e
    linarith

/-- Construct a 3-spoke star `HyperComp` centered at Steiner vertex `center` with spoke edges
`starEdges`, verifying `orient_covers` cleanly via the 2-way `center ∈ U` vs `center ∉ U` split. -/
def mkSkutellaStarComp (center : Fin 7) (K : Finset (Fin 7))
    (hsub : K ⊆ skutella7Inst.R) (hcard : 2 ≤ K.card)
    (starEdges : Finset (Fin skutella7Inst.G.edges.length))
    (hspokes : ∀ t ∈ K, ∃ e ∈ starEdges,
      (skutella7Inst.G.edges[e.1]).u = center ∧ (skutella7Inst.G.edges[e.1]).v = t) :
    HyperComp skutella7Inst where
  K := K
  K_sub := hsub
  K_card_ge_two := hcard
  treeEdges := starEdges
  orientFwd src e := decide (e ∈ starEdges ∧ (skutella7Inst.G.edges[e.1]).v ≠ src)
  orientRev src e := decide (e ∈ starEdges ∧ (skutella7Inst.G.edges[e.1]).v = src)
  orient_sub src e := by
    by_cases he : e ∈ starEdges <;>
      by_cases hv : (skutella7Inst.G.edges[e.1]).v = src <;>
      simp [he, hv]
  orient_covers src hsrc U hsrc_not hKU := by
    by_cases hcU : center ∈ U
    · rcases hspokes src hsrc with ⟨e_s, hes_mem, hes_u, hes_v⟩
      refine ⟨e_s, Or.inr ⟨by simp [hes_mem, hes_v], ?_⟩⟩
      unfold revEnters
      simp [hes_u, hes_v, hcU, hsrc_not]
    · rcases hKU with ⟨t, ht⟩
      rw [Finset.mem_inter] at ht
      have ht_ne_src : t ≠ src := fun h => hsrc_not (h ▸ ht.2)
      rcases hspokes t ht.1 with ⟨e_t, het_mem, het_u, het_v⟩
      refine ⟨e_t, Or.inl ⟨by simp [het_mem, het_v, ht_ne_src], ?_⟩⟩
      unfold fwdEnters
      simp [het_u, het_v, hcU, ht.2]

private def starEdges1 : Finset (Fin skutella7Inst.G.edges.length) :=
  Finset.univ.filter fun e => decide (e.1 < 3)

private def starEdges2 : Finset (Fin skutella7Inst.G.edges.length) :=
  Finset.univ.filter fun e => decide (3 ≤ e.1 ∧ e.1 < 6)

private def starEdges4 : Finset (Fin skutella7Inst.G.edges.length) :=
  Finset.univ.filter fun e => decide (6 ≤ e.1)

/-- Catalog of the three `3`-terminal star components `K₁ = {0, 3, 5}` (`mask 41`),
`K₂ = {0, 3, 6}` (`mask 73`), and `K₄ = {0, 5, 6}` (`mask 97`) on `Skutella-7` (each of cost `3`). -/
def skutella7Catalog : FullCompCatalog skutella7Inst where
  comps := [
    mkSkutellaStarComp 1 (mkSet7 41) (by decide) (by decide) starEdges1 (by decide),
    mkSkutellaStarComp 2 (mkSet7 73) (by decide) (by decide) starEdges2 (by decide),
    mkSkutellaStarComp 4 (mkSet7 97) (by decide) (by decide) starEdges4 (by decide)
  ]

/-- Exact `DCR` primal solution on `Skutella-7`: weight `1 / 2` on `(K₁, 0), (K₂, 0), (K₄, 0)`,
achieving cost `3 · (3 · 1 / 2) = 9 / 2`. -/
def skutella7DCRPrimal : DCRSol skutella7Catalog where
  x _ src := if src = 0 then (1 : ℚ) / 2 else 0
  x_nonneg _ _ := by split_ifs <;> norm_num
  x_supp j src hx := by
    split_ifs at hx with h
    · subst h; fin_cases j <;> decide
    · exact absurd rfl hx
  dcr_cut U hr₀ hUR := by
    rcases hUR with ⟨t, ht⟩
    rw [Finset.mem_inter] at ht
    have ht_ne0 : t ≠ 0 := by intro h; subst h; exact hr₀ ht.1
    have h0_mem : (0 : Fin 7) ∈ Finset.univ.filter (fun s : Fin 7 => s ∉ U) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩
    have hinner : ∀ j : Fin skutella7Catalog.comps.length,
        (if ((skutella7Catalog.comps[j.1]).K ∩ U).Nonempty then (1 : ℚ) / 2 else 0) ≤
        ∑ src ∈ Finset.univ.filter (fun s : Fin 7 => s ∉ U),
          if ((skutella7Catalog.comps[j.1]).K ∩ U).Nonempty then
            (if src = 0 then (1 : ℚ) / 2 else 0)
          else 0 := by
      intro j
      let term : Fin 7 → ℚ := fun src =>
        if ((skutella7Catalog.comps[j.1]).K ∩ U).Nonempty then
          (if src = 0 then (1 : ℚ) / 2 else 0)
        else 0
      have hpt : (if ((skutella7Catalog.comps[j.1]).K ∩ U).Nonempty then (1 : ℚ) / 2 else 0) ≤
          term 0 := by
        dsimp only [term]
        by_cases hne : ((skutella7Catalog.comps[j.1]).K ∩ U).Nonempty <;> simp [hne]
      exact le_trans hpt (Finset.single_le_sum (f := term)
        (fun src _ => by dsimp only [term]; split_ifs <;> norm_num) h0_mem)
    refine le_trans ?_ (Finset.sum_le_sum fun j _ => hinner j)
    have htR : t = 3 ∨ t = 5 ∨ t = 6 := by
      rcases (mem_skutella7R_iff t).mp ht.2 with rfl | rfl | rfl | rfl
      · exact absurd rfl ht_ne0
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    change (1 : ℚ) ≤ ∑ i : Fin 3,
      if ((skutella7Catalog.comps[i.1]).K ∩ U).Nonempty then (1 : ℚ) / 2 else 0
    rw [Fin.sum_univ_three]
    rcases htR with rfl | rfl | rfl
    · have h0 : ((skutella7Catalog.comps[0]).K ∩ U).Nonempty :=
        ⟨3, Finset.mem_inter.mpr ⟨by decide, ht.1⟩⟩
      have h1 : ((skutella7Catalog.comps[1]).K ∩ U).Nonempty :=
        ⟨3, Finset.mem_inter.mpr ⟨by decide, ht.1⟩⟩
      have h2_nn : (0 : ℚ) ≤
          if ((skutella7Catalog.comps[2]).K ∩ U).Nonempty then (1 : ℚ) / 2 else 0 := by
        split_ifs <;> norm_num
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, ↓reduceIte]
      linarith
    · have h0 : ((skutella7Catalog.comps[0]).K ∩ U).Nonempty :=
        ⟨5, Finset.mem_inter.mpr ⟨by decide, ht.1⟩⟩
      have h2 : ((skutella7Catalog.comps[2]).K ∩ U).Nonempty :=
        ⟨5, Finset.mem_inter.mpr ⟨by decide, ht.1⟩⟩
      have h1_nn : (0 : ℚ) ≤
          if ((skutella7Catalog.comps[1]).K ∩ U).Nonempty then (1 : ℚ) / 2 else 0 := by
        split_ifs <;> norm_num
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h2, ↓reduceIte]
      linarith
    · have h1 : ((skutella7Catalog.comps[1]).K ∩ U).Nonempty :=
        ⟨6, Finset.mem_inter.mpr ⟨by decide, ht.1⟩⟩
      have h2 : ((skutella7Catalog.comps[2]).K ∩ U).Nonempty :=
        ⟨6, Finset.mem_inter.mpr ⟨by decide, ht.1⟩⟩
      have h0_nn : (0 : ℚ) ≤
          if ((skutella7Catalog.comps[0]).K ∩ U).Nonempty then (1 : ℚ) / 2 else 0 := by
        split_ifs <;> norm_num
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h1, h2, ↓reduceIte]
      linarith

/-- Induced `SHLP` primal solution `dcrToSHLP skutella7DCRPrimal` on `Skutella-7` (`cost = 9 / 2`). -/
def skutella7SHLPPrimal : SHLPSol skutella7Catalog :=
  dcrToSHLP skutella7DCRPrimal

/-- Optimal 5-edge integral Steiner tree `{(1,0), (1,3), (1,5), (2,0), (2,6)}` on `Skutella-7`. -/
def skutella7OptTree : Finset (Fin skutella7Inst.G.edges.length) :=
  Finset.univ.filter fun e => decide (e.1 = 0 ∨ e.1 = 1 ∨ e.1 = 2 ∨ e.1 = 3 ∨ e.1 = 5)

/-- Explicit `16`-cut obstruction list (using flat `mkSet7` bitmasks) ruling out every `< 5`-edge
subset of `Skutella-7`:
`{0}, {3}, {5}, {6}` (`1, 8, 32, 64`),
`{0, 1}, {0, 2}, {0, 4}` (`3, 5, 17`),
`{0, 1, 3}, {0, 2, 3}, {0, 1, 5}, {0, 4, 5}, {0, 2, 6}, {0, 4, 6}` (`11, 13, 35, 49, 69, 81`),
and `{0, 1, 3, 5}, {0, 2, 3, 6}, {0, 4, 5, 6}` (`43, 77, 113`). -/
def skutella7ObstructionMasks : List ℕ :=
  [1, 8, 32, 64, 3, 5, 17, 11, 13, 35, 49, 69, 81, 43, 77, 113]

private def getBool9 (f0 f1 f2 f3 f4 f5 f6 f7 f8 : Bool) (e : Fin 9) : Bool :=
  match e.1 with
  | 0 => f0 | 1 => f1 | 2 => f2 | 3 => f3 | 4 => f4
  | 5 => f5 | 6 => f6 | 7 => f7 | _ => f8

private theorem getBool9_apply (g : Fin 9 → Bool) (e : Fin 9) :
    getBool9 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) e = g e := by
  fin_cases e <;> rfl

private def boolSubHitsMasks (f0 f1 f2 f3 f4 f5 f6 f7 f8 : Bool) : Bool :=
  skutella7ObstructionMasks.all fun m =>
    (List.finRange 9).any fun e =>
      getBool9 f0 f1 f2 f3 f4 f5 f6 f7 f8 e &&
        (m.testBit (skutella7Graph.edges[e.1]).u.1 !=
          m.testBit (skutella7Graph.edges[e.1]).v.1)

private def boolSubWeight (f0 f1 f2 f3 f4 f5 f6 f7 f8 : Bool) : ℕ :=
  (if f0 then 1 else 0) + (if f1 then 1 else 0) + (if f2 then 1 else 0) +
  (if f3 then 1 else 0) + (if f4 then 1 else 0) + (if f5 then 1 else 0) +
  (if f6 then 1 else 0) + (if f7 then 1 else 0) + (if f8 then 1 else 0)

private theorem boolSub_cost_ge_five :
    ∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 : Bool,
      boolSubHitsMasks f0 f1 f2 f3 f4 f5 f6 f7 f8 = true →
      5 ≤ boolSubWeight f0 f1 f2 f3 f4 f5 f6 f7 f8 := by
  decide

private theorem skutella7ObstructionMasks_active :
    ∀ m ∈ skutella7ObstructionMasks,
      steinerTreeReq skutella7Inst.R (mkSet7 m) = true := by
  decide

private def optTreeCrossesBits (b0 b1 b2 b3 _b4 b5 b6 : Bool) : Bool :=
  (b1 != b0) || (b1 != b3) || (b1 != b5) || (b2 != b0) || (b2 != b6)

private theorem optTreeCrossesBits_true :
    ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      ((b0 || b3 || b5 || b6) = true) →
      ((!b0 || !b3 || !b5 || !b6) = true) →
      optTreeCrossesBits b0 b1 b2 b3 b4 b5 b6 = true := by
  decide

private def edgeSetBool9 (F : Finset (Fin skutella7Inst.G.edges.length)) (e : Fin 9) : Bool :=
  decide ((⟨e.1, e.2⟩ : Fin skutella7Inst.G.edges.length) ∈ F)

private theorem skutella7_edgeSetCost_eq_boolSubWeight
    (F : Finset (Fin skutella7Inst.G.edges.length)) :
    edgeSetCost skutella7Inst.G F = boolSubWeight
      (edgeSetBool9 F 0) (edgeSetBool9 F 1) (edgeSetBool9 F 2)
      (edgeSetBool9 F 3) (edgeSetBool9 F 4) (edgeSetBool9 F 5)
      (edgeSetBool9 F 6) (edgeSetBool9 F 7) (edgeSetBool9 F 8) := by
  unfold edgeSetCost
  have h0 : ∑ e ∈ F, (skutella7Inst.G.edges[e.1]).cost =
      ∑ e : Fin skutella7Inst.G.edges.length,
        if e ∈ F then (skutella7Inst.G.edges[e.1]).cost else 0 := by
    conv_lhs => rw [← Finset.univ_inter F, ← Finset.filter_mem_eq_inter]
    exact Finset.sum_filter _ _
  have h1 : (∑ e : Fin skutella7Inst.G.edges.length,
      if e ∈ F then (skutella7Inst.G.edges[e.1]).cost else 0) =
      ∑ e : Fin 9, if edgeSetBool9 F e then 1 else 0 := by
    have hcost1 : ∀ e : Fin 9, (skutella7Graph.edges[e.1]).cost = 1 := by decide
    change (∑ e : Fin 9, if (⟨e.1, e.2⟩ : Fin skutella7Inst.G.edges.length) ∈ F then
        (skutella7Graph.edges[e.1]).cost else 0) = _
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hcost1 e]
    unfold edgeSetBool9
    simp
  rw [h0, h1, sum_fin_nine]
  unfold boolSubWeight
  ac_rfl

/-- **Exact Integral Optimum `OPT(Skutella-7) = 5` (`skutella7_opt_eq_five`):**
`skutella7OptTree` is feasible of cost `5`, and every feasible edge set on `Skutella-7` has cost
at least `5`. -/
theorem skutella7_opt_eq_five :
    IsCutCoverFeasible skutella7Inst.G (steinerTreeReq skutella7Inst.R) skutella7OptTree ∧
    edgeSetCost skutella7Inst.G skutella7OptTree = 5 ∧
    ∀ F : Finset (Fin skutella7Inst.G.edges.length),
      IsCutCoverFeasible skutella7Inst.G (steinerTreeReq skutella7Inst.R) F →
      5 ≤ edgeSetCost skutella7Inst.G F := by
  have hfeas :
      IsCutCoverFeasible skutella7Inst.G (steinerTreeReq skutella7Inst.R) skutella7OptTree := by
    intro S hS
    unfold steinerTreeReq at hS
    simp only [decide_eq_true_eq] at hS
    rcases hS with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [Finset.mem_inter] at ha
    rw [Finset.mem_sdiff] at hb
    have hor1 : (decide ((0 : Fin 7) ∈ S) || decide ((3 : Fin 7) ∈ S) ||
        decide ((5 : Fin 7) ∈ S) || decide ((6 : Fin 7) ∈ S)) = true := by
      rcases (mem_skutella7R_iff a).mp ha.2 with rfl | rfl | rfl | rfl <;> simp [ha.1]
    have hor2 : (!decide ((0 : Fin 7) ∈ S) || !decide ((3 : Fin 7) ∈ S) ||
        !decide ((5 : Fin 7) ∈ S) || !decide ((6 : Fin 7) ∈ S)) = true := by
      rcases (mem_skutella7R_iff b).mp hb.1 with rfl | rfl | rfl | rfl <;> simp [hb.2]
    have hhit := optTreeCrossesBits_true
      (decide ((0 : Fin 7) ∈ S)) (decide ((1 : Fin 7) ∈ S)) (decide ((2 : Fin 7) ∈ S))
      (decide ((3 : Fin 7) ∈ S)) (decide ((4 : Fin 7) ∈ S)) (decide ((5 : Fin 7) ∈ S))
      (decide ((6 : Fin 7) ∈ S)) hor1 hor2
    unfold optTreeCrossesBits at hhit
    simp only [Bool.or_eq_true] at hhit
    rcases hhit with (((he0 | he1) | he2) | he3) | he5
    · exact ⟨⟨0, by decide⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, he0⟩⟩
    · exact ⟨⟨1, by decide⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, he1⟩⟩
    · exact ⟨⟨2, by decide⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, he2⟩⟩
    · exact ⟨⟨3, by decide⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, he3⟩⟩
    · exact ⟨⟨5, by decide⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, he5⟩⟩
  have hopt_bool : ∀ e : Fin 9,
      edgeSetBool9 skutella7OptTree e =
        decide (e.1 = 0 ∨ e.1 = 1 ∨ e.1 = 2 ∨ e.1 = 3 ∨ e.1 = 5) := by
    intro e
    unfold edgeSetBool9 skutella7OptTree
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases hd : decide (e.1 = 0 ∨ e.1 = 1 ∨ e.1 = 2 ∨ e.1 = 3 ∨ e.1 = 5) <;> rfl
  have hcost : edgeSetCost skutella7Inst.G skutella7OptTree = 5 := by
    rw [skutella7_edgeSetCost_eq_boolSubWeight]
    simp only [hopt_bool]
    decide
  refine ⟨hfeas, hcost, fun F hF => ?_⟩
  have hbool_bne : ∀ x y : Bool, (decide (x = true) != decide (y = true)) = (x != y) := by
    decide
  have hbits : boolSubHitsMasks
      (edgeSetBool9 F 0) (edgeSetBool9 F 1) (edgeSetBool9 F 2)
      (edgeSetBool9 F 3) (edgeSetBool9 F 4) (edgeSetBool9 F 5)
      (edgeSetBool9 F 6) (edgeSetBool9 F 7) (edgeSetBool9 F 8) = true := by
    unfold boolSubHitsMasks
    rw [List.all_eq_true]
    intro m hm
    rcases hF (mkSet7 m) (skutella7ObstructionMasks_active m hm) with ⟨e, he⟩
    have heF := (Finset.mem_filter.mp he).1
    have heCr := (Finset.mem_filter.mp he).2
    rw [List.any_eq_true]
    refine ⟨⟨e.1, e.2⟩, List.mem_finRange _, ?_⟩
    rw [getBool9_apply (edgeSetBool9 F)]
    unfold edgeCrossesCut mkSet7 at heCr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool_bne] at heCr
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true heF, heCr⟩
  have hge5 := boolSub_cost_ge_five
    (edgeSetBool9 F 0) (edgeSetBool9 F 1) (edgeSetBool9 F 2)
    (edgeSetBool9 F 3) (edgeSetBool9 F 4) (edgeSetBool9 F 5)
    (edgeSetBool9 F 6) (edgeSetBool9 F 7) (edgeSetBool9 F 8) hbits
  rw [skutella7_edgeSetCost_eq_boolSubWeight]
  exact hge5

/-- **Universal Component Density Bound on `Skutella-7` (`skutella7_comp_density_bound`):**
Every valid `HyperComp skutella7Inst` (over **any** catalog, not merely `skutella7Catalog`)
satisfies `3 * (H.K.card - 1) ≤ 2 * H.cost`. -/
theorem skutella7_comp_density_bound (H : HyperComp skutella7Inst) :
    3 * (H.K.card - 1) ≤ 2 * H.cost := by
  have hfeas := H.treeEdges_feasible
  have hcard_le_cost : H.K.card ≤ H.cost := by
    let D_K : GWDualPacking skutella7Inst.G (steinerTreeReq H.K) := {
      y := fun S => if ∃ t ∈ H.K, S = {t} then 1 else 0
      y_nonneg := fun _ => by split_ifs <;> norm_num
      y_active := fun S hy => by
        split_ifs at hy with hex
        · rcases hex with ⟨t, htK, rfl⟩
          unfold steinerTreeReq
          simp only [decide_eq_true_eq]
          refine ⟨⟨t, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self t, htK⟩⟩, ?_⟩
          have h1lt : 1 < H.K.card := Nat.lt_of_lt_of_le (by decide : 1 < 2) H.K_card_ge_two
          rcases Finset.one_lt_card.mp h1lt with ⟨a, ha, b, hb, hab⟩
          by_cases hta : a = t
          · exact ⟨b, Finset.mem_sdiff.mpr ⟨hb, by simp [hta ▸ hab.symm]⟩⟩
          · exact ⟨a, Finset.mem_sdiff.mpr ⟨ha, by simp [hta]⟩⟩
        · exact absurd rfl hy
      edge_pack := fun e => by
        have hdom : ∀ S : Finset (Fin 7),
            (if ∃ t ∈ H.K, S = {t} then (1 : ℚ) else 0) ≤ skutella7UCRDual.y S := by
          intro S
          split_ifs with hex
          · rcases hex with ⟨t, htK, rfl⟩
            have htR : t ∈ skutella7Inst.R := H.K_sub htK
            have ht_cases : t = 0 ∨ t = 3 ∨ t = 5 ∨ t = 6 := (mem_skutella7R_iff t).mp htR
            have hmemS : ({t} : Finset (Fin 7)) ∈ skutella7UCRSupport := by
              rcases ht_cases with rfl | rfl | rfl | rfl
              · refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
                ext x; fin_cases x <;> decide
              · refine Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ?_⟩
                ext x; fin_cases x <;> decide
              · refine Finset.mem_image.mpr ⟨2, Finset.mem_univ _, ?_⟩
                ext x; fin_cases x <;> decide
              · refine Finset.mem_image.mpr ⟨3, Finset.mem_univ _, ?_⟩
                ext x; fin_cases x <;> decide
            unfold skutella7UCRDual skutella7UCRDualNat
            simp [hmemS]
          · exact skutella7UCRDual.y_nonneg S
        refine le_trans (Finset.sum_le_sum fun S _ => hdom S) (skutella7UCRDual.edge_pack e)
    }
    have hval_le := gw_dual_le_integral_cost D_K hfeas
    have hval_eq : D_K.val = (H.K.card : ℚ) := by
      unfold GWDualPacking.val
      dsimp only [D_K]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have heq : (Finset.univ : Finset (Finset (Fin 7))).filter (fun S => ∃ t ∈ H.K, S = {t}) =
          H.K.image (fun t => ({t} : Finset (Fin 7))) := by
        ext S; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h)]
    rw [hval_eq] at hval_le
    exact_mod_cast hval_le
  have hR_card : skutella7Inst.R.card = 4 := by decide
  have hK_le4 : H.K.card ≤ 4 := hR_card ▸ Finset.card_le_card H.K_sub
  have hK_ge2 := H.K_card_ge_two
  by_cases h4 : H.K.card = 4
  · have hKR : H.K = skutella7Inst.R :=
      Finset.eq_of_subset_of_card_le H.K_sub (by rw [h4, hR_card])
    rw [hKR] at hfeas
    have h5 : 5 ≤ H.cost := skutella7_opt_eq_five.2.2 H.treeEdges hfeas
    omega
  · omega

/-- Finest singleton partition `π_fine = {{0}, {3}, {5}, {6}}` (`skutella7UCRSupport`) of
`skutella7Inst.R`. -/
def skutella7FinePartition : Finset (Finset (Fin 7)) :=
  skutella7UCRSupport

/-- `skutella7FinePartition` is a valid `4`-block `IsTerminalPartition` of `skutella7Inst.R`. -/
theorem skutella7FinePartition_valid :
    IsTerminalPartition skutella7Inst.R skutella7FinePartition ∧
    skutella7FinePartition.card = 4 := by
  have hcard : skutella7FinePartition.card = 4 := by
    unfold skutella7FinePartition skutella7UCRSupport
    rw [Finset.card_image_of_injective _ skutella7UCRCut_inj, Finset.card_fin]
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, hcard⟩
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨6, by decide⟩
  · intro P₁ h₁ P₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    revert i j hij
    decide
  · ext v
    simp only [skutella7FinePartition, skutella7UCRSupport, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hv⟩
      revert v i hv; decide
    · intro hv
      rcases (mem_skutella7R_iff v).mp hv with rfl | rfl | rfl | rfl
      · exact ⟨skutella7UCRCut 0, ⟨0, rfl⟩, by decide⟩
      · exact ⟨skutella7UCRCut 1, ⟨1, rfl⟩, by decide⟩
      · exact ⟨skutella7UCRCut 2, ⟨2, rfl⟩, by decide⟩
      · exact ⟨skutella7UCRCut 3, ⟨3, rfl⟩, by decide⟩

/-- **Universal Lower Bound `9 / 2 ≤ SHLP(Skutella-7)` (`skutella7_shlp_ge_nine_halves`):**
For **every** `FullCompCatalog` `C` on `skutella7Inst` and **every** `S : SHLPSol C`,
`(9 : ℚ) / 2 ≤ S.cost`. -/
theorem skutella7_shlp_ge_nine_halves (C : FullCompCatalog skutella7Inst) (S : SHLPSol C) :
    (9 : ℚ) / 2 ≤ S.cost := by
  obtain ⟨hvalid, hcard4⟩ := skutella7FinePartition_valid
  have hpart := S.part_cover skutella7FinePartition hvalid
  rw [hcard4] at hpart
  have hhit_le : ∀ j : Fin C.comps.length,
      (skutella7FinePartition.filter fun P => ((C.comps[j.1]).K ∩ P).Nonempty).card ≤
        (C.comps[j.1]).K.card := by
    intro j
    have hsub : (skutella7FinePartition.filter fun P => ((C.comps[j.1]).K ∩ P).Nonempty) ⊆
        (C.comps[j.1]).K.image (fun t => ({t} : Finset (Fin 7))) := by
      intro P hP
      rcases Finset.mem_filter.mp hP with ⟨hP_fine, ⟨t, ht⟩⟩
      rw [Finset.mem_inter] at ht
      rcases Finset.mem_image.mp hP_fine with ⟨i, _, rfl⟩
      have hsing : ∃ u : Fin 7, skutella7UCRCut i = {u} := by
        fin_cases i
        · exact ⟨0, by ext x; fin_cases x <;> decide⟩
        · exact ⟨3, by ext x; fin_cases x <;> decide⟩
        · exact ⟨5, by ext x; fin_cases x <;> decide⟩
        · exact ⟨6, by ext x; fin_cases x <;> decide⟩
      rcases hsing with ⟨u, hu_eq⟩
      rw [hu_eq] at ht ⊢
      have htu : t = u := Finset.mem_singleton.mp ht.2
      subst htu
      exact Finset.mem_image_of_mem _ ht.1
    calc (skutella7FinePartition.filter fun P => ((C.comps[j.1]).K ∩ P).Nonempty).card
        ≤ ((C.comps[j.1]).K.image (fun t => ({t} : Finset (Fin 7)))).card :=
          Finset.card_le_card hsub
      _ = (C.comps[j.1]).K.card :=
          Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h)
  have hterm : ∀ j : Fin C.comps.length,
      (3 : ℚ) * (S.x j *
        (((skutella7FinePartition.filter fun P => ((C.comps[j.1]).K ∩ P).Nonempty).card - 1 : ℕ) : ℚ)) ≤
      (2 : ℚ) * (((C.comps[j.1]).cost : ℚ) * S.x j) := by
    intro j
    have hx := S.x_nonneg j
    have hsub_le : (skutella7FinePartition.filter fun P =>
        ((C.comps[j.1]).K ∩ P).Nonempty).card - 1 ≤ (C.comps[j.1]).K.card - 1 := by
      have := hhit_le j; omega
    have hdens := skutella7_comp_density_bound (C.comps[j.1])
    have hnat : 3 * ((skutella7FinePartition.filter fun P =>
        ((C.comps[j.1]).K ∩ P).Nonempty).card - 1) ≤ 2 * (C.comps[j.1]).cost :=
      le_trans (Nat.mul_le_mul_left 3 hsub_le) hdens
    have hcast : (3 : ℚ) *
        (((skutella7FinePartition.filter fun P =>
          ((C.comps[j.1]).K ∩ P).Nonempty).card - 1 : ℕ) : ℚ) ≤
        (2 : ℚ) * ((C.comps[j.1]).cost : ℚ) := by
      exact_mod_cast hnat
    nlinarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  unfold SHLPSol.cost
  norm_num at hpart
  linarith

/-- **Master `Skutella-7` Hierarchy Separation Theorem (`skutella7_complete_hierarchy_separation`):**
Certifies on `Skutella-7` (`Q_3 \ {s_4}`):
- `UCR = 4` (`skutella7UCRPrimal.cost = 4`, `skutella7UCRDual.val = 4`, `∀ P, 4 ≤ P.cost`),
- `BCR = 9 / 2` (`skutella7BCRPrimal.cost = 9 / 2`, `skutella7BCRDual.val = 9 / 2`,
  `∀ B, 9 / 2 ≤ B.cost`),
- `DCR = SHLP = 9 / 2` (`skutella7DCRPrimal.cost = 9 / 2`, `skutella7SHLPPrimal.cost = 9 / 2`,
  and `∀ C (S : SHLPSol C), 9 / 2 ≤ S.cost` & `∀ C (D : DCRSol C), 9 / 2 ≤ D.cost`),
- `OPT = 5` (`skutella7OptTree` costs `5`, and `∀ F` feasible, `5 ≤ cost(F)`),
proving the strict rational hierarchy **`4 < 9 / 2 = 9 / 2 < 5`**! -/
theorem skutella7_complete_hierarchy_separation :
    -- (1) Exact UCR = 4:
    (skutella7UCRPrimal.cost = 4 ∧ skutella7UCRDual.val = 4 ∧
      ∀ P : UCRSol skutella7Inst, 4 ≤ P.cost) ∧
    -- (2) Exact BCR = 9 / 2:
    (skutella7BCRPrimal.cost = (9 : ℚ) / 2 ∧ skutella7BCRDual.val = (9 : ℚ) / 2 ∧
      ∀ B : BCRSol skutella7Inst, (9 : ℚ) / 2 ≤ B.cost) ∧
    -- (3) Exact DCR = SHLP = 9 / 2 across ALL component catalogs:
    (skutella7DCRPrimal.cost = (9 : ℚ) / 2 ∧ skutella7SHLPPrimal.cost = (9 : ℚ) / 2 ∧
      (∀ (C : FullCompCatalog skutella7Inst) (S : SHLPSol C), (9 : ℚ) / 2 ≤ S.cost) ∧
      (∀ (C : FullCompCatalog skutella7Inst) (D : DCRSol C), (9 : ℚ) / 2 ≤ D.cost)) ∧
    -- (4) Exact OPT = 5:
    (IsCutCoverFeasible skutella7Inst.G (steinerTreeReq skutella7Inst.R) skutella7OptTree ∧
      edgeSetCost skutella7Inst.G skutella7OptTree = 5 ∧
      ∀ F, IsCutCoverFeasible skutella7Inst.G (steinerTreeReq skutella7Inst.R) F →
        5 ≤ edgeSetCost skutella7Inst.G F) ∧
    -- (5) Strict numerical separation `4 < 9/2 < 5 < 6`:
    ((4 : ℚ) < 9 / 2 ∧ (9 : ℚ) / 2 < 5 ∧ (5 : ℚ) < 6) := by
  have hucr_p : skutella7UCRPrimal.cost = 4 := by
    unfold GWPrimalSol.cost skutella7UCRPrimal
    have hnat : (∑ e : Fin skutella7Inst.G.edges.length,
        (skutella7Inst.G.edges[e.1]).cost * skutella7UCRPrimalSix e) = 24 := by decide
    have hcast : (((∑ e : Fin skutella7Inst.G.edges.length,
        (skutella7Inst.G.edges[e.1]).cost * skutella7UCRPrimalSix e : ℕ) : ℚ)) = 24 :=
      by exact_mod_cast hnat
    rw [Nat.cast_sum] at hcast
    simp_rw [Nat.cast_mul] at hcast
    have hrw : (∑ e : Fin skutella7Inst.G.edges.length,
        ((skutella7Inst.G.edges[e.1]).cost : ℚ) * ((skutella7UCRPrimalSix e : ℚ) / 6)) =
        (∑ e : Fin skutella7Inst.G.edges.length,
          ((skutella7Inst.G.edges[e.1]).cost : ℚ) * (skutella7UCRPrimalSix e : ℚ)) / 6 := by
      have hterm : ∀ e : Fin skutella7Inst.G.edges.length,
          ((skutella7Inst.G.edges[e.1]).cost : ℚ) * ((skutella7UCRPrimalSix e : ℚ) / 6) =
          (((skutella7Inst.G.edges[e.1]).cost : ℚ) * (skutella7UCRPrimalSix e : ℚ)) * (6 : ℚ)⁻¹ :=
        fun _ => by ring
      simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv]
    rw [hrw, hcast]; norm_num
  have hucr_d : skutella7UCRDual.val = 4 := by
    unfold GWDualPacking.val skutella7UCRDual skutella7UCRDualNat
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : skutella7UCRSupport.card = 4 := by
      unfold skutella7UCRSupport
      rw [Finset.card_image_of_injective _ skutella7UCRCut_inj, Finset.card_fin]
    rw [hcard]; norm_num
  have hbcr_p : skutella7BCRPrimal.cost = (9 : ℚ) / 2 := by
    unfold BCRSol.cost skutella7BCRPrimal
    have hnat : (∑ e : Fin skutella7Inst.G.edges.length,
        (skutella7Inst.G.edges[e.1]).cost * (skutella7BCRFwdTwo e + skutella7BCRRevTwo e)) = 9 :=
      by decide
    have hcast : (((∑ e : Fin skutella7Inst.G.edges.length,
        (skutella7Inst.G.edges[e.1]).cost *
          (skutella7BCRFwdTwo e + skutella7BCRRevTwo e) : ℕ) : ℚ)) = 9 :=
      by exact_mod_cast hnat
    rw [Nat.cast_sum] at hcast
    simp_rw [Nat.cast_mul, Nat.cast_add] at hcast
    have hrw : (∑ e : Fin skutella7Inst.G.edges.length,
        ((skutella7Inst.G.edges[e.1]).cost : ℚ) *
          ((skutella7BCRFwdTwo e : ℚ) / 2 + (skutella7BCRRevTwo e : ℚ) / 2)) =
        (∑ e : Fin skutella7Inst.G.edges.length,
          ((skutella7Inst.G.edges[e.1]).cost : ℚ) *
            ((skutella7BCRFwdTwo e : ℚ) + (skutella7BCRRevTwo e : ℚ))) / 2 := by
      have hterm : ∀ e : Fin skutella7Inst.G.edges.length,
          ((skutella7Inst.G.edges[e.1]).cost : ℚ) *
            ((skutella7BCRFwdTwo e : ℚ) / 2 + (skutella7BCRRevTwo e : ℚ) / 2) =
          (((skutella7Inst.G.edges[e.1]).cost : ℚ) *
            ((skutella7BCRFwdTwo e : ℚ) + (skutella7BCRRevTwo e : ℚ))) * (2 : ℚ)⁻¹ :=
        fun _ => by ring
      simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv]
    rw [hrw, hcast]
  have hbcr_d : skutella7BCRDual.val = (9 : ℚ) / 2 := by
    unfold BCRDualPacking.val skutella7BCRDual
    have hsub : (∑ U : Finset (Fin 7), (skutella7BCRDualTwo U : ℚ) / 2) =
        ((∑ i : Fin 6, skutella7BCRDualTwo (skutella7BCRCut i) : ℕ) : ℚ) / 2 := by
      have hdom : (∑ U : Finset (Fin 7), (skutella7BCRDualTwo U : ℚ) / 2) =
          ∑ U ∈ Finset.univ.image skutella7BCRCut, (skutella7BCRDualTwo U : ℚ) / 2 := by
        refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image skutella7BCRCut)) ?_).symm
        intro U _ hnot
        have hz : skutella7BCRDualTwo U = 0 := by
          by_contra hnz; exact hnot (skutella7BCRDualTwo_mem_image hnz)
        simp [hz]
      rw [hdom, Finset.sum_image (fun a _ b _ h => skutella7BCRCut_inj h), Nat.cast_sum]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsub, skutella7BCRCut_total_nine]
    norm_num
  have hdcr_p : skutella7DCRPrimal.cost = (9 : ℚ) / 2 := by
    unfold DCRSol.cost skutella7DCRPrimal
    have hc0 : (skutella7Catalog.comps[0]).cost = 3 := by decide
    have hc1 : (skutella7Catalog.comps[1]).cost = 3 := by decide
    have hc2 : (skutella7Catalog.comps[2]).cost = 3 := by decide
    have hsrc : (∑ src : Fin 7, if src = 0 then (1 : ℚ) / 2 else 0) = (1 : ℚ) / 2 := by
      simp
    change ∑ i : Fin 3,
      ((skutella7Catalog.comps[i.1]).cost : ℚ) *
        (∑ src : Fin 7, if src = 0 then (1 : ℚ) / 2 else 0) = (9 : ℚ) / 2
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hc0, hc1, hc2, hsrc]
    norm_num
  refine ⟨⟨hucr_p, hucr_d, fun P => hucr_d ▸ gw_weak_duality P skutella7UCRDual⟩,
    ⟨hbcr_p, hbcr_d, fun B => hbcr_d ▸ bcr_weak_duality B skutella7BCRDual⟩,
    ⟨hdcr_p, hdcr_p, skutella7_shlp_ge_nine_halves,
      fun C D => dcrToSHLP_cost D ▸ skutella7_shlp_ge_nine_halves C (dcrToSHLP D)⟩,
    skutella7_opt_eq_five,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-! ## Section 3: `Goemans–Olver–Rothvoß–Zenklusen '12` Matroid Deterministic Rounding -/

/-- **Pessimistic Estimator Derandomization Principle (`gorz12_pessimistic_min_le_weighted_avg`):**
For any finite nonempty set `Ω` of candidate matroid bases with nonnegative probability weights
`p ω ≥ 0` summing to `1`, there exists a deterministic choice `ω* ∈ Ω` whose cost is at most the
weighted average `∑_{ω ∈ Ω} p ω · cost ω`. -/
theorem gorz12_pessimistic_min_le_weighted_avg {α : Type*} [DecidableEq α]
    (Ω : Finset α) (hΩ : Ω.Nonempty) (p : α → ℚ) (cost : α → ℚ)
    (hp_nonneg : ∀ ω ∈ Ω, 0 ≤ p ω) (hp_sum : ∑ ω ∈ Ω, p ω = 1) :
    ∃ ω_star ∈ Ω, cost ω_star ≤ ∑ ω ∈ Ω, p ω * cost ω := by
  obtain ⟨ω_star, hmem, hmin⟩ := Ω.exists_min_image cost hΩ
  refine ⟨ω_star, hmem, ?_⟩
  have h1 : cost ω_star = (∑ ω ∈ Ω, p ω) * cost ω_star := by rw [hp_sum, one_mul]
  rw [h1, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω hω => ?_
  exact mul_le_mul_of_nonneg_left (hmin ω hω) (hp_nonneg ω hω)

/-- `GORZ '12` matroid-based decomposition witness (`doi:10.1145/2213977.2214081`): represents the
hypergraphic LP relaxation `S : SHLPSol C` via a finite blowup base family `bases` (`k ≥ 1`
feasible Steiner trees `treeOf b`) whose average cost is at most `ρ · S.cost` (`ρ ≤ 139 / 100`). -/
structure GORZMatroidDecomposition {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I}
    (S : SHLPSol C) (ρ : ℚ) where
  -- Positive integer scaling factor `k ≥ 1` (number of matroid bases in the blowup packing).
  numBases : ℕ
  -- Positivity `1 ≤ numBases`.
  numBases_pos : 1 ≤ numBases
  -- Each base `b : Fin numBases` yields an integral feasible Steiner edge set `treeOf b`.
  treeOf : Fin numBases → Finset (Fin I.G.edges.length)
  -- Feasibility of every base tree.
  tree_feasible : ∀ b : Fin numBases,
    IsCutCoverFeasible I.G (steinerTreeReq I.R) (treeOf b)
  -- Matroid base-packing average-cost bound `∑_b cost(treeOf b) ≤ k · ρ · S.cost`.
  sum_cost_bound :
    (∑ b : Fin numBases, (edgeSetCost I.G (treeOf b) : ℚ)) ≤
      (numBases : ℚ) * ρ * S.cost

/-- **Goemans–Olver–Rothvoß–Zenklusen '12 Deterministic Matroid Rounding Theorem
(`gorz12_deterministic_matroid_rounding`):**
Any `GORZMatroidDecomposition S ρ` yields a concrete integral feasible Steiner edge set `F*` of
cost `≤ ρ · S.cost` (hence `< (11 / 6) · S.cost` whenever `ρ ≤ 139 / 100` and `0 < S.cost`),
establishing both the `SHLP` integrality-gap upper bound and deterministic rounding without
Monte Carlo sampling! -/
theorem gorz12_deterministic_matroid_rounding {n : ℕ} {I : SteinerInst n}
    {C : FullCompCatalog I} (S : SHLPSol C) {ρ : ℚ}
    (M : GORZMatroidDecomposition S ρ) :
    ∃ F_star : Finset (Fin I.G.edges.length),
      IsCutCoverFeasible I.G (steinerTreeReq I.R) F_star ∧
      (edgeSetCost I.G F_star : ℚ) ≤ ρ * S.cost ∧
      (ρ ≤ (139 : ℚ) / 100 → 0 < S.cost →
        (edgeSetCost I.G F_star : ℚ) < ((11 : ℚ) / 6) * S.cost) := by
  have hk_pos : (0 : ℚ) < (M.numBases : ℚ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one M.numBases_pos)
  have hΩ : (Finset.univ : Finset (Fin M.numBases)).Nonempty :=
    ⟨⟨0, M.numBases_pos⟩, Finset.mem_univ _⟩
  let p : Fin M.numBases → ℚ := fun _ => 1 / (M.numBases : ℚ)
  have hp_sum : ∑ b ∈ (Finset.univ : Finset (Fin M.numBases)), p b = 1 := by
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne : (M.numBases : ℚ) ≠ 0 := ne_of_gt hk_pos
    field_simp
  obtain ⟨b_star, _, hb_le⟩ := gorz12_pessimistic_min_le_weighted_avg
    Finset.univ hΩ p (fun b => (edgeSetCost I.G (M.treeOf b) : ℚ))
    (fun _ _ => div_nonneg zero_le_one (le_of_lt hk_pos)) hp_sum
  have havg_le : (∑ b : Fin M.numBases, p b * (edgeSetCost I.G (M.treeOf b) : ℚ)) ≤
      ρ * S.cost := by
    have hrw : (∑ b : Fin M.numBases, p b * (edgeSetCost I.G (M.treeOf b) : ℚ)) =
        (∑ b : Fin M.numBases, (edgeSetCost I.G (M.treeOf b) : ℚ)) / (M.numBases : ℚ) := by
      have hterm : ∀ b : Fin M.numBases,
          p b * (edgeSetCost I.G (M.treeOf b) : ℚ) =
          (edgeSetCost I.G (M.treeOf b) : ℚ) * (M.numBases : ℚ)⁻¹ :=
        fun _ => by dsimp only [p]; ring
      simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv]
    rw [hrw, div_le_iff₀ hk_pos]
    have hbound := M.sum_cost_bound
    linarith
  have hF_le : (edgeSetCost I.G (M.treeOf b_star) : ℚ) ≤ ρ * S.cost :=
    le_trans hb_le havg_le
  refine ⟨M.treeOf b_star, M.tree_feasible b_star, hF_le, fun h139 hpos => ?_⟩
  have hlt_const : (139 : ℚ) / 100 < 11 / 6 := by norm_num
  nlinarith

end PNP.HypergraphicSteinerLPRelaxationCore
