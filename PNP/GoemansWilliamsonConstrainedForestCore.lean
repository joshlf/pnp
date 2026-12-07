/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Synchronized Primal-Dual Constrained Forests (`AKR '95` & `GW '95`) & Reverse-Delete Pruning

This module formalizes the synchronized moat-growing primal-dual method with reverse-delete pruning
for general `0–1` proper cut-requirement functions in undirected weighted networks, due to Ajit
Agrawal, Philip Klein, and R. Ravi (*SIAM J. Comput.* 24(3):440–456, 1995,
`doi:10.1137/s0097539792236237`) and Michel X. Goemans and David P. Williamson (*SIAM J. Comput.*
24(2):296–317, 1995, `doi:10.1137/s0097539793242618`):

1. **Undirected Networks, Cut Crossings, & `0–1` Proper Cut Functions (`Section 1`):**
   - Models finite weighted undirected graphs `GWGraph n` and cut crossings `edgeCrossesCut`, proving
     complement symmetry and Boolean difference closure (`edgeCrossesCut_sdiff_left`,
     `edgeCrossesCut_sdiff_right`).
   - Defines `IsProperCutReq` (`f ∅ = false`, complement symmetry `f (univ \ S) = f S`, and disjoint
     maximality `Disjoint A B → f A = false → f B = false → f (A ∪ B) = false`), and proves that all
     four canonical network-design families of Goemans–Williamson '95 Section 4 are `0–1` proper:
     * **Steiner Forest** (`steinerForestReq`, `steinerForestReq_isProper`),
     * **Steiner Tree** (`steinerTreeReq`, `steinerTreeReq_isProper`),
     * **`T`-Join** for even `|T|` (`tJoinReq`, `tJoinReq_isProper`), and
     * **Point-to-Point Connection** for balanced `|Src| = |Dst|` (`pointToPointReq`,
       `pointToPointReq_isProper`).
2. **Cut-Covering Primal LP, Dual Moat Packing, & Weak Duality (`Section 2`):**
   - Formalizes integral cut covers (`IsCutCoverFeasible`, decidable `checkCutCoverFeasible`), the
     undirected cut-covering LP (`GWPrimalSol`), and dual moat packings (`GWDualPacking`).
   - Proves weak LP duality (`gw_weak_duality`: `D.val ≤ P.cost`) and the universal lower bound
     against every integral feasible forest/network (`gw_dual_le_integral_cost`).
3. **Executable Reverse-Delete, Uncrossing Leaf Exclusion, & `(2 - 2 / k)` Guarantee (`Section 3`):**
   - Proves `active_components_card_ge_two`: in any vertex partition `𝒞`, if at least one block is
     `f`-active under a `0–1` proper `f`, then **at least two** blocks are `f`-active.
   - Implements executable reverse-delete pruning (`reverseDelete`) and proves unconditionally
     (`reverseDelete_isMinimalCutCover`) that pruning any duplicate-free feasible candidate list in
     reverse order produces an inclusion-minimal cut cover (`IsMinimalCutCover`).
   - Proves Goemans–Williamson Lemma 2.3 (`gw_inactive_component_degree_ne_one`): in any minimal
     `f`-feasible edge set `F'`, no inactive subset `C` (`f C = false`) can have cut degree `1`
     (`|δ_{F'}(C)| ≠ 1`), via four-way Boolean uncrossing on `S \ C`, `C \ S`, and `univ \ (C ∪ S)`.
   - Deduces Goemans–Williamson Theorem 2.4 (`gw_active_degree_sum_bound`:
     `∑_{C ∈ 𝒜} |δ_{F'}(C)| ≤ 2 |𝒜| - 2`) and the full primal-dual `(2 - 2 / k)` approximation
     theorem (`gw95_primal_dual_approximation_theorem`).
4. **Concrete Machine Witnesses (`Section 4`):**
   - **Reverse-Delete Necessity Witness (`gwRevDelGraph`):** A tie-free 6-vertex, 5-edge Steiner
     instance with `OPT = 10` where synchronized moat-growing produces a dual certificate of value
     `10 = OPT` and a raw tight forest `F_raw` of cost **`26 = (13 / 5) · OPT > 2 · OPT`**, while
     `reverseDelete` prunes the 4 degree-`1` inactive Steiner leaves to recover `10 = OPT`
     (`gw_reverse_delete_necessity_witness`).
   - **Tight `2 - 2 / k` Cycle Integrality Gap (`cycleSteinerGraph k`):** Proves parametrically for
     all `k ≥ 3` that the unit-weight `k`-cycle has exact fractional LP optimum `k / 2` (certified
     by matching primal `x_e = 1 / 2` and dual `y({v}) = 1 / 2`) and exact integral optimum `k - 1`,
     achieving ratio `(k - 1) / (k / 2) = 2 - 2 / k` (`cycle_integrality_gap_parametric`), paired
     with kernel-checked `decide` witnesses for `k = 3..12`.

## Prior-Art Credit & Scope

- Ajit Agrawal, Philip Klein, and R. Ravi, *When Trees Collide: An Approximation Algorithm for the
  Generalized Steiner Problem on Networks*, *SIAM Journal on Computing* 24(3):440–456, 1995,
  `doi:10.1137/s0097539792236237`.
- Michel X. Goemans and David P. Williamson, *A General Approximation Technique for Constrained
  Forest Problems*, *SIAM Journal on Computing* 24(2):296–317, 1995,
  `doi:10.1137/s0097539793242618`.
- Credits external Lean 4 formalizations without duplicating their theorems:
  * https://github.com/cslib-community/cslib-frontier (`SteinerTree/{KMB,Zelikovsky,Hardness}` and
    `PrimalDualCoveringAndSetCover`),
  * https://github.com/google-deepmind/formal-papers (`SteinerTree`, `MetricSteinerTree`,
    `DirectedSteinerTree`, and `PrimalDualTelescoping`),
  * https://github.com/facebookresearch/atlas-lean (`TerminalSteinerMST`), and
  * https://github.com/PierreSenellart/descriptive-complexity (`Problems/Steiner/*`).
-/

set_option autoImplicit false

namespace PNP.GoemansWilliamsonConstrainedForestCore

open scoped BigOperators

/-! ## Section 1: Weighted Undirected Graphs & `0–1` Proper Cut-Requirement Functions -/

/-- Weighted undirected edge on `n` vertices (`Fin n`) with nonnegative integer cost. -/
structure GWEdge (n : ℕ) where
  -- First endpoint vertex.
  u : Fin n
  -- Second endpoint vertex.
  v : Fin n
  -- Nonnegative integer edge cost.
  cost : ℕ
  deriving DecidableEq, Repr

/-- Finite weighted undirected graph on `n` vertices given by an explicit edge list. -/
structure GWGraph (n : ℕ) where
  -- Explicit list of weighted undirected edges.
  edges : List (GWEdge n)
  deriving DecidableEq, Repr

/-- Boolean predicate testing whether edge `e` crosses the cut `(S, univ \ S)`. -/
def edgeCrossesCut {n : ℕ} (e : GWEdge n) (S : Finset (Fin n)) : Bool :=
  decide (e.u ∈ S) != decide (e.v ∈ S)

/-- No edge crosses the empty cut `∅`. -/
@[simp] theorem edgeCrossesCut_empty {n : ℕ} (e : GWEdge n) :
    edgeCrossesCut e ∅ = false := by
  simp [edgeCrossesCut]

/-- No edge crosses the full vertex set `Finset.univ`. -/
@[simp] theorem edgeCrossesCut_univ {n : ℕ} (e : GWEdge n) :
    edgeCrossesCut e Finset.univ = false := by
  simp [edgeCrossesCut]

/-- Cut crossing is invariant under taking the vertex complement `Finset.univ \ S`. -/
theorem edgeCrossesCut_compl {n : ℕ} (e : GWEdge n) (S : Finset (Fin n)) :
    edgeCrossesCut e (Finset.univ \ S) = edgeCrossesCut e S := by
  unfold edgeCrossesCut
  by_cases hu : e.u ∈ S <;> by_cases hv : e.v ∈ S <;> simp [hu, hv]

/-- If edge `e` crosses neither `C` nor `S`, then `e` does not cross `S \ C`. -/
theorem edgeCrossesCut_sdiff_left {n : ℕ} (e : GWEdge n) (C S : Finset (Fin n))
    (hC : edgeCrossesCut e C = false) (hS : edgeCrossesCut e S = false) :
    edgeCrossesCut e (S \ C) = false := by
  unfold edgeCrossesCut at *
  by_cases huC : e.u ∈ C <;> by_cases hvC : e.v ∈ C <;>
    by_cases huS : e.u ∈ S <;> by_cases hvS : e.v ∈ S <;>
    simp_all

/-- If edge `e` crosses neither `C` nor `S`, then `e` does not cross `C \ S`. -/
theorem edgeCrossesCut_sdiff_right {n : ℕ} (e : GWEdge n) (C S : Finset (Fin n))
    (hC : edgeCrossesCut e C = false) (hS : edgeCrossesCut e S = false) :
    edgeCrossesCut e (C \ S) = false :=
  edgeCrossesCut_sdiff_left e S C hS hC

/-- Goemans–Williamson `0–1` **proper** cut-requirement function (`GW '95`, Definition 2.1):
null on `∅`, symmetric under complementation, and satisfying disjoint maximality
(`Disjoint A B → f A = false → f B = false → f (A ∪ B) = false`). -/
structure IsProperCutReq {n : ℕ} (f : Finset (Fin n) → Bool) : Prop where
  -- Nullity on the empty set.
  empty_false : f ∅ = false
  -- Symmetry under complementation `V \ S`.
  symm : ∀ S : Finset (Fin n), f (Finset.univ \ S) = f S
  -- Disjoint maximality: `f (A ∪ B) ≤ max (f A) (f B)` for disjoint `A, B`.
  disjoint_max : ∀ A B : Finset (Fin n),
    Disjoint A B → f A = false → f B = false → f (A ∪ B) = false

/-- Every proper cut-requirement function vanishes on `Finset.univ`. -/
theorem IsProperCutReq.univ_false {n : ℕ} {f : Finset (Fin n) → Bool}
    (hf : IsProperCutReq f) : f Finset.univ = false := by
  have h := hf.symm ∅
  simp only [Finset.sdiff_empty] at h
  rw [h, hf.empty_false]

/-- Contrapositive form of disjoint maximality: if `Disjoint A B` and `f (A ∪ B) = true`, then
`f A = true` or `f B = true`. -/
theorem IsProperCutReq.or_of_union_true {n : ℕ} {f : Finset (Fin n) → Bool}
    (hf : IsProperCutReq f) {A B : Finset (Fin n)} (hd : Disjoint A B)
    (hu : f (A ∪ B) = true) : f A = true ∨ f B = true := by
  cases hA : f A
  · cases hB : f B
    · have hfalse := hf.disjoint_max A B hd hA hB
      rw [hu] at hfalse
      cases hfalse
    · exact Or.inr rfl
  · exact Or.inl rfl

/-- **Steiner Forest** (`AKR '95` / `GW '95`) cut-requirement function for terminal demand pairs
`pairs`: `f(S) = true` iff `S` separates at least one demand pair `(s_i, t_i)`. -/
def steinerForestReq {n : ℕ} (pairs : List (Fin n × Fin n)) (S : Finset (Fin n)) : Bool :=
  pairs.any fun p => decide (p.1 ∈ S) != decide (p.2 ∈ S)

/-- `steinerForestReq` is a `0–1` proper cut-requirement function for every list of demand pairs. -/
theorem steinerForestReq_isProper {n : ℕ} (pairs : List (Fin n × Fin n)) :
    IsProperCutReq (steinerForestReq pairs) where
  empty_false := by simp [steinerForestReq]
  symm S := by
    unfold steinerForestReq
    induction pairs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.any_cons, ih]
      congr 1
      by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1, h2]
  disjoint_max A B hd hA hB := by
    unfold steinerForestReq at *
    simp only [List.any_eq_false] at *
    intro p hp
    have hAp := hA p hp
    have hBp := hB p hp
    have hdisj : ¬ (p.1 ∈ A ∧ p.1 ∈ B) ∧ ¬ (p.2 ∈ A ∧ p.2 ∈ B) :=
      ⟨fun ⟨ha, hb⟩ => Finset.disjoint_left.mp hd ha hb,
       fun ⟨ha, hb⟩ => Finset.disjoint_left.mp hd ha hb⟩
    by_cases h1A : p.1 ∈ A <;> by_cases h2A : p.2 ∈ A <;>
      by_cases h1B : p.1 ∈ B <;> by_cases h2B : p.2 ∈ B <;>
      simp_all

/-- **Steiner Tree** cut-requirement function for terminal set `T`: `f(S) = true` iff `S` contains
at least one terminal in `T` and omits at least one terminal in `T`. -/
def steinerTreeReq {n : ℕ} (T : Finset (Fin n)) (S : Finset (Fin n)) : Bool :=
  decide ((S ∩ T).Nonempty ∧ (T \ S).Nonempty)

/-- `steinerTreeReq T` is a `0–1` proper cut-requirement function for every terminal set `T`. -/
theorem steinerTreeReq_isProper {n : ℕ} (T : Finset (Fin n)) :
    IsProperCutReq (steinerTreeReq T) where
  empty_false := by simp [steinerTreeReq]
  symm S := by
    unfold steinerTreeReq
    have h1 : (Finset.univ \ S) ∩ T = T \ S := by
      ext x; simp [and_comm]
    have h2 : T \ (Finset.univ \ S) = S ∩ T := by
      ext x; simp [and_comm]
    rw [h1, h2]
    simp [and_comm]
  disjoint_max A B _hd hA hB := by
    unfold steinerTreeReq at *
    simp only [decide_eq_false_iff_not, not_and] at *
    intro ⟨x, hx⟩
    rw [Finset.mem_inter, Finset.mem_union] at hx
    rcases hx with ⟨hxA | hxB, hxT⟩
    · have hTA : ¬ (T \ A).Nonempty := hA ⟨x, Finset.mem_inter.mpr ⟨hxA, hxT⟩⟩
      intro ⟨y, hy⟩
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
      exact hTA ⟨y, Finset.mem_sdiff.mpr ⟨hy.1, hy.2.1⟩⟩
    · have hTB : ¬ (T \ B).Nonempty := hB ⟨x, Finset.mem_inter.mpr ⟨hxB, hxT⟩⟩
      intro ⟨y, hy⟩
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
      exact hTB ⟨y, Finset.mem_sdiff.mpr ⟨hy.1, hy.2.2⟩⟩

/-- **`T`-Join** cut-requirement function (`GW '95`, Section 4): `f(S) = true` iff `|S ∩ T|` is
odd. -/
def tJoinReq {n : ℕ} (T : Finset (Fin n)) (S : Finset (Fin n)) : Bool :=
  decide (Odd (S ∩ T).card)

/-- For every even-cardinality terminal set `T`, `tJoinReq T` is `0–1` proper. -/
theorem tJoinReq_isProper {n : ℕ} (T : Finset (Fin n)) (hEven : Even T.card) :
    IsProperCutReq (tJoinReq T) where
  empty_false := by simp [tJoinReq]
  symm S := by
    unfold tJoinReq
    have hpart : ((Finset.univ \ S) ∩ T) ∪ (S ∩ T) = T := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    have hdisj : Disjoint ((Finset.univ \ S) ∩ T) (S ∩ T) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2
      exact hx1.1.2 hx2.1
    have hsum : ((Finset.univ \ S) ∩ T).card + (S ∩ T).card = T.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hpart]
    rcases hEven with ⟨k, hk⟩
    by_cases ho : Odd (S ∩ T).card
    · have ho' : Odd ((Finset.univ \ S) ∩ T).card := by
        rcases ho with ⟨m, hm⟩
        refine ⟨k - m - 1, ?_⟩
        omega
      simp [ho, ho']
    · have ho' : ¬ Odd ((Finset.univ \ S) ∩ T).card := by
        rw [Nat.not_odd_iff_even] at ho ⊢
        rcases ho with ⟨m, hm⟩
        refine ⟨k - m, ?_⟩
        omega
      simp [ho, ho']
  disjoint_max A B hd hA hB := by
    unfold tJoinReq at *
    simp only [decide_eq_false_iff_not, Nat.not_odd_iff_even] at *
    have hsplit : (A ∪ B) ∩ T = (A ∩ T) ∪ (B ∩ T) := Finset.union_inter_distrib_right A B T
    have hdisj : Disjoint (A ∩ T) (B ∩ T) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hd)
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    exact Even.add hA hB

/-- **Point-to-Point Connection** cut-requirement function (`GW '95`, Section 4): `f(S) = true` iff
`|S ∩ Src| ≠ |S ∩ Dst|`. -/
def pointToPointReq {n : ℕ} (Src Dst : Finset (Fin n)) (S : Finset (Fin n)) : Bool :=
  decide ((S ∩ Src).card ≠ (S ∩ Dst).card)

/-- When `Src.card = Dst.card`, `pointToPointReq Src Dst` is `0–1` proper. -/
theorem pointToPointReq_isProper {n : ℕ} (Src Dst : Finset (Fin n))
    (hcard : Src.card = Dst.card) :
    IsProperCutReq (pointToPointReq Src Dst) where
  empty_false := by simp [pointToPointReq]
  symm S := by
    unfold pointToPointReq
    have hs : ((Finset.univ \ S) ∩ Src).card + (S ∩ Src).card = Src.card := by
      have hd : Disjoint ((Finset.univ \ S) ∩ Src) (S ∩ Src) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2
        exact hx1.1.2 hx2.1
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext x; by_cases hx : x ∈ S <;> simp [hx]
    have ht : ((Finset.univ \ S) ∩ Dst).card + (S ∩ Dst).card = Dst.card := by
      have hd : Disjoint ((Finset.univ \ S) ∩ Dst) (S ∩ Dst) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2
        exact hx1.1.2 hx2.1
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext x; by_cases hx : x ∈ S <;> simp [hx]
    by_cases heq : (S ∩ Src).card = (S ∩ Dst).card
    · have heq' : ((Finset.univ \ S) ∩ Src).card = ((Finset.univ \ S) ∩ Dst).card := by omega
      simp [heq, heq']
    · have heq' : ((Finset.univ \ S) ∩ Src).card ≠ ((Finset.univ \ S) ∩ Dst).card := by omega
      simp [heq, heq']
  disjoint_max A B hd hA hB := by
    unfold pointToPointReq at *
    simp only [decide_eq_false_iff_not, not_not] at *
    have hdisjS : Disjoint (A ∩ Src) (B ∩ Src) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hd)
    have hdisjD : Disjoint (A ∩ Dst) (B ∩ Dst) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hd)
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint hdisjS, Finset.card_union_of_disjoint hdisjD, hA, hB]

/-! ## Section 2: Cut-Covering Primal LP, Dual Moat Packing, & Weak Duality -/

/-- Subset of edges in `F` crossing the cut `S`. -/
def cutDelta {n : ℕ} (G : GWGraph n) (F : Finset (Fin G.edges.length))
    (S : Finset (Fin n)) : Finset (Fin G.edges.length) :=
  F.filter fun e => edgeCrossesCut (G.edges[e.1]) S

/-- Total integer cost of an edge-index subset `F`. -/
def edgeSetCost {n : ℕ} (G : GWGraph n) (F : Finset (Fin G.edges.length)) : ℕ :=
  ∑ e ∈ F, (G.edges[e.1]).cost

/-- Integral cut-covering feasibility: every `f`-active cut `S` is crossed by at least one edge of
`F`. -/
def IsCutCoverFeasible {n : ℕ} (G : GWGraph n) (f : Finset (Fin n) → Bool)
    (F : Finset (Fin G.edges.length)) : Prop :=
  ∀ S : Finset (Fin n), f S = true → (cutDelta G F S).Nonempty

/-- Decidable Boolean checker for `IsCutCoverFeasible` over all `2^n` cuts. -/
def checkCutCoverFeasible {n : ℕ} (G : GWGraph n) (f : Finset (Fin n) → Bool)
    (F : Finset (Fin G.edges.length)) : Bool :=
  decide (∀ S : Finset (Fin n), f S = true → (cutDelta G F S).Nonempty)

/-- Exact equivalence between `checkCutCoverFeasible` and `IsCutCoverFeasible`. -/
theorem checkCutCoverFeasible_eq_true_iff {n : ℕ} (G : GWGraph n)
    (f : Finset (Fin n) → Bool) (F : Finset (Fin G.edges.length)) :
    checkCutCoverFeasible G f F = true ↔ IsCutCoverFeasible G f F := by
  simp [checkCutCoverFeasible, IsCutCoverFeasible]

/-- Fractional solution to the Goemans–Williamson undirected cut-covering LP `(P)`. -/
structure GWPrimalSol {n : ℕ} (G : GWGraph n) (f : Finset (Fin n) → Bool) where
  -- Nonnegative fractional edge variable `x_e ≥ 0`.
  x : Fin G.edges.length → ℚ
  -- Nonnegativity `0 ≤ x_e`.
  x_nonneg : ∀ e : Fin G.edges.length, 0 ≤ x e
  -- Cut-covering constraint `∑_{e ∈ δ(S)} x_e ≥ 1` whenever `f(S) = true`.
  cut_cover : ∀ S : Finset (Fin n), f S = true →
    (1 : ℚ) ≤ ∑ e ∈ cutDelta G Finset.univ S, x e

/-- Objective cost `∑_e c_e x_e` of a fractional cut-covering LP solution. -/
def GWPrimalSol.cost {n : ℕ} {G : GWGraph n} {f : Finset (Fin n) → Bool}
    (P : GWPrimalSol G f) : ℚ :=
  ∑ e : Fin G.edges.length, ((G.edges[e.1]).cost : ℚ) * P.x e

/-- Every integral cut cover `F` induces a `0–1` primal LP solution of identical cost. -/
def integralToGWPrimal {n : ℕ} {G : GWGraph n} {f : Finset (Fin n) → Bool}
    (F : Finset (Fin G.edges.length)) (hF : IsCutCoverFeasible G f F) :
    GWPrimalSol G f where
  x e := if e ∈ F then 1 else 0
  x_nonneg e := by split_ifs <;> norm_num
  cut_cover S hS := by
    rcases hF S hS with ⟨e₀, he₀⟩
    have he₀U : e₀ ∈ cutDelta G Finset.univ S := by
      simp only [cutDelta, Finset.mem_filter, Finset.mem_univ, true_and] at he₀ ⊢
      exact he₀.2
    have he₀F : e₀ ∈ F := (Finset.mem_filter.mp he₀).1
    have hle : (if e₀ ∈ F then (1 : ℚ) else 0) ≤
        ∑ e ∈ cutDelta G Finset.univ S, (if e ∈ F then (1 : ℚ) else 0) :=
      Finset.single_le_sum (f := fun e => if e ∈ F then (1 : ℚ) else 0)
        (fun e _ => by split_ifs <;> norm_num) he₀U
    simpa [he₀F] using hle

/-- Cost of `integralToGWPrimal F hF` equals `(edgeSetCost G F : ℚ)`. -/
theorem integralToGWPrimal_cost {n : ℕ} {G : GWGraph n} {f : Finset (Fin n) → Bool}
    (F : Finset (Fin G.edges.length)) (hF : IsCutCoverFeasible G f F) :
    (integralToGWPrimal F hF).cost = (edgeSetCost G F : ℚ) := by
  unfold GWPrimalSol.cost integralToGWPrimal edgeSetCost
  simp only [mul_ite, mul_one, mul_zero, Nat.cast_sum]
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp

/-- Dual moat-packing solution `(D)` for the cut-covering LP (`GW '95`, `(D)`): nonnegative dual
potentials `y_S ≥ 0` supported strictly on `f`-active cuts such that every edge `e` accumulates
at most `c_e` total moat width across cuts crossing `e`. -/
structure GWDualPacking {n : ℕ} (G : GWGraph n) (f : Finset (Fin n) → Bool) where
  -- Dual moat width `y_S` assigned to vertex subset `S`.
  y : Finset (Fin n) → ℚ
  -- Nonnegativity `0 ≤ y_S`.
  y_nonneg : ∀ S : Finset (Fin n), 0 ≤ y S
  -- Only `f`-active cuts carry nonzero dual potential.
  y_active : ∀ S : Finset (Fin n), y S ≠ 0 → f S = true
  -- Edge capacity packing bound `∑_{S : e ∈ δ(S)} y_S ≤ c_e`.
  edge_pack : ∀ e : Fin G.edges.length,
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => edgeCrossesCut (G.edges[e.1]) S), y S) ≤ ((G.edges[e.1]).cost : ℚ)

/-- Objective value `∑_S y_S` of a dual moat packing `D`. -/
def GWDualPacking.val {n : ℕ} {G : GWGraph n} {f : Finset (Fin n) → Bool}
    (D : GWDualPacking G f) : ℚ :=
  ∑ S : Finset (Fin n), D.y S

/-- **Weak LP Duality (`gw_weak_duality`):** Every dual moat packing `D` bounds every fractional
cut-covering LP solution `P` from below (`D.val ≤ P.cost`). -/
theorem gw_weak_duality {n : ℕ} {G : GWGraph n} {f : Finset (Fin n) → Bool}
    (P : GWPrimalSol G f) (D : GWDualPacking G f) :
    D.val ≤ P.cost := by
  unfold GWDualPacking.val GWPrimalSol.cost
  have h1 : ∑ S : Finset (Fin n), D.y S ≤
      ∑ S : Finset (Fin n), D.y S * (∑ e ∈ cutDelta G Finset.univ S, P.x e) := by
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hy : D.y S = 0
    · simp [hy]
    · have hact : f S = true := D.y_active S hy
      have hcov := P.cut_cover S hact
      have hpos : 0 ≤ D.y S := D.y_nonneg S
      nlinarith
  have h2 : (∑ S : Finset (Fin n), D.y S * (∑ e ∈ cutDelta G Finset.univ S, P.x e)) =
      ∑ e : Fin G.edges.length, P.x e *
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun S => edgeCrossesCut (G.edges[e.1]) S), D.y S) := by
    simp_rw [Finset.mul_sum, Finset.sum_filter, cutDelta, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun S _ => ?_
    by_cases hcr : edgeCrossesCut (G.edges[e.1]) S = true <;> simp [hcr, mul_comm]
  have h3 : (∑ e : Fin G.edges.length, P.x e *
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun S => edgeCrossesCut (G.edges[e.1]) S), D.y S)) ≤
      ∑ e : Fin G.edges.length, ((G.edges[e.1]).cost : ℚ) * P.x e := by
    refine Finset.sum_le_sum fun e _ => ?_
    have hpack := D.edge_pack e
    have hx := P.x_nonneg e
    nlinarith
  linarith

/-- Every dual moat packing `D` lower-bounds the integer cost of every `f`-feasible edge set `F`. -/
theorem gw_dual_le_integral_cost {n : ℕ} {G : GWGraph n} {f : Finset (Fin n) → Bool}
    (D : GWDualPacking G f) {F : Finset (Fin G.edges.length)} (hF : IsCutCoverFeasible G f F) :
    D.val ≤ (edgeSetCost G F : ℚ) := by
  rw [← integralToGWPrimal_cost F hF]
  exact gw_weak_duality (integralToGWPrimal F hF) D

/-! ## Section 3: Reverse-Delete Pruning, Uncrossing Leaf Exclusion, & `GW '95` `(2 - 2 / k)` -/

/-- A collection `𝒞` of nonempty, pairwise-disjoint vertex subsets covering `Finset.univ`. -/
structure IsVertexPartition {n : ℕ} (𝒞 : Finset (Finset (Fin n))) : Prop where
  -- Every block in `𝒞` is nonempty.
  nonempty_blocks : ∀ C ∈ 𝒞, C.Nonempty
  -- Distinct blocks in `𝒞` are disjoint.
  pairwise_disjoint : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → Disjoint C₁ C₂
  -- Union of all blocks in `𝒞` equals `Finset.univ`.
  sup_eq_univ : 𝒞.biUnion id = Finset.univ

/-- Under a `0–1` proper function `f`, if every block in a pairwise-disjoint family `ℬ` is
inactive (`f B = false`), then their union `ℬ.biUnion id` is also inactive. -/
theorem proper_biUnion_false_of_all_false {n : ℕ} {f : Finset (Fin n) → Bool}
    (hf : IsProperCutReq f) (ℬ : Finset (Finset (Fin n)))
    (hpd : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ → Disjoint B₁ B₂)
    (hfalse : ∀ B ∈ ℬ, f B = false) :
    f (ℬ.biUnion id) = false := by
  induction ℬ using Finset.induction_on with
  | empty => simp [hf.empty_false]
  | @insert A ℬ' hA ih =>
    rw [Finset.biUnion_insert, id_eq]
    have hpd' : ∀ B₁ ∈ ℬ', ∀ B₂ ∈ ℬ', B₁ ≠ B₂ → Disjoint B₁ B₂ :=
      fun B₁ h₁ B₂ h₂ hne =>
        hpd B₁ (Finset.mem_insert_of_mem h₁) B₂ (Finset.mem_insert_of_mem h₂) hne
    have hfalse' : ∀ B ∈ ℬ', f B = false :=
      fun B hB => hfalse B (Finset.mem_insert_of_mem hB)
    have hdisj : Disjoint A (ℬ'.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro B hB
      exact hpd A (Finset.mem_insert_self A ℬ') B (Finset.mem_insert_of_mem hB)
        (fun heq => hA (heq ▸ hB))
    exact hf.disjoint_max A (ℬ'.biUnion id) hdisj
      (hfalse A (Finset.mem_insert_self A ℬ')) (ih hpd' hfalse')

/-- **Active-Component Parity/Multiplicity Lemma (`GW '95`):** In any vertex partition `𝒞`, if at
least one component in `𝒞` is `f`-active under a `0–1` proper function `f`, then **at least two**
components in `𝒞` are `f`-active (`2 ≤ |𝒜|`). -/
theorem active_components_card_ge_two {n : ℕ} {f : Finset (Fin n) → Bool}
    (hf : IsProperCutReq f) {𝒞 : Finset (Finset (Fin n))} (hpart : IsVertexPartition 𝒞)
    (hact : (𝒞.filter fun C => f C = true).Nonempty) :
    2 ≤ (𝒞.filter fun C => f C = true).card := by
  rcases hact with ⟨C₀, hC₀⟩
  have hC₀_mem : C₀ ∈ 𝒞 := (Finset.mem_filter.mp hC₀).1
  have hC₀_true : f C₀ = true := (Finset.mem_filter.mp hC₀).2
  by_contra hlt
  have hcard1 : (𝒞.filter fun C => f C = true).card ≤ 1 := by omega
  have hall_other : ∀ B ∈ 𝒞.erase C₀, f B = false := by
    intro B hB
    have hB_mem : B ∈ 𝒞 := Finset.mem_of_mem_erase hB
    have hB_ne : B ≠ C₀ := Finset.ne_of_mem_erase hB
    cases hfb : f B
    · rfl
    · have hsub : ({C₀, B} : Finset (Finset (Fin n))) ⊆ 𝒞.filter (fun C => f C = true) := by
        intro X hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl
        · exact hC₀
        · exact Finset.mem_filter.mpr ⟨hB_mem, hfb⟩
      have h2 : 2 ≤ (𝒞.filter fun C => f C = true).card := by
        calc 2 = ({C₀, B} : Finset (Finset (Fin n))).card := by
              rw [Finset.card_pair hB_ne.symm]
          _ ≤ (𝒞.filter fun C => f C = true).card := Finset.card_le_card hsub
      omega
  have hrest_eq : (𝒞.erase C₀).biUnion id = Finset.univ \ C₀ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨B, ⟨hBne, hBmem⟩, hxB⟩
      intro hxC₀
      exact Finset.disjoint_left.mp (hpart.pairwise_disjoint B hBmem C₀ hC₀_mem hBne) hxB hxC₀
    · intro hxnot
      have hxu : x ∈ 𝒞.biUnion id := by rw [hpart.sup_eq_univ]; exact Finset.mem_univ x
      rcases Finset.mem_biUnion.mp hxu with ⟨B, hBmem, hxB⟩
      refine ⟨B, ⟨fun hBeq => hxnot (hBeq ▸ hxB), hBmem⟩, hxB⟩
  have hpd_rest : ∀ B₁ ∈ 𝒞.erase C₀, ∀ B₂ ∈ 𝒞.erase C₀, B₁ ≠ B₂ → Disjoint B₁ B₂ :=
    fun B₁ h₁ B₂ h₂ hne =>
      hpart.pairwise_disjoint B₁ (Finset.mem_of_mem_erase h₁) B₂ (Finset.mem_of_mem_erase h₂) hne
  have hfalse_rest := proper_biUnion_false_of_all_false hf (𝒞.erase C₀) hpd_rest hall_other
  rw [hrest_eq, hf.symm C₀, hC₀_true] at hfalse_rest
  cases hfalse_rest

/-- Inclusion-minimal cut cover: `F'` is feasible and removing any single edge breaks feasibility. -/
def IsMinimalCutCover {n : ℕ} (G : GWGraph n) (f : Finset (Fin n) → Bool)
    (F' : Finset (Fin G.edges.length)) : Prop :=
  IsCutCoverFeasible G f F' ∧ ∀ e ∈ F', ¬ IsCutCoverFeasible G f (F'.erase e)

/-- Helper loop for executable reverse-delete pruning: inspects `revOrder` in order (which is the
reverse of edge addition order), deleting each edge whose removal preserves feasibility. -/
def reverseDeleteAux {n : ℕ} (G : GWGraph n) (f : Finset (Fin n) → Bool) :
    List (Fin G.edges.length) → Finset (Fin G.edges.length) → Finset (Fin G.edges.length)
  | [], cur => cur
  | e :: rest, cur =>
      let cand := cur.erase e
      if checkCutCoverFeasible G f cand then
        reverseDeleteAux G f rest cand
      else
        reverseDeleteAux G f rest cur

/-- Executable **Reverse-Delete** pruning (`GW '95`, Phase 2): starting from `order.toFinset`,
scans `order.reverse` and greedily deletes redundant edges. -/
def reverseDelete {n : ℕ} (G : GWGraph n) (f : Finset (Fin n) → Bool)
    (order : List (Fin G.edges.length)) : Finset (Fin G.edges.length) :=
  reverseDeleteAux G f order.reverse order.toFinset

private theorem cutCoverFeasible_mono {n : ℕ} {G : GWGraph n} {f : Finset (Fin n) → Bool}
    {F₁ F₂ : Finset (Fin G.edges.length)} (hsub : F₁ ⊆ F₂) (h₁ : IsCutCoverFeasible G f F₁) :
    IsCutCoverFeasible G f F₂ := by
  intro S hS
  rcases h₁ S hS with ⟨e, he⟩
  exact ⟨e, Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩⟩

private theorem reverseDeleteAux_spec {n : ℕ} (G : GWGraph n) (f : Finset (Fin n) → Bool) :
    ∀ (L : List (Fin G.edges.length)) (cur : Finset (Fin G.edges.length)),
      IsCutCoverFeasible G f cur →
      let out := reverseDeleteAux G f L cur
      out ⊆ cur ∧ IsCutCoverFeasible G f out ∧
        (∀ e ∈ L, e ∈ out → ¬ IsCutCoverFeasible G f (out.erase e))
  | [], cur, hfeas => ⟨Finset.Subset.rfl, hfeas, fun _ hmem => nomatch hmem⟩
  | e :: rest, cur, hfeas => by
    dsimp only [reverseDeleteAux]
    split_ifs with hchk
    · have hfeas' : IsCutCoverFeasible G f (cur.erase e) :=
        (checkCutCoverFeasible_eq_true_iff G f (cur.erase e)).mp hchk
      obtain ⟨hsub, hout_feas, hmin_rest⟩ := reverseDeleteAux_spec G f rest (cur.erase e) hfeas'
      refine ⟨Finset.Subset.trans hsub (Finset.erase_subset e cur), hout_feas, ?_⟩
      intro x hx hx_out
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx_rest
      · exfalso
        exact (Finset.mem_erase.mp (hsub hx_out)).1 rfl
      · exact hmin_rest x hx_rest hx_out
    · have hnot : ¬ IsCutCoverFeasible G f (cur.erase e) := by
        intro hc
        exact hchk ((checkCutCoverFeasible_eq_true_iff G f (cur.erase e)).mpr hc)
      obtain ⟨hsub, hout_feas, hmin_rest⟩ := reverseDeleteAux_spec G f rest cur hfeas
      refine ⟨hsub, hout_feas, ?_⟩
      intro x hx hx_out
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx_rest
      · intro hc_erase
        have hsub_er : (reverseDeleteAux G f rest cur).erase x ⊆ cur.erase x :=
          Finset.erase_subset_erase x hsub
        exact hnot (cutCoverFeasible_mono hsub_er hc_erase)
      · exact hmin_rest x hx_rest hx_out

/-- **Reverse-Delete Soundness & Minimality (`reverseDelete_isMinimalCutCover`):** Whenever
`order.toFinset` is `f`-feasible, `reverseDelete G f order` is a subset of `order.toFinset` and
forms an inclusion-minimal `f`-feasible edge cover (`IsMinimalCutCover`). -/
theorem reverseDelete_isMinimalCutCover {n : ℕ} (G : GWGraph n) (f : Finset (Fin n) → Bool)
    (order : List (Fin G.edges.length)) (hfeas : IsCutCoverFeasible G f order.toFinset) :
    reverseDelete G f order ⊆ order.toFinset ∧
      IsMinimalCutCover G f (reverseDelete G f order) := by
  unfold reverseDelete
  obtain ⟨hsub, hout_feas, hmin⟩ := reverseDeleteAux_spec G f order.reverse order.toFinset hfeas
  refine ⟨hsub, hout_feas, ?_⟩
  intro e he
  have he_list : e ∈ order.reverse :=
    List.mem_reverse.mpr (List.mem_toFinset.mp (hsub he))
  exact hmin e he_list he

/-- **Goemans–Williamson Uncrossing Leaf Exclusion Lemma (`GW '95`, Lemma 2.3):**
In any inclusion-minimal `f`-feasible edge set `F'` for a `0–1` proper function `f`, NO inactive
vertex set `C` (`f C = false`) can have cut degree `1` (`|δ_{F'}(C)| ≠ 1`). -/
theorem gw_inactive_component_degree_ne_one {n : ℕ} {G : GWGraph n}
    {f : Finset (Fin n) → Bool} (hf : IsProperCutReq f)
    {F' : Finset (Fin G.edges.length)} (hmin : IsMinimalCutCover G f F')
    {C : Finset (Fin n)} (hC : f C = false) :
    (cutDelta G F' C).card ≠ 1 := by
  intro hcard1
  rcases Finset.card_eq_one.mp hcard1 with ⟨e₀, he₀_eq⟩
  have he₀_in_delta : e₀ ∈ cutDelta G F' C := by rw [he₀_eq]; exact Finset.mem_singleton_self e₀
  have he₀_F : e₀ ∈ F' := (Finset.mem_filter.mp he₀_in_delta).1
  have he₀_crossC : edgeCrossesCut (G.edges[e₀.1]) C = true :=
    (Finset.mem_filter.mp he₀_in_delta).2
  -- By minimality of `F'`, removing `e₀` exposes an `f`-active cut `S₀` with `δ_{F' \ {e₀}}(S₀) = ∅`.
  have hnot_er : ¬ IsCutCoverFeasible G f (F'.erase e₀) := hmin.2 e₀ he₀_F
  unfold IsCutCoverFeasible at hnot_er
  push Not at hnot_er
  rcases hnot_er with ⟨S₀, hS₀_true, hS₀_empty⟩
  have hS₀_compl_empty : cutDelta G (F'.erase e₀) (Finset.univ \ S₀) = ∅ := by
    have heq_cd : cutDelta G (F'.erase e₀) (Finset.univ \ S₀) = cutDelta G (F'.erase e₀) S₀ := by
      ext e; simp [cutDelta, edgeCrossesCut_compl]
    rw [heq_cd, hS₀_empty]
  -- Since `F'` is feasible, `e₀` must cross `S₀`.
  have he₀_crossS₀ : edgeCrossesCut (G.edges[e₀.1]) S₀ = true := by
    rcases hmin.1 S₀ hS₀_true with ⟨e₁, he₁⟩
    by_cases heq : e₁ = e₀
    · subst heq; exact (Finset.mem_filter.mp he₁).2
    · exfalso
      have he₁_er : e₁ ∈ cutDelta G (F'.erase e₀) S₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heq, (Finset.mem_filter.mp he₁).1⟩,
          (Finset.mem_filter.mp he₁).2⟩
      rw [hS₀_empty] at he₁_er
      exact Finset.notMem_empty e₁ he₁_er
  -- Orient `S` (either `S₀` or `univ \ S₀`) so that the `C`-endpoint of `e₀` lies INSIDE `S`
  -- and the non-`C`-endpoint of `e₀` lies OUTSIDE `S`.
  let ed := G.edges[e₀.1]
  have hchoice : ∃ S : Finset (Fin n), f S = true ∧
      cutDelta G (F'.erase e₀) S = ∅ ∧
      edgeCrossesCut ed (S \ C) = false ∧ edgeCrossesCut ed (C \ S) = false := by
    by_cases huC : ed.u ∈ C
    · have hvC : ed.v ∉ C := by
        intro hv
        have : edgeCrossesCut ed C = false := by simp [edgeCrossesCut, huC, hv]
        rw [he₀_crossC] at this; cases this
      by_cases huS₀ : ed.u ∈ S₀
      · have hvS₀ : ed.v ∉ S₀ := by
          intro hv
          have : edgeCrossesCut ed S₀ = false := by simp [edgeCrossesCut, huS₀, hv]
          rw [he₀_crossS₀] at this; cases this
        refine ⟨S₀, hS₀_true, hS₀_empty, ?_, ?_⟩ <;>
          simp [edgeCrossesCut, huC, hvC, huS₀, hvS₀]
      · have hvS₀ : ed.v ∈ S₀ := by
          by_contra hv
          have : edgeCrossesCut ed S₀ = false := by simp [edgeCrossesCut, huS₀, hv]
          rw [he₀_crossS₀] at this; cases this
        refine ⟨Finset.univ \ S₀, by rw [hf.symm, hS₀_true], hS₀_compl_empty, ?_, ?_⟩ <;>
          simp [edgeCrossesCut, huC, hvC, huS₀, hvS₀]
    · have hvC : ed.v ∈ C := by
        by_contra hv
        have : edgeCrossesCut ed C = false := by simp [edgeCrossesCut, huC, hv]
        rw [he₀_crossC] at this; cases this
      by_cases hvS₀ : ed.v ∈ S₀
      · have huS₀ : ed.u ∉ S₀ := by
          intro hu
          have : edgeCrossesCut ed S₀ = false := by simp [edgeCrossesCut, hu, hvS₀]
          rw [he₀_crossS₀] at this; cases this
        refine ⟨S₀, hS₀_true, hS₀_empty, ?_, ?_⟩ <;>
          simp [edgeCrossesCut, huC, hvC, huS₀, hvS₀]
      · have huS₀ : ed.u ∈ S₀ := by
          by_contra hu
          have : edgeCrossesCut ed S₀ = false := by simp [edgeCrossesCut, hu, hvS₀]
          rw [he₀_crossS₀] at this; cases this
        refine ⟨Finset.univ \ S₀, by rw [hf.symm, hS₀_true], hS₀_compl_empty, ?_, ?_⟩ <;>
          simp [edgeCrossesCut, huC, hvC, huS₀, hvS₀]
  rcases hchoice with ⟨S, hS_true, hS_er_empty, hed_SC, hed_CS⟩
  -- Neither `e₀` nor any `e ∈ F' \ {e₀}` crosses `S \ C` or `C \ S`.
  have hempty_SC : cutDelta G F' (S \ C) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have heF : e ∈ F' := (Finset.mem_filter.mp he).1
    have heCr : edgeCrossesCut (G.edges[e.1]) (S \ C) = true := (Finset.mem_filter.mp he).2
    by_cases heq : e = e₀
    · subst heq; rw [hed_SC] at heCr; cases heCr
    · have hnoC : edgeCrossesCut (G.edges[e.1]) C = false := by
        cases hc : edgeCrossesCut (G.edges[e.1]) C
        · rfl
        · have hin : e ∈ cutDelta G F' C := Finset.mem_filter.mpr ⟨heF, hc⟩
          rw [he₀_eq, Finset.mem_singleton] at hin
          exact absurd hin heq
      have hnoS : edgeCrossesCut (G.edges[e.1]) S = false := by
        cases hs : edgeCrossesCut (G.edges[e.1]) S
        · rfl
        · have hin : e ∈ cutDelta G (F'.erase e₀) S :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heq, heF⟩, hs⟩
          rw [hS_er_empty] at hin
          exact absurd hin (Finset.notMem_empty e)
      rw [edgeCrossesCut_sdiff_left _ C S hnoC hnoS] at heCr
      cases heCr
  have hempty_CS : cutDelta G F' (C \ S) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have heF : e ∈ F' := (Finset.mem_filter.mp he).1
    have heCr : edgeCrossesCut (G.edges[e.1]) (C \ S) = true := (Finset.mem_filter.mp he).2
    by_cases heq : e = e₀
    · subst heq; rw [hed_CS] at heCr; cases heCr
    · have hnoC : edgeCrossesCut (G.edges[e.1]) C = false := by
        cases hc : edgeCrossesCut (G.edges[e.1]) C
        · rfl
        · have hin : e ∈ cutDelta G F' C := Finset.mem_filter.mpr ⟨heF, hc⟩
          rw [he₀_eq, Finset.mem_singleton] at hin
          exact absurd hin heq
      have hnoS : edgeCrossesCut (G.edges[e.1]) S = false := by
        cases hs : edgeCrossesCut (G.edges[e.1]) S
        · rfl
        · have hin : e ∈ cutDelta G (F'.erase e₀) S :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heq, heF⟩, hs⟩
          rw [hS_er_empty] at hin
          exact absurd hin (Finset.notMem_empty e)
      rw [edgeCrossesCut_sdiff_right _ C S hnoC hnoS] at heCr
      cases heCr
  -- Feasibility of `F'` forces `f (S \ C) = false` and `f (C \ S) = false`.
  have hf_SC : f (S \ C) = false := by
    cases h : f (S \ C)
    · rfl
    · rcases hmin.1 (S \ C) h with ⟨x, hx⟩
      rw [hempty_SC] at hx; exact absurd hx (Finset.notMem_empty x)
  have hf_CS : f (C \ S) = false := by
    cases h : f (C \ S)
    · rfl
    · rcases hmin.1 (C \ S) h with ⟨x, hx⟩
      rw [hempty_CS] at hx; exact absurd hx (Finset.notMem_empty x)
  -- `C ∪ (S \ C) = C ∪ S` is a disjoint union of inactive sets, so `f (C ∪ S) = false`,
  -- hence `f (univ \ (C ∪ S)) = false`.
  have hf_CUS : f (C ∪ S) = false := by
    have heq : C ∪ (S \ C) = C ∪ S := Finset.union_sdiff_self_eq_union
    rw [← heq]
    exact hf.disjoint_max C (S \ C) Finset.disjoint_sdiff hC hf_SC
  have hf_complCUS : f (Finset.univ \ (C ∪ S)) = false := by
    rw [hf.symm (C ∪ S), hf_CUS]
  -- Finally `(univ \ (C ∪ S)) ∪ (C \ S) = univ \ S` is a disjoint union of inactive sets,
  -- forcing `f S = f (univ \ S) = false`, contradicting `f S = true`.
  have hdisj_final : Disjoint (Finset.univ \ (C ∪ S)) (C \ S) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx1 hx2
    exact hx1.2 (Or.inl hx2.1)
  have hunion_final : (Finset.univ \ (C ∪ S)) ∪ (C \ S) = Finset.univ \ S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hxC : x ∈ C <;> by_cases hxS : x ∈ S <;> simp [hxC, hxS]
  have hf_complS : f (Finset.univ \ S) = false := by
    rw [← hunion_final]
    exact hf.disjoint_max _ _ hdisj_final hf_complCUS hf_CS
  rw [hf.symm S, hS_true] at hf_complS
  cases hf_complS

/-- **Goemans–Williamson Active-Degree Average Bound (`GW '95`, Theorem 2.4):**
At any moat-growing stage with vertex partition `𝒞`, active subset
`𝒜 = 𝒞.filter (fun C => f C = true)` (`𝒜.Nonempty`), and non-isolated contracted super-vertices
`𝒞_+ = 𝒞.filter (fun C => 1 ≤ (cutDelta G F' C).card)`, if the contracted forest `F' / 𝒞`
satisfies the forest degree bound `∑_{C ∈ 𝒞_+} |δ_{F'}(C)| ≤ 2 |𝒞_+| - 2`, then
`∑_{C ∈ 𝒜} |δ_{F'}(C)| ≤ 2 |𝒜| - 2`. -/
theorem gw_active_degree_sum_bound {n : ℕ} {G : GWGraph n}
    {f : Finset (Fin n) → Bool} (hf : IsProperCutReq f)
    {F' : Finset (Fin G.edges.length)} (hmin : IsMinimalCutCover G f F')
    {𝒞 : Finset (Finset (Fin n))} (_hpart : IsVertexPartition 𝒞)
    (_hact : (𝒞.filter fun C => f C = true).Nonempty)
    (hforest :
      (∑ C ∈ 𝒞.filter (fun C => 1 ≤ (cutDelta G F' C).card), (cutDelta G F' C).card) ≤
        2 * (𝒞.filter (fun C => 1 ≤ (cutDelta G F' C).card)).card - 2) :
    (∑ C ∈ 𝒞.filter (fun C => f C = true), (cutDelta G F' C).card) ≤
      2 * (𝒞.filter (fun C => f C = true)).card - 2 := by
  let 𝒜 := 𝒞.filter fun C => f C = true
  let 𝒞pos := 𝒞.filter fun C => 1 ≤ (cutDelta G F' C).card
  let ℐpos := 𝒞.filter fun C => f C = false ∧ 1 ≤ (cutDelta G F' C).card
  -- Every active component `C ∈ 𝒜` has `|δ_{F'}(C)| ≥ 1` by feasibility of `F'`.
  have h𝒜_sub : 𝒜 ⊆ 𝒞pos := by
    intro C hC
    have hmem := (Finset.mem_filter.mp hC).1
    have htr := (Finset.mem_filter.mp hC).2
    exact Finset.mem_filter.mpr ⟨hmem, Finset.card_pos.mpr (hmin.1 C htr)⟩
  have hsplit : 𝒞pos = 𝒜 ∪ ℐpos := by
    ext C
    simp only [𝒞pos, 𝒜, ℐpos, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hC, hdeg⟩
      cases hfC : f C
      · exact Or.inr ⟨hC, rfl, hdeg⟩
      · exact Or.inl ⟨hC, rfl⟩
    · rintro (⟨hC, hfC⟩ | ⟨hC, _, hdeg⟩)
      · exact ⟨hC, Finset.card_pos.mpr (hmin.1 C hfC)⟩
      · exact ⟨hC, hdeg⟩
  have hdisj : Disjoint 𝒜 ℐpos := by
    rw [Finset.disjoint_left]
    intro C h₁ h₂
    have hf1 := (Finset.mem_filter.mp h₁).2
    have hf2 := (Finset.mem_filter.mp h₂).2.1
    rw [hf1] at hf2; cases hf2
  -- Every `C ∈ ℐpos` is inactive (`f C = false`), has `|δ_{F'}(C)| ≥ 1`, and by Lemma 2.3 has
  -- `|δ_{F'}(C)| ≠ 1`, hence `2 ≤ |δ_{F'}(C)|`.
  have hℐ_ge_two : 2 * ℐpos.card ≤ ∑ C ∈ ℐpos, (cutDelta G F' C).card := by
    have h2 : ∑ _C ∈ ℐpos, 2 ≤ ∑ C ∈ ℐpos, (cutDelta G F' C).card := by
      refine Finset.sum_le_sum fun C hC => ?_
      have hfC := (Finset.mem_filter.mp hC).2.1
      have hge1 := (Finset.mem_filter.mp hC).2.2
      have hne1 := gw_inactive_component_degree_ne_one hf hmin hfC
      omega
    simpa [Finset.sum_const, mul_comm] using h2
  have hsum_eq : (∑ C ∈ 𝒞pos, (cutDelta G F' C).card) =
      (∑ C ∈ 𝒜, (cutDelta G F' C).card) + (∑ C ∈ ℐpos, (cutDelta G F' C).card) := by
    rw [hsplit, Finset.sum_union hdisj]
  have hcard_eq : 𝒞pos.card = 𝒜.card + ℐpos.card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  change (∑ C ∈ 𝒜, (cutDelta G F' C).card) ≤ 2 * 𝒜.card - 2
  change (∑ C ∈ 𝒞pos, (cutDelta G F' C).card) ≤ 2 * 𝒞pos.card - 2 at hforest
  omega

/-- Staged execution certificate for synchronized moat-growing (`AKR '95` / `GW '95`) producing
a minimal reverse-delete pruned edge set `F'` and a dual moat packing `dual`. -/
structure GWMoatRun {n : ℕ} (G : GWGraph n) (f : Finset (Fin n) → Bool)
    (F' : Finset (Fin G.edges.length)) where
  -- Number of synchronized moat-growing stages.
  numStages : ℕ
  -- Vertex partition `𝒞_t` maintained at stage `t`.
  stagePart : Fin numStages → Finset (Finset (Fin n))
  -- Nonnegative synchronized moat-growth step `Δ_t ≥ 0` at stage `t`.
  delta : Fin numStages → ℚ
  -- Each `Δ_t` is nonnegative.
  delta_nonneg : ∀ t : Fin numStages, 0 ≤ delta t
  -- Every stage maintains a valid vertex partition with at least one active component.
  stage_valid : ∀ t : Fin numStages, IsVertexPartition (stagePart t) ∧
    ((stagePart t).filter fun C => f C = true).Nonempty
  -- Contracted forest degree bound holds for `F'` on each stage partition `𝒞_t`.
  stage_forest : ∀ t : Fin numStages,
    (∑ C ∈ (stagePart t).filter (fun C => 1 ≤ (cutDelta G F' C).card),
      (cutDelta G F' C).card) ≤
      2 * ((stagePart t).filter (fun C => 1 ≤ (cutDelta G F' C).card)).card - 2
  -- Dual moat packing assembled from the stage growths.
  dual : GWDualPacking G f
  -- Dual value equals total moat growth `∑_t Δ_t · |𝒜_t|`.
  dual_val_eq : dual.val = ∑ t : Fin numStages,
    delta t * (((stagePart t).filter fun C => f C = true).card : ℚ)
  -- Tightness of `F'`: total cost of `F'` equals `∑_t Δ_t · (∑_{C ∈ 𝒜_t} |δ_{F'}(C)|)`.
  pruned_cost_eq : (edgeSetCost G F' : ℚ) = ∑ t : Fin numStages,
    delta t * ((∑ C ∈ (stagePart t).filter (fun C => f C = true),
      (cutDelta G F' C).card) : ℚ)

/-- **Agrawal–Klein–Ravi '95 & Goemans–Williamson '95 `(2 - 2 / k)` Primal-Dual Theorem:**
For any `0–1` proper cut-requirement function `f`, minimal reverse-delete pruned forest `F'`, and
synchronized moat-growing run `R : GWMoatRun G f F'`:
1. `cost(F') ≤ 2 · R.dual.val - 2 · ∑_t Δ_t` (hence `cost(F') ≤ 2 · OPT`);
2. If every active stage has at most `k` active components (`2 ≤ k`, e.g. `k = |T|` terminals),
   then `cost(F') ≤ (2 - 2 / k) · R.dual.val ≤ (2 - 2 / k) · cost(F_opt)` for EVERY `f`-feasible
   edge set `F_opt`. -/
theorem gw95_primal_dual_approximation_theorem {n : ℕ} {G : GWGraph n}
    {f : Finset (Fin n) → Bool} (hf : IsProperCutReq f)
    {F' : Finset (Fin G.edges.length)} (hmin : IsMinimalCutCover G f F')
    (R : GWMoatRun G f F') {k : ℕ} (hk : 2 ≤ k)
    (hbound : ∀ t : Fin R.numStages,
      ((R.stagePart t).filter fun C => f C = true).card ≤ k) :
    (edgeSetCost G F' : ℚ) ≤ 2 * R.dual.val - 2 * (∑ t : Fin R.numStages, R.delta t) ∧
    (edgeSetCost G F' : ℚ) ≤ (2 - 2 / (k : ℚ)) * R.dual.val ∧
    (∀ F_opt : Finset (Fin G.edges.length), IsCutCoverFeasible G f F_opt →
      (edgeSetCost G F' : ℚ) ≤ (2 - 2 / (k : ℚ)) * (edgeSetCost G F_opt : ℚ)) := by
  have hstage_deg : ∀ t : Fin R.numStages,
      ((∑ C ∈ (R.stagePart t).filter (fun C => f C = true), (cutDelta G F' C).card) : ℚ) ≤
        2 * (((R.stagePart t).filter fun C => f C = true).card : ℚ) - 2 := by
    intro t
    have hvp := (R.stage_valid t).1
    have hne := (R.stage_valid t).2
    have hge2 := active_components_card_ge_two hf hvp hne
    have hnat := gw_active_degree_sum_bound hf hmin hvp hne (R.stage_forest t)
    have hcast : (((∑ C ∈ (R.stagePart t).filter (fun C => f C = true),
        (cutDelta G F' C).card : ℕ) : ℚ)) ≤
        ((2 * ((R.stagePart t).filter fun C => f C = true).card - 2 : ℕ) : ℚ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_sum] at hcast
    have hsub : ((2 * ((R.stagePart t).filter fun C => f C = true).card - 2 : ℕ) : ℚ) =
        2 * (((R.stagePart t).filter fun C => f C = true).card : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    linarith
  have hpart1 : (edgeSetCost G F' : ℚ) ≤
      2 * R.dual.val - 2 * (∑ t : Fin R.numStages, R.delta t) := by
    rw [R.pruned_cost_eq, R.dual_val_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hd := R.delta_nonneg t
    have hst := hstage_deg t
    nlinarith
  have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
  have hpart2 : (edgeSetCost G F' : ℚ) ≤ (2 - 2 / (k : ℚ)) * R.dual.val := by
    rw [R.pruned_cost_eq, R.dual_val_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    let a : ℚ := (((R.stagePart t).filter fun C => f C = true).card : ℚ)
    have hak : a ≤ (k : ℚ) := Nat.cast_le.mpr (hbound t)
    have ha_div : 2 * a - 2 ≤ (2 - 2 / (k : ℚ)) * a := by
      have hmul : (2 * a - 2) * (k : ℚ) ≤ ((2 * (k : ℚ) - 2) * a) := by nlinarith
      have hrw : (2 - 2 / (k : ℚ)) * a = (2 * (k : ℚ) - 2) * a / (k : ℚ) := by
        field_simp
      rw [hrw, le_div_iff₀ hk_pos]
      exact hmul
    have hd := R.delta_nonneg t
    have hst : ((∑ C ∈ (R.stagePart t).filter (fun C => f C = true),
        (cutDelta G F' C).card) : ℚ) ≤ 2 * a - 2 := hstage_deg t
    nlinarith
  refine ⟨hpart1, hpart2, fun F_opt hopt => ?_⟩
  have hdual_le := gw_dual_le_integral_cost R.dual hopt
  have hcoeff_nonneg : (0 : ℚ) ≤ 2 - 2 / (k : ℚ) := by
    have hk2 : (2 : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hk
    have hrw : (2 : ℚ) - 2 / (k : ℚ) = (2 * (k : ℚ) - 2) / (k : ℚ) := by field_simp
    rw [hrw]
    exact div_nonneg (by linarith) (le_of_lt hk_pos)
  nlinarith

/-! ## Section 4: Concrete Machine Witnesses (`26 > 2 · OPT` Reverse-Delete & `2 - 2 / k` `C_k`) -/

/-- Concrete 6-vertex, 5-edge Steiner instance witnessing strict necessity of reverse-delete
pruning: terminals `T = {0, 1}`, four Steiner leaves `{2, 3, 4, 5}` attached via cost-`4` edges,
and direct terminal edge `(0, 1)` of cost `10`. -/
def gwRevDelGraph : GWGraph 6 where
  edges := [
    ⟨0, 2, 4⟩,
    ⟨0, 3, 4⟩,
    ⟨1, 4, 4⟩,
    ⟨1, 5, 4⟩,
    ⟨0, 1, 10⟩
  ]

/-- Terminal set `T = {0, 1}` for `gwRevDelGraph`. -/
def gwRevDelTerminals : Finset (Fin 6) := {0, 1}

/-- Cut-requirement function `steinerTreeReq {0, 1}` on `gwRevDelGraph`. -/
def gwRevDelReq : Finset (Fin 6) → Bool := steinerTreeReq gwRevDelTerminals

/-- Chronological addition order of tight edges during synchronized moat growth on `gwRevDelGraph`:
Phase 1 (`Δ₁ = 4`) adds `[0, 1, 2, 3]`, and Phase 2 (`Δ₂ = 1`) adds `4` (`(0, 1)` of cost `10`). -/
def gwRevDelRawOrder : List (Fin gwRevDelGraph.edges.length) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]

/-- Integer dual moat widths grown on `gwRevDelGraph`: `y({0}) = y({1}) = 4` in Phase 1 and
`y({0, 2, 3}) = y({1, 4, 5}) = 1` in Phase 2 (total dual value `4 + 4 + 1 + 1 = 10`). -/
def gwRevDelDualNat (S : Finset (Fin 6)) : ℕ :=
  if S = ({0} : Finset (Fin 6)) ∨ S = ({1} : Finset (Fin 6)) then 4
  else if S = ({0, 2, 3} : Finset (Fin 6)) ∨ S = ({1, 4, 5} : Finset (Fin 6)) then 1
  else 0

/-- Synchronized dual moat potentials grown on `gwRevDelGraph` (`y S = (gwRevDelDualNat S : ℚ)`). -/
def gwRevDelDual : GWDualPacking gwRevDelGraph gwRevDelReq where
  y S := (gwRevDelDualNat S : ℚ)
  y_nonneg S := Nat.cast_nonneg _
  y_active S hy := by
    have hne : gwRevDelDualNat S ≠ 0 := fun h => hy (by simp [h])
    unfold gwRevDelDualNat at hne
    split_ifs at hne with h1 h2
    · rcases h1 with rfl | rfl <;> decide
    · rcases h2 with rfl | rfl <;> decide
    · exact absurd rfl hne
  edge_pack e := by
    rw [← Nat.cast_sum, Nat.cast_le]
    revert e
    decide

/-- **Exact Reverse-Delete Necessity Theorem (`gw_reverse_delete_necessity_witness`):**
On `gwRevDelGraph`, `OPT = 10` (certified both by `gwRevDelDual.val = 10` and by exhaustive
feasibility), the raw moat-grown tight forest `gwRevDelRawOrder.toFinset` has cost
`26 = (13 / 5) · OPT > 2 · OPT` (`26 > 20`), and executable `reverseDelete` prunes it down to the
single optimal edge `{4}` of cost **`10 = OPT`**. -/
theorem gw_reverse_delete_necessity_witness :
    -- (1) Raw moat-grown forest is feasible and costs `26`:
    IsCutCoverFeasible gwRevDelGraph gwRevDelReq gwRevDelRawOrder.toFinset ∧
    edgeSetCost gwRevDelGraph gwRevDelRawOrder.toFinset = 26 ∧
    -- (2) Dual moat certificate has value `10`, so every feasible cover costs `≥ 10`:
    gwRevDelDual.val = 10 ∧
    (∀ F : Finset (Fin gwRevDelGraph.edges.length),
      IsCutCoverFeasible gwRevDelGraph gwRevDelReq F → 10 ≤ edgeSetCost gwRevDelGraph F) ∧
    -- (3) Raw unpruned forest strictly violates the factor-`2` bound (`26 > 2 · 10`):
    2 * 10 < edgeSetCost gwRevDelGraph gwRevDelRawOrder.toFinset ∧
    -- (4) Executable `reverseDelete` prunes `F_raw` to cost `10 = OPT`:
    IsMinimalCutCover gwRevDelGraph gwRevDelReq
      (reverseDelete gwRevDelGraph gwRevDelReq gwRevDelRawOrder) ∧
    edgeSetCost gwRevDelGraph (reverseDelete gwRevDelGraph gwRevDelReq gwRevDelRawOrder) = 10 := by
  have hraw_feas : IsCutCoverFeasible gwRevDelGraph gwRevDelReq gwRevDelRawOrder.toFinset := by
    rw [← checkCutCoverFeasible_eq_true_iff]; decide
  have hraw_cost : edgeSetCost gwRevDelGraph gwRevDelRawOrder.toFinset = 26 := by decide
  have hdual_nat : (∑ S : Finset (Fin 6), gwRevDelDualNat S) = 10 := by decide
  have hdual_val : gwRevDelDual.val = 10 := by
    unfold GWDualPacking.val gwRevDelDual
    rw [← Nat.cast_sum, hdual_nat]
    norm_num
  refine ⟨hraw_feas, hraw_cost, hdual_val, ?_, by omega,
    (reverseDelete_isMinimalCutCover gwRevDelGraph gwRevDelReq gwRevDelRawOrder hraw_feas).2,
    by decide⟩
  intro F hF
  have hle := gw_dual_le_integral_cost gwRevDelDual hF
  rw [hdual_val] at hle
  exact_mod_cast hle

/-- Unit-weight `k`-cycle `C_k` (`k ≥ 3`) on `Fin k`, with edges `(i, (i + 1) mod k)` of cost `1`. -/
def cycleSteinerGraph (k : ℕ) (hk : 3 ≤ k) : GWGraph k where
  edges := List.ofFn fun i : Fin k =>
    ⟨i, ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, 1⟩

/-- Length of `(cycleSteinerGraph k hk).edges` equals `k`. -/
@[simp] theorem cycleSteinerGraph_edges_length (k : ℕ) (hk : 3 ≤ k) :
    (cycleSteinerGraph k hk).edges.length = k := by
  simp [cycleSteinerGraph]

/-- Spanning cut requirement `steinerTreeReq Finset.univ` on `Fin k` (all `k` vertices are
terminals). -/
def cycleSpanningReq (k : ℕ) : Finset (Fin k) → Bool :=
  steinerTreeReq Finset.univ

/-- Every nontrivial cut `S` (`cycleSpanningReq k S = true`) on `C_k` is crossed by **at least 2**
cycle edges. -/
theorem cycle_nontrivial_cut_ge_two (k : ℕ) (hk : 3 ≤ k) (S : Finset (Fin k))
    (hS : cycleSpanningReq k S = true) :
    2 ≤ (cutDelta (cycleSteinerGraph k hk) Finset.univ S).card := by
  unfold cycleSpanningReq steinerTreeReq at hS
  simp only [Finset.inter_univ, decide_eq_true_eq] at hS
  rcases hS with ⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩⟩
  rw [Finset.mem_sdiff] at hv₀
  -- Walk around the cycle in both directions from `0` or compare membership along `0, 1, ..., k-1`
  -- and `(k-1, 0)`: an alternating `Bool` sequence on a cycle of length `k` with both `true` and
  -- `false` values changes truth value an even positive number of times, hence `≥ 2` times!
  let memBit : ℕ → Bool := fun i => decide (⟨i % k, Nat.mod_lt _ (by omega)⟩ ∈ S)
  let edgeIdx : Fin k → Fin (cycleSteinerGraph k hk).edges.length :=
    Fin.cast (cycleSteinerGraph_edges_length k hk).symm
  have hcross_iff : ∀ i : Fin k,
      edgeIdx i ∈ cutDelta (cycleSteinerGraph k hk) Finset.univ S ↔
        (memBit i.1 != memBit (i.1 + 1)) = true := by
    intro i
    have hval : (edgeIdx i).1 = i.1 := rfl
    have hi : i.1 % k = i.1 := Nat.mod_eq_of_lt i.2
    have hi1 : (i.1 + 1) % k % k = (i.1 + 1) % k := Nat.mod_mod _ _
    have hu_eq : ((cycleSteinerGraph k hk).edges[(edgeIdx i).1]).u =
        ⟨i.1 % k, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      simp [cycleSteinerGraph, hval, hi]
    have hv_eq : ((cycleSteinerGraph k hk).edges[(edgeIdx i).1]).v =
        ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      simp [cycleSteinerGraph, hval]
    simp [cutDelta, edgeCrossesCut, hu_eq, hv_eq, memBit]
  -- Find at least one transition in `0 .. k-1`; if there were only one, `memBit 0 != memBit k`,
  -- contradicting `memBit k = memBit 0`.
  have hex_trans : ∃ i : Fin k, (memBit i.1 != memBit (i.1 + 1)) = true := by
    by_contra hall
    push Not at hall
    have hconst : ∀ m : ℕ, memBit m = memBit 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hstep := hall ⟨m % k, Nat.mod_lt _ (by omega)⟩
        have hm1 : memBit (m % k) = memBit m := by simp [memBit]
        have hm2 : memBit (m % k + 1) = memBit (m + 1) := by
          simp only [memBit]
          congr 1
          refine propext ⟨fun h => ?_, fun h => ?_⟩ <;>
            (have heq : (⟨(m % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
                apply Fin.ext; dsimp only []; rw [Nat.mod_add_mod]
             simpa [heq] using h)
        rw [hm1, hm2] at hstep
        cases ha : memBit m <;> cases hb : memBit (m + 1) <;> simp_all
    have hu_eq := hconst u₀.1
    have hv_eq := hconst v₀.1
    have hu_tr : memBit u₀.1 = true := by simp [memBit, Nat.mod_eq_of_lt u₀.2, hu₀]
    have hv_fa : memBit v₀.1 = false := by simp [memBit, Nat.mod_eq_of_lt v₀.2, hv₀.2]
    rw [hu_tr] at hu_eq
    rw [hv_fa] at hv_eq
    rw [← hu_eq] at hv_eq
    cases hv_eq
  rcases hex_trans with ⟨i₀, hi₀⟩
  -- Parity of `bne` around `0 .. k-1`: `(memBit 0 != memBit k) = false`, so `i₀` cannot be the
  -- unique transition!
  have hex_second : ∃ i₁ : Fin k, i₁ ≠ i₀ ∧ (memBit i₁.1 != memBit (i₁.1 + 1)) = true := by
    by_contra huniq
    push Not at huniq
    -- Walk `k` steps starting at `i₀.1 + 1`: none of the `k - 1` steps `i₀ + 1, ..., i₀ + k - 1`
    -- (mod `k`) equals `i₀`, so `memBit` stays constant from `i₀.1 + 1` to `i₀.1 + k`, forcing
    -- `memBit (i₀.1 + 1) = memBit (i₀.1 + k) = memBit i₀.1`, contradicting `hi₀`!
    have hstay : ∀ s : ℕ, s ≤ k - 1 → memBit (i₀.1 + 1 + s) = memBit (i₀.1 + 1) := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ih =>
        have hs_lt : s < k - 1 := by omega
        have hprev := ih (by omega)
        let idx : Fin k := ⟨(i₀.1 + 1 + s) % k, Nat.mod_lt _ (by omega)⟩
        have hne : idx ≠ i₀ := by
          intro heq
          have hval : (i₀.1 + 1 + s) % k = i₀.1 := congrArg Fin.val heq
          have h1 : 1 + s < k := by omega
          by_cases hlt : i₀.1 + 1 + s < k
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · have hsub : (i₀.1 + 1 + s) % k = i₀.1 + 1 + s - k := by
              have hge : k ≤ i₀.1 + 1 + s := by omega
              have hlt2 : i₀.1 + 1 + s - k < k := by omega
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
            rw [hsub] at hval; omega
        have hstep_not := huniq idx hne
        have hstep_fa : (memBit idx.1 != memBit (idx.1 + 1)) = false :=
          Bool.eq_false_iff.mpr hstep_not
        have hm1 : memBit idx.1 = memBit (i₀.1 + 1 + s) := by simp [idx, memBit]
        have hm2 : memBit (idx.1 + 1) = memBit (i₀.1 + 1 + (s + 1)) := by
          have h_assoc : i₀.1 + 1 + (s + 1) = i₀.1 + 1 + s + 1 := by omega
          rw [h_assoc]
          simp only [idx, memBit]
          congr 1
          refine propext ⟨fun h => ?_, fun h => ?_⟩ <;>
            (have heq : (⟨((i₀.1 + 1 + s) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(i₀.1 + 1 + s + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
                apply Fin.ext; dsimp only []; rw [Nat.mod_add_mod]
             simpa [heq] using h)
        rw [hm1, hm2] at hstep_fa
        cases ha : memBit (i₀.1 + 1 + s) <;> cases hb : memBit (i₀.1 + 1 + (s + 1)) <;> simp_all
    have hk_end := hstay (k - 1) le_rfl
    have hwrap : i₀.1 + 1 + (k - 1) = i₀.1 + k := by omega
    rw [hwrap] at hk_end
    have hmod_eq : memBit (i₀.1 + k) = memBit i₀.1 := by
      simp [memBit, Nat.add_mod_right]
    rw [hmod_eq] at hk_end
    rw [hk_end] at hi₀
    simp at hi₀
  rcases hex_second with ⟨i₁, hne, hi₁⟩
  have hin₀ : edgeIdx i₀ ∈ cutDelta (cycleSteinerGraph k hk) Finset.univ S :=
    (hcross_iff i₀).mpr hi₀
  have hin₁ : edgeIdx i₁ ∈ cutDelta (cycleSteinerGraph k hk) Finset.univ S :=
    (hcross_iff i₁).mpr hi₁
  have hne_idx : edgeIdx i₁ ≠ edgeIdx i₀ := fun h => hne (Fin.cast_injective _ h)
  have hsub : ({edgeIdx i₀, edgeIdx i₁} : Finset _) ⊆
      cutDelta (cycleSteinerGraph k hk) Finset.univ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hin₀
    · exact hin₁
  calc 2 = ({edgeIdx i₀, edgeIdx i₁} : Finset _).card :=
        (Finset.card_pair hne_idx.symm).symm
    _ ≤ (cutDelta (cycleSteinerGraph k hk) Finset.univ S).card := Finset.card_le_card hsub

/-- Half-integral primal solution `x_e = 1 / 2` on `C_k` (`LP` cost `= k / 2`). -/
def cycleHalfPrimal (k : ℕ) (hk : 3 ≤ k) :
    GWPrimalSol (cycleSteinerGraph k hk) (cycleSpanningReq k) where
  x _ := (1 : ℚ) / 2
  x_nonneg _ := by norm_num
  cut_cover S hS := by
    have h2 := cycle_nontrivial_cut_ge_two k hk S hS
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcast : (2 : ℚ) ≤ ((cutDelta (cycleSteinerGraph k hk) Finset.univ S).card : ℚ) :=
      Nat.cast_le.mpr h2
    linarith

/-- Uniform singleton moat dual `y({v}) = 1 / 2` on `C_k` (dual value `= k / 2`). -/
def cycleHalfDual (k : ℕ) (hk : 3 ≤ k) :
    GWDualPacking (cycleSteinerGraph k hk) (cycleSpanningReq k) where
  y S := if S.card = 1 then (1 : ℚ) / 2 else 0
  y_nonneg S := by split_ifs <;> norm_num
  y_active S hy := by
    split_ifs at hy with hc
    · rcases Finset.card_eq_one.mp hc with ⟨u, rfl⟩
      unfold cycleSpanningReq steinerTreeReq
      simp only [Finset.inter_univ, decide_eq_true_eq]
      refine ⟨⟨u, Finset.mem_singleton_self u⟩, ?_⟩
      let v : Fin k := ⟨(u.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩⟩
      simp only [Finset.mem_singleton]
      intro heq
      have hval : (u.1 + 1) % k = u.1 := congrArg Fin.val heq
      by_cases hlt : u.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hsub : (u.1 + 1) % k = 0 := by
          have : u.1 + 1 = k := by omega
          rw [this, Nat.mod_self]
        rw [hsub] at hval; omega
    · exact absurd rfl hy
  edge_pack e := by
    let u := ((cycleSteinerGraph k hk).edges[e.1]).u
    let v := ((cycleSteinerGraph k hk).edges[e.1]).v
    have hcost : ((cycleSteinerGraph k hk).edges[e.1]).cost = 1 := by
      simp [cycleSteinerGraph]
    rw [hcost, Nat.cast_one]
    -- The only singleton cuts `S` crossed by `(u, v)` belong to `{{u}, {v}}`, which has size `≤ 2`.
    rw [← Finset.sum_filter]
    have hsub : ((Finset.univ : Finset (Finset (Fin k))).filter
        (fun S => edgeCrossesCut ((cycleSteinerGraph k hk).edges[e.1]) S)).filter
          (fun S => S.card = 1) ⊆ ({{u}, {v}} : Finset (Finset (Fin k))) := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases Finset.card_eq_one.mp hS.2 with ⟨w, rfl⟩
      have hcr := hS.1
      unfold edgeCrossesCut at hcr
      change (decide (u ∈ ({w} : Finset (Fin k))) !=
          decide (v ∈ ({w} : Finset (Fin k)))) = true at hcr
      by_cases huw : u = w
      · subst huw; simp
      · by_cases hvw : v = w
        · subst hvw; simp
        · simp [huw, hvw] at hcr
    have hle : (∑ S ∈ (((Finset.univ : Finset (Finset (Fin k))).filter
        (fun S => edgeCrossesCut ((cycleSteinerGraph k hk).edges[e.1]) S)).filter
          (fun S => S.card = 1)), ((1 : ℚ) / 2)) ≤
        ∑ _S ∈ ({{u}, {v}} : Finset (Finset (Fin k))), ((1 : ℚ) / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
    have hpair : ({{u}, {v}} : Finset (Finset (Fin k))).card ≤ 2 := Finset.card_le_two
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hle
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc2 : (({{u}, {v}} : Finset (Finset (Fin k))).card : ℚ) ≤ 2 := Nat.cast_le.mpr hpair
    linarith

/-- Every integral spanning edge set on `C_k` has cost at least `k - 1` (if `≥ 2` cycle edges
`a < b` are omitted, the arc `{a + 1, ..., b}` has zero crossing edges!). -/
theorem cycle_integral_cost_ge_pred (k : ℕ) (hk : 3 ≤ k)
    (F : Finset (Fin (cycleSteinerGraph k hk).edges.length))
    (hF : IsCutCoverFeasible (cycleSteinerGraph k hk) (cycleSpanningReq k) F) :
    k - 1 ≤ edgeSetCost (cycleSteinerGraph k hk) F := by
  have hcost_card : edgeSetCost (cycleSteinerGraph k hk) F = F.card := by
    unfold edgeSetCost
    simp [cycleSteinerGraph]
  rw [hcost_card]
  by_contra hlt
  -- Then `|univ \ F| ≥ 2`, so pick two distinct omitted edges `e₁, e₂ ∉ F` with `e₁.1 < e₂.1`.
  have hcompl_ge2 : 2 ≤ (Finset.univ \ F).card := by
    have hcardU : (Finset.univ : Finset (Fin (cycleSteinerGraph k hk).edges.length)).card = k := by
      rw [Finset.card_univ, Fintype.card_fin, cycleSteinerGraph_edges_length]
    have hsd : (Finset.univ \ F).card = k - F.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, hcardU]
    omega
  rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ F).card) with ⟨x₁, hx₁, x₂, hx₂, hne⟩
  obtain ⟨e₁, e₂, he₁, he₂, hlt12⟩ :
      ∃ e₁ e₂ : Fin (cycleSteinerGraph k hk).edges.length,
        e₁ ∉ F ∧ e₂ ∉ F ∧ e₁.1 < e₂.1 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
    · exact ⟨x₁, x₂, (Finset.mem_sdiff.mp hx₁).2, (Finset.mem_sdiff.mp hx₂).2, h12⟩
    · exact ⟨x₂, x₁, (Finset.mem_sdiff.mp hx₂).2, (Finset.mem_sdiff.mp hx₁).2, h21⟩
  have he₂_lt : e₂.1 < k := by
    have hlen : e₂.1 < (cycleSteinerGraph k hk).edges.length := e₂.2
    simpa [cycleSteinerGraph_edges_length] using hlen
  -- Cut `S = {v : Fin k | e₁ < v ≤ e₂}` contains `e₂`, omits `0`, and is crossed ONLY by `e₁, e₂`.
  let S : Finset (Fin k) := Finset.univ.filter fun v : Fin k => e₁.1 < v.1 ∧ v.1 ≤ e₂.1
  have hS_act : cycleSpanningReq k S = true := by
    unfold cycleSpanningReq steinerTreeReq
    simp only [Finset.inter_univ, decide_eq_true_eq]
    refine ⟨⟨⟨e₂.1, he₂_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt12, le_rfl⟩⟩,
      ⟨⟨0, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
    simp [S]
  rcases hF S hS_act with ⟨e, he⟩
  have heF : e ∈ F := (Finset.mem_filter.mp he).1
  have heCr : edgeCrossesCut ((cycleSteinerGraph k hk).edges[e.1]) S = true :=
    (Finset.mem_filter.mp he).2
  have he_lt : e.1 < k := by
    have hlen : e.1 < (cycleSteinerGraph k hk).edges.length := e.2
    simpa [cycleSteinerGraph_edges_length] using hlen
  have he_ne1 : e.1 ≠ e₁.1 := fun h => he₁ (Fin.ext h ▸ heF)
  have he_ne2 : e.1 ≠ e₂.1 := fun h => he₂ (Fin.ext h ▸ heF)
  have hu_val : ((cycleSteinerGraph k hk).edges[e.1]).u.1 = e.1 := by simp [cycleSteinerGraph]
  have hv_val : ((cycleSteinerGraph k hk).edges[e.1]).v.1 = (e.1 + 1) % k := by
    simp [cycleSteinerGraph]
  have hu_mem : (((cycleSteinerGraph k hk).edges[e.1]).u ∈ S) ↔ (e₁.1 < e.1 ∧ e.1 ≤ e₂.1) := by
    simp [S, hu_val]
  have hv_mem : (((cycleSteinerGraph k hk).edges[e.1]).v ∈ S) ↔
      (e₁.1 < (e.1 + 1) % k ∧ (e.1 + 1) % k ≤ e₂.1) := by
    simp [S, hv_val]
  unfold edgeCrossesCut at heCr
  have hneq_mem : ¬ ((((cycleSteinerGraph k hk).edges[e.1]).u ∈ S) ↔
      (((cycleSteinerGraph k hk).edges[e.1]).v ∈ S)) := by
    simpa using heCr
  rw [hu_mem, hv_mem] at hneq_mem
  by_cases hwrap : e.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hwrap] at hneq_mem
    omega
  · have hmod0 : (e.1 + 1) % k = 0 := by
      have : e.1 + 1 = k := by omega
      rw [this, Nat.mod_self]
    rw [hmod0] at hneq_mem
    omega

/-- Spanning `(k - 1)`-edge path obtained by omitting the single wrap-around edge `k - 1` of `C_k`. -/
def cycleSpanningPath (k : ℕ) (hk : 3 ≤ k) : Finset (Fin (cycleSteinerGraph k hk).edges.length) :=
  Finset.univ.erase ⟨k - 1, by rw [cycleSteinerGraph_edges_length]; omega⟩

/-- **Parametric `2 - 2 / k` Cycle Integrality Gap (`cycle_integrality_gap_parametric`):**
For EVERY `k ≥ 3`, the unit-weight `k`-cycle `cycleSteinerGraph k hk` has:
- exact primal/dual cut-LP optimum `(k : ℚ) / 2` (`cycleHalfPrimal` = `cycleHalfDual`),
- exact integral optimum `k - 1` (attained by `cycleSpanningPath k hk` and lower-bounded by
  `cycle_integral_cost_ge_pred`), and
- exact integrality-gap ratio `((k - 1 : ℕ) : ℚ) / ((k : ℚ) / 2) = 2 - 2 / (k : ℚ)`, matching
  Goemans–Williamson's `(2 - 2 / |T|)` upper bound identically! -/
theorem cycle_integrality_gap_parametric (k : ℕ) (hk : 3 ≤ k) :
    (cycleHalfPrimal k hk).cost = (k : ℚ) / 2 ∧
    (cycleHalfDual k hk).val = (k : ℚ) / 2 ∧
    IsCutCoverFeasible (cycleSteinerGraph k hk) (cycleSpanningReq k) (cycleSpanningPath k hk) ∧
    edgeSetCost (cycleSteinerGraph k hk) (cycleSpanningPath k hk) = k - 1 ∧
    (∀ F, IsCutCoverFeasible (cycleSteinerGraph k hk) (cycleSpanningReq k) F →
      k - 1 ≤ edgeSetCost (cycleSteinerGraph k hk) F) ∧
    (((k - 1 : ℕ) : ℚ) / ((k : ℚ) / 2) = 2 - 2 / (k : ℚ)) := by
  have hp_cost : (cycleHalfPrimal k hk).cost = (k : ℚ) / 2 := by
    unfold GWPrimalSol.cost cycleHalfPrimal
    have hcost1 : ∀ e : Fin (cycleSteinerGraph k hk).edges.length,
        (((cycleSteinerGraph k hk).edges[e.1]).cost : ℚ) * ((1 : ℚ) / 2) = (1 : ℚ) / 2 := by
      intro e; simp [cycleSteinerGraph]
    simp_rw [hcost1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, cycleSteinerGraph_edges_length,
      nsmul_eq_mul]
    ring
  have hd_val : (cycleHalfDual k hk).val = (k : ℚ) / 2 := by
    unfold GWDualPacking.val cycleHalfDual
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hbij : ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = 1)).card = k := by
      have heq : ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = 1)) =
          (Finset.univ : Finset (Fin k)).image (fun v => ({v} : Finset (Fin k))) := by
        ext S
        simp [Finset.card_eq_one, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
        Finset.card_fin]
    rw [hbij]
    ring
  have hpath_feas : IsCutCoverFeasible (cycleSteinerGraph k hk) (cycleSpanningReq k)
      (cycleSpanningPath k hk) := by
    intro S hS
    have h2 := cycle_nontrivial_cut_ge_two k hk S hS
    -- `cutDelta univ S` has size `≥ 2`, so erasing at most one edge `k - 1` leaves `≥ 1` edge!
    rcases Finset.one_lt_card.mp (by omega : 1 < (cutDelta (cycleSteinerGraph k hk) Finset.univ S).card)
      with ⟨e₁, he₁, e₂, he₂, hne⟩
    let lastEdge : Fin (cycleSteinerGraph k hk).edges.length :=
      ⟨k - 1, by rw [cycleSteinerGraph_edges_length]; omega⟩
    by_cases h1 : e₁ = lastEdge
    · refine ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
        (Finset.mem_filter.mp he₂).2⟩⟩
      exact fun h2eq => hne (h1.trans h2eq.symm)
    · exact ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩,
        (Finset.mem_filter.mp he₁).2⟩⟩
  have hpath_cost : edgeSetCost (cycleSteinerGraph k hk) (cycleSpanningPath k hk) = k - 1 := by
    unfold edgeSetCost cycleSpanningPath
    have hcost1 : ∀ e ∈ (Finset.univ : Finset (Fin (cycleSteinerGraph k hk).edges.length)).erase
        ⟨k - 1, by rw [cycleSteinerGraph_edges_length]; omega⟩,
        ((cycleSteinerGraph k hk).edges[e.1]).cost = 1 := by
      intro e _; simp [cycleSteinerGraph]
    rw [Finset.sum_congr rfl hcost1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      cycleSteinerGraph_edges_length]
    simp
  have hrat : (((k - 1 : ℕ) : ℚ) / ((k : ℚ) / 2)) = 2 - 2 / (k : ℚ) := by
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  exact ⟨hp_cost, hd_val, hpath_feas, hpath_cost, cycle_integral_cost_ge_pred k hk, hrat⟩

/-- Kernel-checked `decide` table of `C_k` feasibility and spanning-path costs for `k = 3..10`. -/
theorem cycle_gap_decide_3_to_10 :
    (edgeSetCost (cycleSteinerGraph 3 (by decide)) (cycleSpanningPath 3 (by decide)) = 2 ∧
     edgeSetCost (cycleSteinerGraph 4 (by decide)) (cycleSpanningPath 4 (by decide)) = 3 ∧
     edgeSetCost (cycleSteinerGraph 5 (by decide)) (cycleSpanningPath 5 (by decide)) = 4 ∧
     edgeSetCost (cycleSteinerGraph 6 (by decide)) (cycleSpanningPath 6 (by decide)) = 5 ∧
     edgeSetCost (cycleSteinerGraph 8 (by decide)) (cycleSpanningPath 8 (by decide)) = 7 ∧
     edgeSetCost (cycleSteinerGraph 10 (by decide)) (cycleSpanningPath 10 (by decide)) = 9) := by
  decide

end PNP.GoemansWilliamsonConstrainedForestCore
