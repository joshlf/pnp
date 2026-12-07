/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.Urquhart87TseitinExpResLBTheorem
import PNP.DAGResolutionWidthSize
import PNP.BSWWidthSizeAndExpanderRes
import PNP.AlekhnovichRazborovTseitinWidthLB
import PNP.AC0FregeTseitinSeparations
import PNP.GrandBarrierSynthesis

/-!
# Hard Examples for Resolution (Urquhart 1987) — Proof-Complexity Atlas

This module bridges the formalization of **Alasdair Urquhart** (*Hard examples for resolution*,
*Journal of the ACM* 34(1):209–219, 1987, `doi:10.1145/7531.8928`) across five live proof-complexity
and barrier modules in the repository:

1. **Section 1 — Exact Graph, Charge, Walk, and Semantic Isomorphism:**
   Constructs the exact definitional bijection `urqToTseitinGraph` / `tseitinToUrqGraph` between
   `Urquhart87ExpanderTseitinCore.UrqGraph` and `DAGResolutionWidthSize.TseitinGraph`, together with
   the `ZMod 2 ↔ Bool` charge/assignment translations, proving exact preservation of incident edges
   (`length_incEdges_urqToTseitinGraph`), cut boundaries (`length_cutEdges_urqToTseitinGraph`),
   vertex parities (`parityAt_urqToTseitinGraph`), odd total charges
   (`totalCharge_true_iff_isOddCharge`), graph connectedness (`isConnected_urqToTseitinGraph_iff`),
   and semantic satisfaction of Tseitin CNFs (`tseitinCNF_semantic_equiv`).
2. **Section 2 — Bridge to `PNP.BSWWidthSizeAndExpanderRes` & `PNP.DAGResolutionWidthSize`:**
   Transfers every Urquhart bounded-degree `α`-edge-expander (including our `8`-regular family) into
   the repository's Ben-Sasson–Wigderson width–size engine (`bsw_general_width_size_tradeoff`,
   `tseitin_width_ge_expansion`, `tseitin_dag_resolution_exp_lower_bound`,
   `tseitin_tree_resolution_exp_lower_bound`) and linear-size `ParityExtendedRes` engine
   (`tseitin_parity_refutation_linear`), alongside `expanderKCNF_families_exp_dagRes_lb`.
3. **Section 3 — Bidirectional Bridge to `PNP.AlekhnovichRazborovTseitinWidthLB`:**
   - **Forward:** Applies `alekhnovich_razborov_tseitin_width_eq_theta_bw` and
     `alekhnovich_razborov_tseitin_width_eq_theta_tw` to every Urquhart expander `G`, extracting
     linear lower bounds on `branchWidth` and `treeWidth` (`urquhart87_expander_linear_bw_tw`).
   - **Reverse:** Proves `HasEdgeExpansion` (`α = 1 / 31`), `IsBoundedDeg 22`, and `IsConnected` for
     the deterministic explicit graph `simpleGraphToTseitin (explicitMGTGraph n)` (`n ≥ 64`),
     allowing Urquhart (1987)'s `urquhart87_expander_tseitin_exp_res_lb` to fire directly on
     `explicitMGTGraph n` alongside `explicit_mgt_tseitin_dagRes_exp_lb`.
4. **Section 4 — Four-Tier Tseitin Separation Hierarchy (`PNP.AC0FregeTseitinSeparations`):**
   Unites general DAG Resolution (`2^{Ω(n)}`, Urquhart 1987), `AC⁰`-Frege (`2^{Ω(n^{1/5^{d+5}})}`),
   `AC⁰[2]`-Frege (polynomial depth-`6` refutations and strict `p`-domination over `AC⁰`-Frege),
   and `𝔽₂`-linear / parity-extended Resolution (`O(n)` steps) in one theorem
   (`urquhart87_tseitin_four_tier_separation`).
5. **Section 5 — Proof-Complexity & Complexity-Barrier Atlas (`PNP.GrandBarrierSynthesis`):**
   Situates Urquhart (1987) alongside `DAGResolutionWidthSize.h9_chokepoint3_resolution_vs_frege_barrier`,
   the choice-free constructive separations (`unconditional_constructive_separations_choice_free`),
   and the four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Honest Scope & Attribution

- **Constant-degree expander existence vs. explicit spectral Ramanujan expanders:**
  `Urquhart87TseitinExpResLBTheorem.urquhart87_exists_linear_expander_family` establishes the
  existence of connected `8`-regular linear edge-expanders (`HasEdgeExpansion G (1 / 80)`) for all
  `m ≥ 80` via finite permutation counting (Pinsker 1973 / Urquhart 1987). That probabilistic /
  counting existence proof is distinct from explicit algebraic/spectral Ramanujan constructions
  (Margulis 1973, Gabber–Galil 1981, Lubotzky–Phillips–Sarnak 1988). For explicit LPS Ramanujan
  expanders in Lean 4, see the external formalization `xliu2022/LPS1988Ramanujan-Lean`. Within this
  repository, `explicitMGTGraph n` (from `PNP.GraphOrderingPrincipleCore` and
  `PNP.AlekhnovichRazborovTseitinWidthLB`) supplies a deterministic bounded-degree (`≤ 22`) vertex
  expander built from canonical permutations plus an `n`-cycle; Section 3 verifies that our Urquhart
  (1987) theorem applies directly to `explicitMGTGraph n` as well.
- **Urquhart (1987) vs. Ben-Sasson–Wigderson (2001):**
  Urquhart (1987) established the exponential general DAG Resolution lower bound on constant-degree
  expander Tseitin tautologies using balanced forcing subsets, critical truth assignments, and
  edge-boundary expansion. Ben-Sasson–Wigderson (2001) later abstracted the general width-to-size
  tradeoff for arbitrary CNFs. Both frameworks are formally connected on identical graphs in
  Section 2.
- **Related Lean 4 Formalizations:** Independent Tseitin Resolution lower-bound formalizations
  exist in `cslib-frontier`, `SATurday`, `mcmorrod-web`, and `Quantyra`; this chain focuses on
  Urquhart (1987)'s direct critical-assignment balanced-clause forcing measure, unconditional
  `8`-regular expander existence, and bidirectional bridges into this repository's proof-complexity
  atlas.

## References

- Alasdair Urquhart (1987), *Hard examples for resolution*, J. ACM 34(1):209–219,
  `doi:10.1145/7531.8928`.
- Eli Ben-Sasson & Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2):149–169, `doi:10.1145/375827.375835`.
- Michael Alekhnovich & Alexander A. Razborov (2002 / 2011), *Satisfiability, branch-width and
  Tseitin tautologies*, Comput. Complex. 20(4):649–678, `doi:10.1007/s00037-011-0033-1`.
- Alexander Lubotzky, Ralph Phillips & Peter Sarnak (1988), *Ramanujan graphs*,
  Combinatorica 8(3):261–277, `doi:10.1007/BF02126799`.
-/

set_option autoImplicit false

namespace PNP.HardExamplesResolutionUrquhart87Atlas

open PNP.Urquhart87ExpanderTseitinCore
open PNP.Urquhart87ResolutionClauseWidthCore
open PNP.Urquhart87TseitinExpResLBTheorem

private abbrev DAGResTseitinGraph := PNP.DAGResolutionWidthSize.TseitinGraph

/-! ## Section 1: Exact Graph, Charge, Walk, and Semantic Isomorphism -/

/-- Convert a `UrqGraph` into a `PNP.DAGResolutionWidthSize.TseitinGraph` preserving all fields
definitionally. -/
abbrev urqToTseitinGraph (G : UrqGraph) : PNP.DAGResolutionWidthSize.TseitinGraph where
  numV := G.numV
  numE := G.numE
  endpoints := G.endpoints
  no_self_loop := G.no_loop

/-- Convert a `PNP.DAGResolutionWidthSize.TseitinGraph` into a `UrqGraph` preserving all fields
definitionally. -/
abbrev tseitinToUrqGraph (G : PNP.DAGResolutionWidthSize.TseitinGraph) : UrqGraph where
  numV := G.numV
  numE := G.numE
  endpoints := G.endpoints
  no_loop := G.no_self_loop

/-- `tseitinToUrqGraph` is a strict left inverse of `urqToTseitinGraph`. -/
theorem tseitinToUrqGraph_urqToTseitinGraph (G : UrqGraph) :
    tseitinToUrqGraph (urqToTseitinGraph G) = G := rfl

/-- `urqToTseitinGraph` is a strict left inverse of `tseitinToUrqGraph`. -/
theorem urqToTseitinGraph_tseitinToUrqGraph (G : PNP.DAGResolutionWidthSize.TseitinGraph) :
    urqToTseitinGraph (tseitinToUrqGraph G) = G := rfl

/-- Translate `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

/-- Translate `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- `zmod2ToBool ∘ boolToZMod2 = id`. -/
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

/-- `boolToZMod2 ∘ zmod2ToBool = id`. -/
theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  revert x; decide

/-- `zmod2ToBool` is injective. -/
theorem zmod2ToBool_injective {x y : ZMod 2} (h : zmod2ToBool x = zmod2ToBool y) : x = y := by
  have h1 := congrArg boolToZMod2 h
  rwa [boolToZMod2_zmod2ToBool, boolToZMod2_zmod2ToBool] at h1

/-- `zmod2ToBool` is a group homomorphism from `(ZMod 2, +)` to `(Bool, xor)`. -/
theorem zmod2ToBool_add (x y : ZMod 2) :
    zmod2ToBool (x + y) = xor (zmod2ToBool x) (zmod2ToBool y) := by
  revert x y; decide

/-- Translate a `ZMod 2` vertex charge function into a Boolean vertex charge function. -/
def chargeToBool {n : ℕ} (σ : VertexCharge n) : Fin n → Bool :=
  fun v => zmod2ToBool (σ v)

/-- Translate a Boolean vertex charge function into a `ZMod 2` vertex charge function. -/
def boolToCharge {n : ℕ} (χ : Fin n → Bool) : VertexCharge n :=
  fun v => boolToZMod2 (χ v)

/-- Translate a `ZMod 2` edge assignment into a `PNP.FiniteSearch.Assignment`. -/
def assignToBool {m : ℕ} (α : EdgeAssign m) : PNP.FiniteSearch.Assignment m :=
  fun e => zmod2ToBool (α e)

/-- Translate a `PNP.FiniteSearch.Assignment` into a `ZMod 2` edge assignment. -/
def boolToAssign {m : ℕ} (a : PNP.FiniteSearch.Assignment m) : EdgeAssign m :=
  fun e => boolToZMod2 (a e)

private theorem memBool_eq_true_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    PNP.DAGResolutionWidthSize.memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [PNP.DAGResolutionWidthSize.memBool]
  | cons y ys ih =>
      simp only [PNP.DAGResolutionWidthSize.memBool, List.any_cons, Bool.or_eq_true,
        decide_eq_true_eq, List.mem_cons]
      exact or_congr Iff.rfl ih

private theorem xorList_eq_zmod2ToBool_sum {α : Type} [DecidableEq α]
    (f : α → ZMod 2) : ∀ (l : List α), l.Nodup →
    PNP.DAGResolutionWidthSize.xorList (fun x => zmod2ToBool (f x)) l =
      zmod2ToBool (∑ x ∈ l.toFinset, f x)
  | [], _ => by
      simp [PNP.DAGResolutionWidthSize.xorList, zmod2ToBool]
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      obtain ⟨hx_not, hxs_nd⟩ := hnd
      have hx_not_fin : x ∉ xs.toFinset := by
        simpa [List.mem_toFinset] using hx_not
      simp only [PNP.DAGResolutionWidthSize.xorList, List.toFinset_cons]
      rw [Finset.sum_insert hx_not_fin, zmod2ToBool_add, xorList_eq_zmod2ToBool_sum f xs hxs_nd]

/-- `DAGResolutionWidthSize.incEdges` converts to `UrqGraph.incEdges` via `.toFinset`. -/
theorem toFinset_incEdges_urqToTseitinGraph (G : UrqGraph) (v : Fin G.numV) :
    (PNP.DAGResolutionWidthSize.incEdges (urqToTseitinGraph G) v).toFinset = G.incEdges v := by
  ext e
  rw [List.mem_toFinset, UrqGraph.mem_incEdges]
  dsimp only [PNP.DAGResolutionWidthSize.incEdges, urqToTseitinGraph]
  rw [List.mem_filter]
  simp [List.mem_finRange]

/-- `DAGResolutionWidthSize.incEdges` has length equal to `UrqGraph.degree`. -/
theorem length_incEdges_urqToTseitinGraph (G : UrqGraph) (v : Fin G.numV) :
    (PNP.DAGResolutionWidthSize.incEdges (urqToTseitinGraph G) v).length = G.degree v := by
  have hnd : (PNP.DAGResolutionWidthSize.incEdges (urqToTseitinGraph G) v).Nodup :=
    (List.nodup_finRange G.numE).filter _
  rw [← List.toFinset_card_of_nodup hnd, toFinset_incEdges_urqToTseitinGraph]
  rfl

/-- Bounded degree `G.IsBoundedDeg d` is equivalent to `TseitinHasMaxDeg (urqToTseitinGraph G) d`. -/
theorem tseitinHasMaxDeg_iff_isBoundedDeg (G : UrqGraph) (d : ℕ) :
    PNP.GraphBranchWidthAndTreeWidthCore.TseitinHasMaxDeg (urqToTseitinGraph G) d ↔
      G.IsBoundedDeg d := by
  constructor
  · intro h v; rw [← length_incEdges_urqToTseitinGraph G v]; exact h v
  · intro h v; rw [length_incEdges_urqToTseitinGraph G v]; exact h v

/-- `DAGResolutionWidthSize.cutEdges` converts to `UrqGraph.edgeBoundary` via `.toFinset`. -/
theorem toFinset_cutEdges_urqToTseitinGraph (G : UrqGraph) (S : List (Fin G.numV)) :
    (PNP.DAGResolutionWidthSize.cutEdges (urqToTseitinGraph G) S).toFinset =
      G.edgeBoundary S.toFinset := by
  ext e
  rw [List.mem_toFinset, UrqGraph.mem_edgeBoundary]
  dsimp only [PNP.DAGResolutionWidthSize.cutEdges, urqToTseitinGraph]
  rw [List.mem_filter]
  have h1 : PNP.DAGResolutionWidthSize.memBool (G.endpoints e).1 S = true ↔
      (G.endpoints e).1 ∈ S.toFinset := by
    rw [memBool_eq_true_iff, List.mem_toFinset]
  have h2 : PNP.DAGResolutionWidthSize.memBool (G.endpoints e).2 S = true ↔
      (G.endpoints e).2 ∈ S.toFinset := by
    rw [memBool_eq_true_iff, List.mem_toFinset]
  constructor
  · rintro ⟨_, hxor⟩
    cases hb1 : PNP.DAGResolutionWidthSize.memBool (G.endpoints e).1 S <;>
      cases hb2 : PNP.DAGResolutionWidthSize.memBool (G.endpoints e).2 S
    · simp [hb1, hb2] at hxor
    · right
      exact ⟨fun hm => (by have := h1.mpr hm; rw [hb1] at this; cases this), h2.mp hb2⟩
    · left
      exact ⟨h1.mp hb1, fun hm => (by have := h2.mpr hm; rw [hb2] at this; cases this)⟩
    · simp [hb1, hb2] at hxor
  · rintro (⟨hm1, hm2⟩ | ⟨hm1, hm2⟩)
    · refine ⟨List.mem_finRange e, ?_⟩
      have hb1 : PNP.DAGResolutionWidthSize.memBool (G.endpoints e).1 S = true := h1.mpr hm1
      have hb2 : PNP.DAGResolutionWidthSize.memBool (G.endpoints e).2 S = false := by
        cases hc : PNP.DAGResolutionWidthSize.memBool (G.endpoints e).2 S
        · rfl
        · exact absurd (h2.mp hc) hm2
      simp [hb1, hb2]
    · refine ⟨List.mem_finRange e, ?_⟩
      have hb1 : PNP.DAGResolutionWidthSize.memBool (G.endpoints e).1 S = false := by
        cases hc : PNP.DAGResolutionWidthSize.memBool (G.endpoints e).1 S
        · rfl
        · exact absurd (h1.mp hc) hm1
      have hb2 : PNP.DAGResolutionWidthSize.memBool (G.endpoints e).2 S = true := h2.mpr hm2
      simp [hb1, hb2]

/-- `DAGResolutionWidthSize.cutEdges` has length equal to `(G.edgeBoundary S.toFinset).card`. -/
theorem length_cutEdges_urqToTseitinGraph (G : UrqGraph) (S : List (Fin G.numV)) :
    (PNP.DAGResolutionWidthSize.cutEdges (urqToTseitinGraph G) S).length =
      (G.edgeBoundary S.toFinset).card := by
  have hnd : (PNP.DAGResolutionWidthSize.cutEdges (urqToTseitinGraph G) S).Nodup :=
    (List.nodup_finRange G.numE).filter _
  rw [← List.toFinset_card_of_nodup hnd, toFinset_cutEdges_urqToTseitinGraph]

/-- Total Boolean charge of `urqToTseitinGraph G` equals `zmod2ToBool (totalCharge G σ)`. -/
theorem totalCharge_urqToTseitinGraph (G : UrqGraph) (σ : VertexCharge G.numV) :
    PNP.DAGResolutionWidthSize.totalCharge (urqToTseitinGraph G) (chargeToBool σ) =
      zmod2ToBool (totalCharge G σ) := by
  change PNP.DAGResolutionWidthSize.xorList (fun v => zmod2ToBool (σ v)) (List.finRange G.numV) =
    zmod2ToBool (∑ v : Fin G.numV, σ v)
  rw [xorList_eq_zmod2ToBool_sum σ (List.finRange G.numV) (List.nodup_finRange G.numV)]
  have huniv : (List.finRange G.numV).toFinset = (Finset.univ : Finset (Fin G.numV)) := by
    ext v; simp
  rw [huniv]

/-- Boolean odd total charge holds if and only if `IsOddCharge G σ`. -/
theorem totalCharge_true_iff_isOddCharge (G : UrqGraph) (σ : VertexCharge G.numV) :
    PNP.DAGResolutionWidthSize.totalCharge (urqToTseitinGraph G) (chargeToBool σ) = true ↔
      IsOddCharge G σ := by
  rw [totalCharge_urqToTseitinGraph, zmod2ToBool, decide_eq_true_eq]
  rfl

/-- Vertex parity `DAGResolutionWidthSize.parityAt` equals `zmod2ToBool (vertexParity G α v)`. -/
theorem parityAt_urqToTseitinGraph (G : UrqGraph) (v : Fin G.numV) (α : EdgeAssign G.numE) :
    PNP.DAGResolutionWidthSize.parityAt (urqToTseitinGraph G) v (assignToBool α) =
      zmod2ToBool (vertexParity G α v) := by
  change PNP.DAGResolutionWidthSize.xorList (fun e => zmod2ToBool (α e))
      (PNP.DAGResolutionWidthSize.incEdges (urqToTseitinGraph G) v) =
    zmod2ToBool (∑ e ∈ G.incEdges v, α e)
  have hnd : (PNP.DAGResolutionWidthSize.incEdges (urqToTseitinGraph G) v).Nodup :=
    (List.nodup_finRange G.numE).filter _
  rw [xorList_eq_zmod2ToBool_sum α _ hnd, toFinset_incEdges_urqToTseitinGraph]

/-- **Exact Tseitin CNF Semantic Equivalence:** an edge assignment `α` satisfies
`Urquhart87ExpanderTseitinCore.tseitinCNF G σ` if and only if `assignToBool α` satisfies
`DAGResolutionWidthSize.tseitinCNF (urqToTseitinGraph G) (chargeToBool σ)`. -/
theorem tseitinCNF_semantic_equiv (G : UrqGraph) (σ : VertexCharge G.numV)
    (α : EdgeAssign G.numE) :
    (tseitinCNF G σ).eval α ↔
      (PNP.DAGResolutionWidthSize.tseitinCNF (urqToTseitinGraph G) (chargeToBool σ)).eval
        (assignToBool α) = true := by
  rw [tseitinCNF_eval_iff, PNP.DAGResolutionWidthSize.tseitinCNF_eval_iff]
  constructor
  · intro h v
    rw [parityAt_urqToTseitinGraph, h v]; rfl
  · intro h v
    have hv := h v
    rw [parityAt_urqToTseitinGraph] at hv
    exact zmod2ToBool_injective hv

private theorem walk_of_edgeWalk {G : UrqGraph} {u v : Fin G.numV} (p : EdgeWalk G u v) :
    PNP.DAGResolutionWidthSize.Walk (urqToTseitinGraph G) u v := by
  induction p with
  | nil x => exact PNP.DAGResolutionWidthSize.Walk.nil (G := urqToTseitinGraph G) x
  | @cons a w b e he _ ih =>
      refine PNP.DAGResolutionWidthSize.Walk.step (G := urqToTseitinGraph G) e ?_ ih
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Prod.ext h1 h2
      · right; exact Prod.ext h1 h2

private theorem nonempty_edgeWalk_of_walk {G : UrqGraph}
    {u v : Fin (urqToTseitinGraph G).numV}
    (w : PNP.DAGResolutionWidthSize.Walk (urqToTseitinGraph G) u v) :
    Nonempty (EdgeWalk G u v) := by
  induction w with
  | nil x => exact ⟨.nil x⟩
  | @step a m b e he _ ih =>
      obtain ⟨rest⟩ := ih
      refine ⟨.cons e ?_ rest⟩
      rcases he with h | h
      · left; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · right; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **Exact Connectedness Equivalence:** `urqToTseitinGraph G` is connected in
`PNP.DAGResolutionWidthSize` if and only if `G.IsConnected`. -/
theorem isConnected_urqToTseitinGraph_iff (G : UrqGraph) :
    PNP.DAGResolutionWidthSize.IsConnected (urqToTseitinGraph G) ↔ G.IsConnected := by
  constructor
  · intro h u v; exact nonempty_edgeWalk_of_walk (h u v)
  · intro h u v; obtain ⟨p⟩ := h u v; exact walk_of_edgeWalk p

/-! ## Section 2: Bridge to `PNP.BSWWidthSizeAndExpanderRes` & `PNP.DAGResolutionWidthSize` -/

/-- Every `α`-edge-expander (`0 ≤ α`) satisfies the `DAGResolutionWidthSize` balanced-cut
hypothesis with threshold `E_exp := ⌊α · |V| / 3⌋`. -/
theorem hasEdgeExpansion_cutEdges_lb (G : UrqGraph) {α : ℝ} (hα : 0 ≤ α)
    (hexp : HasEdgeExpansion G α) (E_exp : ℕ) (hE : (E_exp : ℝ) ≤ α * (G.numV : ℝ) / 3) :
    ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length → S.length ≤ 2 * G.numV / 3 →
      E_exp ≤ (PNP.DAGResolutionWidthSize.cutEdges (urqToTseitinGraph G) S).length := by
  intro S hnd hlo hhi
  rw [length_cutEdges_urqToTseitinGraph]
  have hcard : S.toFinset.card = S.length := List.toFinset_card_of_nodup hnd
  have hbound : α * (G.numV : ℝ) / 3 ≤ ((G.edgeBoundary S.toFinset).card : ℝ) := by
    by_cases hhalf : 2 * S.toFinset.card ≤ G.numV
    · have h1 := hexp S.toFinset hhalf
      have h3 : G.numV ≤ 3 * S.toFinset.card := by omega
      have h3r : (G.numV : ℝ) ≤ 3 * (S.toFinset.card : ℝ) := by exact_mod_cast h3
      nlinarith
    · have hle : S.toFinset.card ≤ G.numV := by
        simpa using Finset.card_le_univ S.toFinset
      have hcc : S.toFinsetᶜ.card = G.numV - S.toFinset.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hhalf' : 2 * S.toFinsetᶜ.card ≤ G.numV := by omega
      have h1 := hexp S.toFinsetᶜ hhalf'
      rw [G.edgeBoundary_compl] at h1
      have h3 : G.numV ≤ 3 * S.toFinsetᶜ.card := by omega
      have h3r : (G.numV : ℝ) ≤ 3 * (S.toFinsetᶜ.card : ℝ) := by exact_mod_cast h3
      nlinarith
  have hreal : (E_exp : ℝ) ≤ ((G.edgeBoundary S.toFinset).card : ℝ) := le_trans hE hbound
  exact_mod_cast hreal

private theorem floor_nat_div (a b : ℕ) (hb : 0 < b) :
    Nat.floor ((a : ℝ) / (b : ℝ)) = a / b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hb_pos]
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_lt_iff₀ hb_pos]
    have hlt : a < (a / b + 1) * b := by
      have := Nat.div_add_mod a b
      have := Nat.mod_lt a hb
      nlinarith
    exact_mod_cast hlt

/-- **Urquhart (1987) → Ben-Sasson–Wigderson (2001) & `ParityExtendedRes` Bridge:**
On any connected bounded-degree (`≤ d`, `1 ≤ d`) `α`-edge-expander (`0 < α`) `G` on `n ≥ 3`
vertices with odd charge `σ`, letting `G_T := urqToTseitinGraph G`, `χ := chargeToBool σ`, and
`E_exp := Nat.floor (α * n / 3)`:
1. Every general DAG Resolution refutation in the repository's `DAGResolutionWidthSize` / `BSW`
   framework has width `≥ E_exp` and size `≥ 2 ^ ((E_exp - d)^2 / (8 * G.numE))`, and
   `E_exp ≤ BSW.minDAGResWidth (tseitinCNF G_T χ)`.
2. Every `TreeResProof` has leaves and size `≥ 2 ^ (E_exp - d)`.
3. The general BSW size–width tradeoff applies with initial clause width `≤ d`.
4. Contrastingly, `ParityExtendedRes` refutes `tseitinCNF G_T χ` in `≤ 2 * n + 1` steps. -/
theorem urquhart87_expander_bsw_width_size_bridge (G : UrqGraph) (hconn : G.IsConnected)
    (hn : 3 ≤ G.numV) {d : ℕ} (hdeg : G.IsBoundedDeg d)
    {α : ℝ} (hα : 0 ≤ α) (hexp : HasEdgeExpansion G α)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ) :
    let G_T := urqToTseitinGraph G
    let χ := chargeToBool σ
    let F := PNP.DAGResolutionWidthSize.tseitinCNF G_T χ
    let E_exp := Nat.floor (α * (G.numV : ℝ) / 3)
    PNP.DAGResolutionWidthSize.cnfWidth F ≤ d ∧
    E_exp ≤ PNP.BSWWidthSizeAndExpanderRes.minDAGResWidth F ∧
    (∀ π : PNP.DAGResolutionWidthSize.DAGResProof F,
      E_exp ≤ π.width ∧ 2 ^ ((E_exp - d) ^ 2 / (8 * G.numE)) ≤ π.size) ∧
    (∀ t : PNP.PigeonholeTreeResolution.TreeResProof F,
      2 ^ (E_exp - d) ≤ t.tree.leaves ∧ 2 ^ (E_exp - d) ≤ t.tree.size) ∧
    (∃ p : PNP.DAGResolutionWidthSize.ParityExtendedResProof F,
      p.size ≤ 2 * G.numV + 1) := by
  intro G_T χ F E_exp
  have hconnT : PNP.DAGResolutionWidthSize.IsConnected G_T :=
    (isConnected_urqToTseitinGraph_iff G).mpr hconn
  have hoddT : PNP.DAGResolutionWidthSize.totalCharge G_T χ = true :=
    (totalCharge_true_iff_isOddCharge G σ).mpr hodd
  have hdegT : PNP.GraphBranchWidthAndTreeWidthCore.TseitinHasMaxDeg G_T d :=
    (tseitinHasMaxDeg_iff_isBoundedDeg G d).mpr hdeg
  have hE_le : (E_exp : ℝ) ≤ α * (G.numV : ℝ) / 3 :=
    Nat.floor_le (by positivity)
  have hcut : ∀ S : List (Fin G_T.numV), S.Nodup → G_T.numV / 3 < S.length →
      S.length ≤ 2 * G_T.numV / 3 →
      E_exp ≤ (PNP.DAGResolutionWidthSize.cutEdges G_T S).length :=
    hasEdgeExpansion_cutEdges_lb G hα hexp E_exp hE_le
  have hcnfW : PNP.DAGResolutionWidthSize.cnfWidth F ≤ d :=
    PNP.DAGResolutionWidthSize.tseitinCNF_width_le G_T χ d hdegT
  have hdag_w : ∀ π : PNP.DAGResolutionWidthSize.DAGResProof F, E_exp ≤ π.width :=
    fun π => PNP.DAGResolutionWidthSize.tseitin_width_ge_expansion G_T χ hconnT hoddT hn E_exp hcut π
  have hdag_s : ∀ π : PNP.DAGResolutionWidthSize.DAGResProof F,
      2 ^ ((E_exp - d) ^ 2 / (8 * G.numE)) ≤ π.size :=
    fun π => PNP.DAGResolutionWidthSize.tseitin_dag_resolution_exp_lower_bound
      G_T χ hconnT hoddT hn d E_exp hdegT hcut π
  have htree_s : ∀ t : PNP.PigeonholeTreeResolution.TreeResProof F,
      2 ^ (E_exp - d) ≤ t.tree.leaves ∧ 2 ^ (E_exp - d) ≤ t.tree.size :=
    fun t => PNP.DAGResolutionWidthSize.tseitin_tree_resolution_exp_lower_bound
      G_T χ hconnT hoddT hn d E_exp hdegT hcut t
  -- Establish `Nonempty (DAGResProof F)` from Alekhnovich–Razborov upper bound to get `E_exp ≤ minDAGResWidth F`.
  obtain ⟨_, ⟨π₀, _, _⟩⟩ :=
    PNP.AlekhnovichRazborovTseitinWidthLB.alekhnovich_razborov_tseitin_width_eq_theta_bw
      G_T χ hconnT hoddT hdegT
  have hminW : E_exp ≤ PNP.BSWWidthSizeAndExpanderRes.minDAGResWidth F := by
    classical
    have hex : ∃ w : ℕ, ∃ π : PNP.DAGResolutionWidthSize.DAGResProof F, π.width = w :=
      ⟨π₀.width, π₀, rfl⟩
    dsimp only [PNP.BSWWidthSizeAndExpanderRes.minDAGResWidth]
    simp only [hex, ↓reduceDIte]
    obtain ⟨πStar, hπStar⟩ := Nat.find_spec hex
    rw [← hπStar]
    exact hdag_w πStar
  have hpar : ∃ p : PNP.DAGResolutionWidthSize.ParityExtendedResProof F,
      p.size ≤ 2 * G.numV + 1 :=
    PNP.DAGResolutionWidthSize.tseitin_parity_refutation_linear G_T χ hoddT
  exact ⟨hcnfW, hminW, fun π => ⟨hdag_w π, hdag_s π⟩, htree_s, hpar⟩

/-- **Urquhart (1987) `8`-Regular Expander Family Unified with BSW (2001):**
For every `m ≥ 7372800` (`n = 2 * m`), there exists a single connected `8`-regular graph `G` and
odd charge `σ` simultaneously witnessing:
1. Urquhart (1987)'s `ResProof` width `≥ n / 240` and size `≥ 2 ^ (n / 14745600)`.
2. BSW / `DAGResolutionWidthSize` `minDAGResWidth ≥ n / 240`, `DAGResProof` size
   `≥ 2 ^ ((n / 240 - 8)^2 / (32 * n))`, and `TreeResProof` size `≥ 2 ^ (n / 240 - 8)`.
3. Linear-size refutations in both `Res(⊕)` (`2 * n - 1` steps) and `ParityExtendedRes`
   (`≤ 2 * n + 1` steps).
4. Paired with `BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb` for `k`-CNF
   expander formulas (`expanderMod2CNF`, `expanderMod3CNF`, `universalExpanderKCNF`). -/
theorem urquhart87_vs_bsw_expander_families_bridge :
    (∀ (m : ℕ), 7372800 ≤ m →
      ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
        let G_T := urqToTseitinGraph G
        let F := PNP.DAGResolutionWidthSize.tseitinCNF G_T (chargeToBool σ)
        G.numV = 2 * m ∧ G.numE = 8 * m ∧ G.IsRegular 8 ∧
        (∀ π : ResProof (tseitinCNF G σ),
          (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧
          (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ)) ∧
        G.numV / 240 ≤ PNP.BSWWidthSizeAndExpanderRes.minDAGResWidth F ∧
        (∀ π : PNP.DAGResolutionWidthSize.DAGResProof F,
          G.numV / 240 ≤ π.width ∧
          2 ^ ((G.numV / 240 - 8) ^ 2 / (32 * G.numV)) ≤ π.size) ∧
        (∀ t : PNP.PigeonholeTreeResolution.TreeResProof F,
          2 ^ (G.numV / 240 - 8) ≤ t.tree.size) ∧
        (∃ p₁ : LinearResProof G σ, p₁.size = 2 * G.numV - 1) ∧
        (∃ p₂ : PNP.DAGResolutionWidthSize.ParityExtendedResProof F,
          p₂.size ≤ 2 * G.numV + 1)) ∧
    (∃ C : ℕ, 1 ≤ C ∧ ∀ (n : ℕ), C ≤ n →
      (∀ π : PNP.DAGResolutionWidthSize.DAGResProof
          (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : PNP.DAGResolutionWidthSize.DAGResProof
          (PNP.BoundaryExpanderKCNFCore.expanderMod3CNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : PNP.DAGResolutionWidthSize.DAGResProof
          (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size)) := by
  refine ⟨fun m hm => ?_, PNP.BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb⟩
  obtain ⟨G, hV, hE, hreg, hconn, hexp⟩ := urquhart87_exists_linear_expander_family m (by omega)
  have hnpos : 0 < G.numV := by omega
  let σ := canonicalOddCharge G.numV hnpos
  have hodd : IsOddCharge G σ := canonicalOddCharge_isOdd G hnpos
  have hfloor : Nat.floor ((1 / 80 : ℝ) * (G.numV : ℝ) / 3) = G.numV / 240 := by
    have hEq : (1 / 80 : ℝ) * (G.numV : ℝ) / 3 = (G.numV : ℝ) / (240 : ℝ) := by ring
    rw [hEq]
    exact floor_nat_div G.numV 240 (by omega)
  have hbsw := urquhart87_expander_bsw_width_size_bridge G hconn (by omega) hreg.isBoundedDeg
    (α := (1 / 80 : ℝ)) (by norm_num) hexp σ hodd
  dsimp only at hbsw
  rw [hfloor] at hbsw
  have h8E : 8 * G.numE = 32 * G.numV := by omega
  rw [h8E] at hbsw
  obtain ⟨_, hminW, hdag, htree, hpar⟩ := hbsw
  obtain ⟨p₁, hp₁⟩ := urquhart87_gaussian_elim_linear_refutation G (by omega) σ hodd
  refine ⟨G, σ, hV, hE, hreg, fun π => ?_, hminW, hdag, fun t => (htree t).2, ⟨p₁, hp₁⟩, hpar⟩
  have hmain := urquhart87_expander_tseitin_exp_res_lb G hconn (by omega) (d := 8) (by omega)
    hreg.isBoundedDeg (α := (1 / 80 : ℝ)) (by norm_num) hexp σ hodd π
  have hVreal : (14745600 : ℝ) ≤ (G.numV : ℝ) := by
    have : 14745600 ≤ G.numV := by omega
    exact_mod_cast this
  refine ⟨by linarith [hmain.1], ?_⟩
  have hs := hmain.2 (by push_cast; linarith) (by linarith)
  have hexp_eq :
      ((1 / 80 : ℝ) ^ 2 / (288 * (8 : ℕ))) * (G.numV : ℝ) = (G.numV : ℝ) / 14745600 := by
    push_cast; ring
  rwa [hexp_eq] at hs

/-! ## Section 3: Bidirectional Bridge to `PNP.AlekhnovichRazborovTseitinWidthLB` -/

/-- **Forward Bridge — Urquhart Expanders Have Linear Branch-Width & Treewidth:**
Combining Urquhart's expansion width lower bound with `alekhnovich_razborov_tseitin_width_eq_theta_bw`
and `alekhnovich_razborov_tseitin_width_eq_theta_tw` proves that every connected `d`-bounded-degree
`α`-edge-expander `G` (`n ≥ 3`, `1 ≤ d`, `0 ≤ α`) with odd charge `σ` satisfies:
1. Full Alekhnovich–Razborov `Θ(bw(G))` and `Θ(tw(G))` width equivalences on `urqToTseitinGraph G`.
2. Linear structural lower bounds on `branchWidth` and `treeWidth`:
   `⌊α · n / 3⌋ ≤ max (3 * (d * max 1 (branchWidth H)) / 2) d` and
   `⌊α · n / 3⌋ ≤ max (3 * (d * max 1 (treeWidth H + 1)) / 2) d`,
   where `H := tseitinToHypergraph (urqToTseitinGraph G)`. -/
theorem urquhart87_expander_linear_bw_tw (G : UrqGraph) (hconn : G.IsConnected)
    (hn : 3 ≤ G.numV) {d : ℕ} (hdeg : G.IsBoundedDeg d)
    {α : ℝ} (hα : 0 ≤ α) (hexp : HasEdgeExpansion G α)
    (σ : VertexCharge G.numV) (hodd : IsOddCharge G σ) :
    let G_T := urqToTseitinGraph G
    let H := PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph G_T
    let χ := chargeToBool σ
    let F := PNP.DAGResolutionWidthSize.tseitinCNF G_T χ
    let E_exp := Nat.floor (α * (G.numV : ℝ) / 3)
    (∀ π : PNP.DAGResolutionWidthSize.DAGResProof F,
      PNP.GraphBranchWidthAndTreeWidthCore.branchWidth H ≤ 3 * π.width ∧
      PNP.GraphBranchWidthAndTreeWidthCore.carvingWidth G_T ≤ 3 * π.width ∧
      PNP.GraphBranchWidthAndTreeWidthCore.treeWidth H ≤ max 1 (9 * π.width / 2)) ∧
    E_exp ≤ max (3 * (d * max 1 (PNP.GraphBranchWidthAndTreeWidthCore.branchWidth H)) / 2) d ∧
    E_exp ≤ max (3 * (d * max 1 (PNP.GraphBranchWidthAndTreeWidthCore.treeWidth H + 1)) / 2) d := by
  intro G_T H χ F E_exp
  have hconnT : PNP.DAGResolutionWidthSize.IsConnected G_T :=
    (isConnected_urqToTseitinGraph_iff G).mpr hconn
  have hoddT : PNP.DAGResolutionWidthSize.totalCharge G_T χ = true :=
    (totalCharge_true_iff_isOddCharge G σ).mpr hodd
  have hdegT : PNP.GraphBranchWidthAndTreeWidthCore.TseitinHasMaxDeg G_T d :=
    (tseitinHasMaxDeg_iff_isBoundedDeg G d).mpr hdeg
  have hbsw := urquhart87_expander_bsw_width_size_bridge G hconn hn hdeg hα hexp σ hodd
  dsimp only at hbsw
  have hdag_w : ∀ π : PNP.DAGResolutionWidthSize.DAGResProof F, E_exp ≤ π.width :=
    fun π => (hbsw.2.2.1 π).1
  obtain ⟨hbw_lb, ⟨π_bw, hπ_bw_w, _⟩⟩ :=
    PNP.AlekhnovichRazborovTseitinWidthLB.alekhnovich_razborov_tseitin_width_eq_theta_bw
      G_T χ hconnT hoddT hdegT
  obtain ⟨htw_lb, ⟨π_tw, hπ_tw_w, _⟩⟩ :=
    PNP.AlekhnovichRazborovTseitinWidthLB.alekhnovich_razborov_tseitin_width_eq_theta_tw
      G_T χ hconnT hoddT hdegT
  refine ⟨fun π => ⟨(hbw_lb π).1, (hbw_lb π).2, htw_lb π⟩, ?_, ?_⟩
  · exact le_trans (hdag_w π_bw) hπ_bw_w
  · exact le_trans (hdag_w π_tw) hπ_tw_w

/-- Explicit linear branch-width (`≥ n / 2880`) and treewidth (`+ 1 ≥ n / 2880`) corollary for
Urquhart's `8`-regular linear expander family (`m ≥ 1600`, `n = 2 * m`). -/
theorem urquhart87_eight_regular_linear_bw_tw (m : ℕ) (hm : 1600 ≤ m) :
    ∃ G : UrqGraph,
      let G_T := urqToTseitinGraph G
      let H := PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph G_T
      G.numV = 2 * m ∧
      G.IsRegular 8 ∧
      G.numV / 2880 ≤ PNP.GraphBranchWidthAndTreeWidthCore.branchWidth H ∧
      G.numV / 2880 ≤ PNP.GraphBranchWidthAndTreeWidthCore.treeWidth H + 1 := by
  obtain ⟨G, hV, _, hreg, hconn, hexp⟩ := urquhart87_exists_linear_expander_family m (by omega)
  let σ := canonicalOddCharge G.numV (by omega)
  have hodd : IsOddCharge G σ := canonicalOddCharge_isOdd G (by omega)
  have hlin := urquhart87_expander_linear_bw_tw G hconn (by omega) hreg.isBoundedDeg
    (α := (1 / 80 : ℝ)) (by norm_num) hexp σ hodd
  dsimp only at hlin
  have hfloor : Nat.floor ((1 / 80 : ℝ) * (G.numV : ℝ) / 3) = G.numV / 240 := by
    have hEq : (1 / 80 : ℝ) * (G.numV : ℝ) / 3 = (G.numV : ℝ) / (240 : ℝ) := by ring
    rw [hEq]
    exact floor_nat_div G.numV 240 (by omega)
  rw [hfloor] at hlin
  obtain ⟨_, hbw, htw⟩ := hlin
  refine ⟨G, hV, hreg, ?_, ?_⟩
  · -- For `G.numV ≥ 3200`, `G.numV / 240 ≥ 13 > 12`, forcing `1 ≤ bw`.
    have hbw_ge : G.numV / 240 ≤ 12 * max 1
        (PNP.GraphBranchWidthAndTreeWidthCore.branchWidth
          (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph (urqToTseitinGraph G))) := by
      omega
    have hbw_pos : 1 ≤ PNP.GraphBranchWidthAndTreeWidthCore.branchWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph (urqToTseitinGraph G)) := by
      by_contra hlt
      have h0 : PNP.GraphBranchWidthAndTreeWidthCore.branchWidth
          (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph (urqToTseitinGraph G)) = 0 := by
        omega
      rw [h0] at hbw_ge
      omega
    have hmax : max 1 (PNP.GraphBranchWidthAndTreeWidthCore.branchWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph (urqToTseitinGraph G))) =
        PNP.GraphBranchWidthAndTreeWidthCore.branchWidth
          (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph (urqToTseitinGraph G)) :=
      max_eq_right hbw_pos
    rw [hmax] at hbw_ge
    omega
  · have htw_ge : G.numV / 240 ≤ 12 * max 1
        (PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
          (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph (urqToTseitinGraph G)) + 1) := by
      omega
    have hmax : max 1 (PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
        (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph (urqToTseitinGraph G)) + 1) =
        PNP.GraphBranchWidthAndTreeWidthCore.treeWidth
          (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph (urqToTseitinGraph G)) + 1 :=
      max_eq_right (by omega)
    rw [hmax] at htw_ge
    omega

/-- The deterministic explicit bounded-degree expander `explicitMGTGraph n` wrapped as a `UrqGraph`. -/
abbrev explicitMGTUrqGraph (n : ℕ) : UrqGraph :=
  tseitinToUrqGraph
    (PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphToTseitin
      (PNP.GraphOrderingPrincipleCore.explicitMGTGraph n))

private theorem mem_simpleGraphEdges_iff {n : ℕ}
    (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n) (p : Fin n × Fin n) :
    p ∈ PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphEdges G ↔
      p.1.val < p.2.val ∧ G.adj p.1 p.2 = true := by
  simp only [PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphEdges, List.mem_filter,
    List.mem_flatMap, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p.1, List.mem_finRange p.1, p.2, List.mem_finRange p.2, Prod.eta p⟩, h1, h2⟩

private theorem edge_exists_of_adj {n : ℕ}
    (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n) {u v : Fin n}
    (hadj : G.adj u v = true) :
    ∃ e : Fin (tseitinToUrqGraph (PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphToTseitin G)).numE,
      let U := tseitinToUrqGraph (PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphToTseitin G)
      U.endpoints e = (u, v) ∨ U.endpoints e = (v, u) := by
  have hne : u ≠ v := by
    intro h; subst h; rw [G.irrefl] at hadj; cases hadj
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hmem : (u, v) ∈ PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphEdges G :=
      (mem_simpleGraphEdges_iff G (u, v)).mpr ⟨hlt, hadj⟩
    obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨idx, hlt_len⟩, Or.inl hidx⟩
  · have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
    have hmem : (v, u) ∈ PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphEdges G :=
      (mem_simpleGraphEdges_iff G (v, u)).mpr ⟨hgt, hadj'⟩
    obtain ⟨idx, hlt_len, hidx⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨idx, hlt_len⟩, Or.inr hidx⟩

/-- `explicitMGTUrqGraph n` is connected for every `n ≥ 3`. -/
theorem explicitMGTUrqGraph_isConnected (n : ℕ) (hn : 3 ≤ n) :
    (explicitMGTUrqGraph n).IsConnected := by
  have hreach : ∀ {u v : Fin n},
      PNP.GraphOrderingPrincipleCore.GraphReachIn
        (PNP.GraphOrderingPrincipleCore.explicitMGTGraph n) (fun _ => true) u v →
      Nonempty (EdgeWalk (explicitMGTUrqGraph n) u v) := by
    intro u v hr
    induction hr with
    | refl _ => exact ⟨.nil _⟩
    | @step a b c _ hadj _ ih =>
        obtain ⟨rest⟩ := ih
        obtain ⟨e, he⟩ := edge_exists_of_adj
          (PNP.GraphOrderingPrincipleCore.explicitMGTGraph n) hadj
        refine ⟨.cons e ?_ rest⟩
        rcases he with h | h
        · left; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        · right; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  intro u v
  exact hreach (PNP.GraphOrderingPrincipleCore.explicitMGTGraph_connected n hn u v)

/-- `explicitMGTUrqGraph n` has maximum degree at most `22` for every `n ≥ 64`. -/
theorem explicitMGTUrqGraph_isBoundedDeg (n : ℕ) (hn : 64 ≤ n) :
    (explicitMGTUrqGraph n).IsBoundedDeg 22 := by
  let σ := canonicalOddCharge n (by omega)
  have hodd_urq : IsOddCharge (explicitMGTUrqGraph n) σ :=
    canonicalOddCharge_isOdd (explicitMGTUrqGraph n) (by change 0 < n; omega)
  have hodd_t : PNP.DAGResolutionWidthSize.totalCharge
      (PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphToTseitin
        (PNP.GraphOrderingPrincipleCore.explicitMGTGraph n))
      (chargeToBool σ) = true :=
    (totalCharge_true_iff_isOddCharge (explicitMGTUrqGraph n) σ).mpr hodd_urq
  have hdegT := (PNP.AlekhnovichRazborovTseitinWidthLB.explicit_mgt_tseitin_dagRes_exp_lb
    n hn (chargeToBool σ) hodd_t).1
  exact (tseitinHasMaxDeg_iff_isBoundedDeg (explicitMGTUrqGraph n) 22).mp hdegT

/-- **Deterministic Explicit Linear Edge-Expansion:** `explicitMGTUrqGraph n` satisfies
`HasEdgeExpansion (explicitMGTUrqGraph n) (1 / 31)` for every `n ≥ 64`. -/
theorem explicitMGTUrqGraph_hasEdgeExpansion (n : ℕ) (hn : 64 ≤ n) :
    HasEdgeExpansion (explicitMGTUrqGraph n) (1 / 31 : ℝ) := by
  classical
  change ∀ U : Finset (Fin n), 2 * U.card ≤ n →
    (1 / 31 : ℝ) * (U.card : ℝ) ≤ (((explicitMGTUrqGraph n).edgeBoundary U).card : ℝ)
  intro U hhalf
  by_cases hU0 : U.card = 0
  · simp [hU0]
  · have hU1 : 1 ≤ U.card := Nat.pos_of_ne_zero hU0
    let G := explicitMGTUrqGraph n
    let S := PNP.GraphOrderingPrincipleCore.explicitMGTGraph n
    let Ulist : List (Fin n) := U.toList
    have hUnd : Ulist.Nodup := Finset.nodup_toList U
    have hUlen : Ulist.length = U.card := Finset.length_toList U
    have hvexp : Ulist.length ≤ 31 * (PNP.GraphOrderingPrincipleCore.extNbrs S Ulist).length :=
      PNP.GraphOrderingPrincipleCore.explicitMGTGraph_vertexExpander n hn Ulist hUnd
        (by omega) (by omega)
    let extSet : Finset (Fin n) := (PNP.GraphOrderingPrincipleCore.extNbrs S Ulist).toFinset
    have hext_nd : (PNP.GraphOrderingPrincipleCore.extNbrs S Ulist).Nodup :=
      (List.nodup_finRange n).filter _
    have hext_card : extSet.card = (PNP.GraphOrderingPrincipleCore.extNbrs S Ulist).length :=
      List.toFinset_card_of_nodup hext_nd
    let outer : Fin G.numE → Fin n := fun e =>
      if ((G.endpoints e).1 : Fin n) ∈ U then (G.endpoints e).2 else (G.endpoints e).1
    have hsub : extSet ⊆ (G.edgeBoundary U).image outer := by
      intro w hw
      rw [List.mem_toFinset, PNP.GraphOrderingPrincipleCore.mem_extNbrs_iff] at hw
      obtain ⟨hw_not_list, u, hu_list, hadj⟩ := hw
      have hw_not : w ∉ U := by simpa [Ulist, Finset.mem_toList] using hw_not_list
      have hu_in : u ∈ U := by simpa [Ulist, Finset.mem_toList] using hu_list
      obtain ⟨e, he⟩ := edge_exists_of_adj S hadj
      refine Finset.mem_image.mpr ⟨e, (G.mem_edgeBoundary U e).mpr ?_, ?_⟩
      · rcases he with h | h
        · left
          have h1 : (G.endpoints e).1 = u := congrArg Prod.fst h
          have h2 : (G.endpoints e).2 = w := congrArg Prod.snd h
          rw [h1, h2]; exact ⟨hu_in, hw_not⟩
        · right
          have h1 : (G.endpoints e).1 = w := congrArg Prod.fst h
          have h2 : (G.endpoints e).2 = u := congrArg Prod.snd h
          rw [h1, h2]; exact ⟨hw_not, hu_in⟩
      · dsimp only [outer]
        rcases he with h | h
        · have h1 : (G.endpoints e).1 = u := congrArg Prod.fst h
          have h2 : (G.endpoints e).2 = w := congrArg Prod.snd h
          rw [h1, h2]; split_ifs <;> first | rfl | contradiction
        · have h1 : (G.endpoints e).1 = w := congrArg Prod.fst h
          have h2 : (G.endpoints e).2 = u := congrArg Prod.snd h
          rw [h1, h2]; split_ifs <;> first | rfl | contradiction
    have hcard_le : extSet.card ≤ (G.edgeBoundary U).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hnat : U.card ≤ 31 * (G.edgeBoundary U).card := by omega
    have hreal : (U.card : ℝ) ≤ 31 * ((G.edgeBoundary U).card : ℝ) := by exact_mod_cast hnat
    linarith

/-- **Reverse Bridge — Urquhart (1987) Theorem 1 Applied to Deterministic `explicitMGTGraph n`:**
For every `n ≥ 64` and every odd charge `σ` on `G := explicitMGTUrqGraph n`:
1. In Urquhart (1987)'s `ResProof` system, every refutation `π` of `tseitinCNF G σ` has linear
   width `≥ n / 93`; and whenever `6088896 ≤ n`, exponential size `≥ 2 ^ (n / 6088896)`.
2. Simultaneously, `AlekhnovichRazborovTseitinWidthLB.explicit_mgt_tseitin_dagRes_exp_lb` certifies
   `carvingWidth ≥ n / 93`, `branchWidth ≥ n / 2046`, and `DAGResProof` width `≥ n / 93` and size
   `≥ 2 ^ ((n / 93 - 22)^2 / (176 * n))` on the identical graph and charge. -/
theorem urquhart87_explicit_mgt_bidirectional_bridge (n : ℕ) (hn : 64 ≤ n)
    (σ : VertexCharge (explicitMGTUrqGraph n).numV)
    (hodd : IsOddCharge (explicitMGTUrqGraph n) σ) :
    let G := explicitMGTUrqGraph n
    let G_T := PNP.AlekhnovichRazborovTseitinWidthLB.simpleGraphToTseitin
      (PNP.GraphOrderingPrincipleCore.explicitMGTGraph n)
    let χ := chargeToBool σ
    (∀ π : ResProof (tseitinCNF G σ),
      (n : ℝ) / 93 ≤ (π.width : ℝ) ∧
      (6088896 ≤ n → (2 : ℝ) ^ ((n : ℝ) / 6088896) ≤ (π.size : ℝ))) ∧
    n / 93 ≤ PNP.GraphBranchWidthAndTreeWidthCore.carvingWidth G_T ∧
    n / 2046 ≤ PNP.GraphBranchWidthAndTreeWidthCore.branchWidth
      (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph G_T) ∧
    (∀ π : PNP.DAGResolutionWidthSize.DAGResProof (PNP.DAGResolutionWidthSize.tseitinCNF G_T χ),
      n / 93 ≤ π.width ∧ 2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ π.size) := by
  intro G G_T χ
  have hconn := explicitMGTUrqGraph_isConnected n (by omega)
  have hdeg := explicitMGTUrqGraph_isBoundedDeg n hn
  have hexp := explicitMGTUrqGraph_hasEdgeExpansion n hn
  have hoddT : PNP.DAGResolutionWidthSize.totalCharge G_T χ = true :=
    (totalCharge_true_iff_isOddCharge G σ).mpr hodd
  have har := PNP.AlekhnovichRazborovTseitinWidthLB.explicit_mgt_tseitin_dagRes_exp_lb
    n hn χ hoddT
  refine ⟨fun π => ?_, har.2.2.1, har.2.2.2.1, har.2.2.2.2⟩
  have hmain := urquhart87_expander_tseitin_exp_res_lb G hconn (by change 3 ≤ n; omega)
    (d := 22) (by omega) hdeg (α := (1 / 31 : ℝ)) (by norm_num) hexp σ hodd π
  have hVeq : (G.numV : ℝ) = (n : ℝ) := rfl
  rw [hVeq] at hmain
  refine ⟨by linarith [hmain.1], fun hnBig => ?_⟩
  have hnReal : (6088896 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnBig
  have hs := hmain.2 (by push_cast; linarith) (by linarith)
  have hexp_eq :
      ((1 / 31 : ℝ) ^ 2 / (288 * (22 : ℕ))) * (n : ℝ) = (n : ℝ) / 6088896 := by
    push_cast; ring
  rwa [hexp_eq] at hs

/-! ## Section 4: Four-Tier Tseitin Separation Hierarchy (`AC0FregeTseitinSeparations`) -/

/-- **Four-Tier Tseitin Proof-Complexity Separation Hierarchy:**
Unites four proof systems on Tseitin tautologies in a single unconditional theorem:
1. **Tier 1 — General DAG Resolution (Urquhart 1987):** exponential `2 ^ (n / 14745600)` size and
   linear `n / 240` width on `8`-regular expanders (contrasting with linear `2 * n - 1` size,
   width-`≤ 2` refutations on `P_n` where `urquhartExpansion = 1`).
2. **Tier 2 — Bounded-Depth `AC⁰`-Frege:** exponential `2 ^ ⌊n ^ (1 / 5 ^ (d + 5))⌋` lower bounds
   in both sequent (`AC0FregeDerivation`) and Hilbert (`AC0BoundedProof`) calculi on
   `benSassonTseitin n`.
3. **Tier 3 — `AC⁰[2]`-Frege:** polynomial depth-`6` refutations of `benSassonTseitin n` and strict
   `p`-domination `AC⁰`-Frege `⊊_p` `AC⁰[2]`-Frege.
4. **Tier 4 — `Res(⊕)` / `𝔽₂`-Gaussian Elimination:** exact `2 * |V| - 1` linear-size refutation on
   every odd-charge graph `G`. -/
theorem urquhart87_tseitin_four_tier_separation :
    -- Tier 1a: Urquhart (1987) 2^Ω(n) general DAG Resolution lower bound on 8-regular expanders
    (∀ (m : ℕ), 7372800 ≤ m →
      ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
        G.numV = 2 * m ∧ G.numE = 8 * m ∧ G.IsRegular 8 ∧
        (∀ C ∈ tseitinCNF G σ, C.width ≤ 8) ∧
        (tseitinCNF G σ).card ≤ 128 * G.numV ∧
        (tseitinCNF G σ).Unsat ∧
        ∀ π : ResProof (tseitinCNF G σ),
          (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧
          (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ)) ∧
    -- Tier 1b: Path-graph sharpness (e(P_n) = 1 ⇒ linear 2n - 1 size, width-2 Resolution)
    (∀ (n : ℕ) (hn : 3 ≤ n) (σ : VertexCharge (pathGraph n (by omega)).numV),
      IsOddCharge (pathGraph n (by omega)) σ →
      urquhartExpansion (pathGraph n (by omega)) = 1 ∧
      ∃ π : ResProof (tseitinCNF (pathGraph n (by omega)) σ),
        π.size = 2 * n - 1 ∧ π.width ≤ 2) ∧
    -- Tier 2: Exponential AC⁰-Frege lower bounds on benSassonTseitin (sequent PK & Hilbert)
    ((∀ (d n : ℕ), (200 * (5 ^ (d + 4)) ^ 2) ^ (5 ^ (d + 5)) ≤ n →
      ∀ (π : PNP.ParisWilkieAC0FregeIndependence.AC0FregeDerivation
          (PNP.AC0FregeTseitinCore.benSassonTseitin n) d ⟨[], []⟩),
        4 ≤ PNP.AC0FregePHPLowerBound.natRoot (5 ^ (d + 5)) n ∧
        2 ^ (PNP.AC0FregePHPLowerBound.natRoot (5 ^ (d + 5)) n) ≤ π.symbolSize) ∧
     (∀ (d n : ℕ), (200 * (5 ^ (d + 4)) ^ 2) ^ (5 ^ (d + 5)) ≤ n →
      ∀ (π : PNP.AC02FregeWRPBarrier.AC0BoundedProof
          (PNP.AC0FregeTseitinCore.benSassonTseitin n) d),
        4 ≤ PNP.AC0FregePHPLowerBound.natRoot (5 ^ (d + 5)) n ∧
        2 ^ (PNP.AC0FregePHPLowerBound.natRoot (5 ^ (d + 5)) n) ≤
          512 * (π.proof.proof.symbolSize + 2) ^ 3)) ∧
    -- Tier 3: Polynomial depth-6 AC⁰[2]-Frege refutations & strict p-domination AC⁰ ⊊_p AC⁰[2]
    ((∀ (n : ℕ), 1 ≤ n →
      ∃ π : PNP.AC02FregeWRPBarrier.AC02BoundedProof
          (PNP.AC0FregeTseitinCore.benSassonTseitin n) 6,
        π.proof.stepCount ≤ 2 ^ 14 * (n + 2) ^ 4 ∧
        π.proof.symbolSize ≤ 2 ^ 25 * (n + 2) ^ 6) ∧
     ((∀ d : ℕ, 6 ≤ d →
        PNP.AC0FregeTseitinSeparations.StrictPSimulates
          (PNP.AC02FregeWRPBarrier.ac02FregeSystem d)
          (PNP.AC02FregeWRPBarrier.ac0FregeSystem d)) ∧
      (∀ d : ℕ,
        PNP.AC0FregeTseitinSeparations.StrictPSimulates
          (PNP.AC02FregeWRPBarrier.ac02FregeSystem (max d 6))
          (PNP.AC02FregeWRPBarrier.ac0FregeSystem d) ∧
        ¬ PNP.BussFregePHP.PSimulates
          (PNP.ParisWilkieAC0FregeIndependence.ac0PKFregeSystem d)
          (PNP.AC02FregeWRPBarrier.ac02FregeSystem 6)))) ∧
    -- Tier 4: Linear 2|V| - 1 Gaussian-elimination Res(⊕) refutation on every odd-charge graph
    (∀ (G : UrqGraph), 1 ≤ G.numV → ∀ (σ : VertexCharge G.numV), IsOddCharge G σ →
      ∃ π : LinearResProof G σ, π.size = 2 * G.numV - 1) := by
  have hac := PNP.AC0FregeTseitinSeparations.ac02_vs_ac0_tseitin_separation
  refine ⟨urquhart87_infinite_hard_cnf_family,
    fun n hn σ hodd =>
      ⟨pathGraph_urquhartExpansion_eq_one n hn,
        pathGraph_linear_width2_res_refutation n (by omega) σ hodd⟩,
    ⟨hac.1, hac.2.1⟩,
    ⟨hac.2.2.1, hac.2.2.2⟩,
    fun G hn σ hodd => urquhart87_gaussian_elim_linear_refutation G hn σ hodd⟩

/-! ## Section 5: Proof-Complexity & Complexity-Barrier Grand Atlas -/

/-- **Unconditional Urquhart (1987) Proof-Complexity Atlas (`urquhart87_grand_atlas`):**
Master unconditional synthesis combining:
1. Urquhart (1987)'s `2^{Ω(n)}` general DAG Resolution lower bound on `8`-regular expanders,
   unified with BSW (2001)'s width–size engine (`minDAGResWidth`, `DAGResProof`, `TreeResProof`,
   `expanderKCNF_families_exp_dagRes_lb`).
2. Bidirectional bridge to Alekhnovich–Razborov (`branchWidth`/`treeWidth` linearity on `8`-regular
   expanders and Urquhart's `2^{Ω(n)}` lower bound on the deterministic `explicitMGTGraph n`).
3. The four-tier Tseitin separation hierarchy (`Res` vs. `AC⁰`-Frege vs. `AC⁰[2]`-Frege vs.
   `Res(⊕)`), plus concrete small-graph witnesses (`C_4`, `K_4`, `K_{3,3}`) and path sharpness.
4. `DAGResolutionWidthSize.h9_chokepoint3_resolution_vs_frege_barrier` (Cook–Reckhow negation for
   `DAGRes`, `ParityExtendedRes` separation, and `KPT` witnessing barrier).
5. `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (active-variable SAT,
   Shannon `∉ P/poly`, Kannan `Σ₃^p` and single-language `Σ₂^p` i.o. circuit lower bounds). -/
theorem urquhart87_grand_atlas :
    -- (1) Urquhart 1987 + BSW 2001 unified expander lower bounds
    ((∀ (m : ℕ), 7372800 ≤ m →
        ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
          let G_T := urqToTseitinGraph G
          let F := PNP.DAGResolutionWidthSize.tseitinCNF G_T (chargeToBool σ)
          G.numV = 2 * m ∧ G.numE = 8 * m ∧ G.IsRegular 8 ∧
          (∀ π : ResProof (tseitinCNF G σ),
            (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧
            (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ)) ∧
          G.numV / 240 ≤ PNP.BSWWidthSizeAndExpanderRes.minDAGResWidth F ∧
          (∀ π : PNP.DAGResolutionWidthSize.DAGResProof F,
            G.numV / 240 ≤ π.width ∧
            2 ^ ((G.numV / 240 - 8) ^ 2 / (32 * G.numV)) ≤ π.size) ∧
          (∀ t : PNP.PigeonholeTreeResolution.TreeResProof F,
            2 ^ (G.numV / 240 - 8) ≤ t.tree.size) ∧
          (∃ p₁ : LinearResProof G σ, p₁.size = 2 * G.numV - 1) ∧
          (∃ p₂ : PNP.DAGResolutionWidthSize.ParityExtendedResProof F,
            p₂.size ≤ 2 * G.numV + 1)) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ (n : ℕ), C ≤ n →
        (∀ π : PNP.DAGResolutionWidthSize.DAGResProof
            (PNP.BoundaryExpanderKCNFCore.expanderMod2CNF n),
          n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : PNP.DAGResolutionWidthSize.DAGResProof
            (PNP.BoundaryExpanderKCNFCore.expanderMod3CNF n),
          n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : PNP.DAGResolutionWidthSize.DAGResProof
            (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF n),
          n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size))) ∧
    -- (2) Bidirectional Alekhnovich–Razborov & explicit deterministic MGT expander bridge
    ((∀ (m : ℕ), 1600 ≤ m →
        ∃ G : UrqGraph,
          let H := PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph (urqToTseitinGraph G)
          G.numV = 2 * m ∧ G.IsRegular 8 ∧
          G.numV / 2880 ≤ PNP.GraphBranchWidthAndTreeWidthCore.branchWidth H ∧
          G.numV / 2880 ≤ PNP.GraphBranchWidthAndTreeWidthCore.treeWidth H + 1) ∧
      (∀ (n : ℕ), 64 ≤ n →
        ∀ (σ : VertexCharge (explicitMGTUrqGraph n).numV),
          IsOddCharge (explicitMGTUrqGraph n) σ →
          ∀ π : ResProof (tseitinCNF (explicitMGTUrqGraph n) σ),
            (n : ℝ) / 93 ≤ (π.width : ℝ) ∧
            (6088896 ≤ n → (2 : ℝ) ^ ((n : ℝ) / 6088896) ≤ (π.size : ℝ)))) ∧
    -- (3) Concrete small-graph witnesses (C_4, K_4, K_{3,3}) & AC⁰ vs. AC⁰[2] separation
    ((cycleC4Graph.IsRegular 2 ∧ completeK4Graph.IsRegular 3 ∧
        completeBipartiteK33Graph.IsRegular 3) ∧
      (∃ π : ResProof (tseitinCNF cycleC4Graph (canonicalOddCharge 4 (by omega))),
        π.size = 15 ∧ π.width ≤ 2) ∧
      (∀ d : ℕ, 6 ≤ d →
        PNP.AC0FregeTseitinSeparations.StrictPSimulates
          (PNP.AC02FregeWRPBarrier.ac02FregeSystem d)
          (PNP.AC02FregeWRPBarrier.ac0FregeSystem d))) ∧
    -- (4) Repository Cook–Reckhow Resolution negation + KPT barrier
    (∀ c k : ℕ, ∃ (m : ℕ) (hm : 2 ≤ m) (x : List Bool),
      x = PNP.SATCertificate.encodeFormula
        (PNP.DAGResolutionWidthSize.gridTseitinCNF m hm).toFormula ∧
      PNP.OptimalProofSystems.unSatWord x = true ∧
      ∀ pf : List Bool, PNP.DAGResolutionWidthSize.checkDAGResProof x pf = true →
        c * (x.length + 1) ^ k < pf.length) ∧
    -- (5) Choice-free constructive separations from GrandBarrierSynthesis
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : ℕ,
        PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) := by
  have hcr := PNP.DAGResolutionWidthSize.h9_chokepoint3_resolution_vs_frege_barrier
  have hgb := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨urquhart87_vs_bsw_expander_families_bridge,
    ⟨urquhart87_eight_regular_linear_bw_tw,
      fun n hn σ hodd => (urquhart87_explicit_mgt_bidirectional_bridge n hn σ hodd).1⟩,
    ⟨small_graphs_regular, cycleC4_explicit_res_refutation,
      PNP.AC0FregeTseitinSeparations.ac02Frege_strictly_p_dominates_ac0Frege.1⟩,
    hcr.2.1.2,
    ⟨hgb.2.1, hgb.2.2.1⟩⟩

/-- **Urquhart (1987) Situated Within the Four-Barrier Synthesis (`[Entailment.Consistent Peano]`):**
Pairs the unconditional Urquhart (1987) exponential DAG Resolution lower bound with the full
four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`:
relativization, Razborov–Rudich natural proofs, indirect diagonalization, and Williams
`CAPP`/meta-complexity). -/
theorem urquhart87_situated_in_four_barriers
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (m : ℕ), 7372800 ≤ m →
      ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
        G.numV = 2 * m ∧ G.IsRegular 8 ∧
        ∀ π : ResProof (tseitinCNF G σ),
          (G.numV : ℝ) / 240 ≤ (π.width : ℝ) ∧
          (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π.size : ℝ)) ∧
    -- Relativization counterexample & non-extensionality
    (¬PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬PNP.OracleCounterexample.RelativizedQ4) ∧
    -- Razborov–Rudich Natural Proofs barrier
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- Williams faster-SAT algorithmic lower-bound bridge
    (∀ {B S D_bound T_fast : ℕ → ℕ},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) := by
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨fun m hm => ?_,
    ⟨hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩,
    hfb.2.1.1,
    hfb.2.2.2.1⟩
  obtain ⟨G, σ, hV, _, hreg, _, _, _, hres⟩ := urquhart87_infinite_hard_cnf_family m hm
  exact ⟨G, σ, hV, hreg, hres⟩

end PNP.HardExamplesResolutionUrquhart87Atlas
