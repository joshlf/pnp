/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PD06AsymmetricBaryCellProbeCore
import PNP.HDT01LevelDoublingConnectivityCore
import PNP.KKM13XorGraphSketchConnectivityCore
import PNP.DynamicCellProbePD06Atlas
import PNP.PD06InformationTransferTreeCore
import PNP.PD06LogCellProbeLowerBoundTheorem
import PNP.TurnstileLinearSketchAndROBPAtlas
import PNP.LNW14LinearSketchCollapseCore
import PNP.RangeAvoidanceAndResXorAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Dynamic Connectivity, Graph Sketching, and Cell-Probe Trade-Offs Atlas

This zero-direct-Mathlib synthesis module integrates three new core modules,

- `PNP.PD06AsymmetricBaryCellProbeCore` (dual asymmetric Pǎtraşcu–Demaine update/query
  trade-offs; *SIAM J. Comput.* 2006, `doi:10.1137/S0097539705447256`; *STOC 2004*,
  `doi:10.1145/1007352.1007435`),
- `PNP.HDT01LevelDoublingConnectivityCore` (Holm–de Lichtenberg–Thorup level-doubling
  hierarchy; *J. ACM* 2001, `doi:10.1145/502090.502095`), and
- `PNP.KKM13XorGraphSketchConnectivityCore` (Kapron–King–Mountjoy `⊕`-linear graph sketching;
  *SODA 2013*, `doi:10.1137/1.9781611973105.81`),

and bridges them to live `PNP` theories.

## What the Atlas Establishes

1. **The asymmetric trade-off gap is discharged.** The live atlas
   `PNP.DynamicCellProbePD06Atlas` proves the symmetric trade-off
   `max (t_u, t_q) = Ω((δ / w) · log N)` and lists the asymmetric `B`-ary trade-off
   `t_q · log (t_u / t_q + 2) = Ω((δ / w) · log N)` as a future extension.
   `pd06_asymmetric_gap_discharge` places the live symmetric bound next to both asymmetric
   directions, and `pd06_constant_time_forces_polynomial` records `t_q = O(1) ⇒ t_u = N ^ Ω(1)`
   and `t_u = O(1) ⇒ t_q = N ^ Ω(1)`.
2. **The new interval machinery subsumes the live binary tree.** `bridge_ivCard_treeNode` and
   `bridge_binary_double_counting` re-derive the live double-counting identity of
   `PNP.PD06InformationTransferTreeCore` from the rectangle-disjoint family theorem.
3. **Dynamic connectivity (semantic core of the reduction).** `grid_conn_iff` and
   `grid_verify_composition`: connectivity in a layered permutation grid is prefix composition
   in the symmetric group.
4. **Deterministic forest versus randomized sketch.** `bridge_forest_certifies_xor_test`: under
   the level-doubling invariant, the XOR component test of the sketches agrees with closure
   under forest connectivity.
5. **Linear sketching.** `bridge_turnstile_linear_sketching` relates `⊕`-sketch updates to the
   live turnstile linear-sketch collapse (`PNP.LNW14LinearSketchCollapseCore`,
   `PNP.TurnstileLinearSketchAndROBPAtlas`).
6. **Barrier fence.** `bridge_gf2_linearity_fence` and `bridge_classical_barriers` fence the
   results off from `Res(⊕)` / `𝔽₂`-circuit lower bounds and from the algebrization,
   natural-proofs, and bounded-arithmetic unprovability barriers
   (`PNP.RangeAvoidanceAndResXorAtlas`, `PNP.AlgebrizationBarrier`, `PNP.NaturalProofsBarrier`,
   `PNP.PichVTC0AndVNC1Unprovability`); `dynamic_connectivity_grand_barrier_capstone` is the
   single declaration assuming Peano consistency (`PNP.GrandBarrierSynthesis`).

## Honest Scope Notes

- **Dynamic connectivity lower bound.** The `Ω(log n)` cell-probe lower bound for dynamic
  connectivity of Pǎtraşcu and Demaine is *not* proved here: it needs a nondeterministic
  verify-sum lower bound for prefix composition over the symmetric group. What is proved is the
  dual asymmetric trade-off for partial sums over `ZMod (2 ^ δ)` and the graph-theoretic half of
  the reduction (`grid_conn_iff`). The published threshold statements of Pǎtraşcu and Thorup
  (*STOC 2011*, `doi:10.1145/1993636.1993711`; *FOCS 2007*, `doi:10.1109/FOCS.2007.59`) are
  recorded in the ledger of `PNP.PD06AsymmetricBaryCellProbeCore`, not proved. The two-row
  (`m = 2`) instance of `grid_conn_iff` would transfer the partial-sums bounds to connectivity
  only at `δ = 1`, i.e. with a factor `1 / w` that is vacuous for word size `w ≥ log₂ n`; this
  is why the paper works with `√n`-row grids, and why no connectivity lower bound is claimed.
- **Algorithms.** The level-doubling structure is verified at the level of its invariant and
  charging argument, and the sketching structure at the level of its `𝔽₂` identities; neither
  running-time bound is verified against a machine model.
- **Barriers.** Bridges 4–5 are fences: they cite live barrier theorems to delimit what the
  data-structure results do not imply, and they make no claim about `P` versus `NP`.

## Prior-Art Credit

- `cslib-frontier` (`CslibFrontier/DataStructure/PrefixSums/CellProbe/InformationTransfer.lean`,
  symmetric `B = 2` information transfer, whose scope note leaves `B`-ary asymmetric trade-offs
  and dynamic connectivity out of scope; `FredmanSaksRandomized.lean` in the same directory,
  Fredman–Saks chronogram bounds);
- `facebookresearch/atlas-lean` (`CSLibExt/Algorithms/Lean/DataStructures/EulerTourTree.lean`);
- `google-deepmind/formal-papers` (`PaperLib/Computability/Complexity/L0Sampler/` and
  `PaperLib/Computability/QueryComplexity/CellProbe.lean`).

## Verified Crossref DOIs

- Pǎtraşcu–Demaine: `doi:10.1137/S0097539705447256`, `doi:10.1145/1007352.1007435`
- Pǎtraşcu–Thorup: `doi:10.1145/1993636.1993711`, `doi:10.1109/FOCS.2007.59`
- Holm–de Lichtenberg–Thorup: `doi:10.1145/502090.502095`
- Henzinger–King: `doi:10.1145/320211.320215`; Thorup: `doi:10.1145/335305.335345`
- Wulff-Nilsen: `doi:10.1137/1.9781611973105.126`
- Huang–Huang–Kopelowitz–Pettie–Thorup: `doi:10.46298/theoretics.23.6`
- Kapron–King–Mountjoy: `doi:10.1137/1.9781611973105.81`
- Ahn–Guha–McGregor: `doi:10.1137/1.9781611973099.40`
-/

set_option autoImplicit false

namespace PNP.DynamicConnectivitySketchCellProbeAtlas

open scoped BigOperators
open PNP.PD06InformationTransferTreeCore
open PNP.PD06DynamicPartialSumsLBCore
open PNP.PD06LogCellProbeLowerBoundTheorem
open PNP.PD06AsymmetricBaryCellProbeCore

/-! ## Section 1: Concrete `decide` Witnesses -/

/-- Concrete witness bundle `1` (cell-probe side): the `B = 4`, `h = 3` tree has `64`
macro-operations and `2016` (write, read) time pairs; shifted digit reversal sends macro-operation
`27 = (1,2,3)₄` to cell `57 = (3,2,1)₄`; and at `δ = w = 64`, `B = 2 ^ 8`, `h = 1026` every query
time `t_q ≤ 3` lies below the proven threshold. -/
theorem witness_cell_probe_bundle :
    (4 ^ 3 = 64 ∧ 64 * 63 / 2 = 2016) ∧ revShift 4 3 0 27 = 57 ∧ revShift 4 3 1 27 = 36 ∧
    256 * 64 * 3 < 64 * (1026 - 1) := by
  decide

/-- Concrete witness bundle `2` (level-doubling side): for `n = 32` the level bounds are
`32, 16, 8, 4, 2, 1`, the smaller side `3` of a `13 + 3` split fits level `2` and the larger side
`13 > 8` does not. -/
theorem witness_level_doubling_bundle :
    (32 / 2 ^ 1 = 16 ∧ 32 / 2 ^ 2 = 8 ∧ 32 / 2 ^ 5 = 1) ∧
    3 * 2 ^ 2 ≤ 32 ∧ ¬ (13 * 2 ^ 2 ≤ 32) := by
  decide

/-- Concrete witness bundle `3` (permutation grid): a `4 × 4` permutation grid has `4! = 24`
admissible column permutations, replacing one costs `2 · 4 = 8` edge updates, and verifying a
prefix composition costs `4` connectivity queries. -/
theorem witness_permutation_grid_bundle :
    Nat.factorial 4 = 24 ∧ 2 * 4 = 8 ∧ Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

/-! ## Section 2: Discharging the Asymmetric Trade-Off Gap -/

/-- **Symmetric and dual asymmetric Pǎtraşcu–Demaine trade-offs, side by side.** For a correct
dynamic partial-sums structure on `N = (2 ^ b) ^ h` cells over `ZMod (2 ^ δ)` with worst-case
`t_u` / `t_q` probes:
1. (dual asymmetric, new) `t_u ≤ B · t_q` and `32 · w · B · t_q ≤ 2 ^ w` give
   `δ · (h - 1) ≤ 256 · w · t_q`;
2. (dual asymmetric, new) `t_q ≤ B · t_u` and `128 · w · B · t_u ≤ 2 ^ w` give
   `δ · (h - 1) ≤ 256 · w · t_u`;
3. (symmetric, live `PNP.DynamicCellProbePD06Atlas`) for `3 ≤ k ≤ 2 ^ w`, any structure on
   `2 ^ k` cells satisfies `max (t_u, t_q) ≥ (1 / 768) · (δ / w) · (k - 2)`. -/
theorem pd06_asymmetric_gap_discharge :
    (∀ {b h δ w t_u t_q : ℕ}
      (ds : CellProbeDS (PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      CorrectPartialSumDS ds → 2 ≤ b → 1 ≤ δ → 2 ≤ w →
      (∀ (i : Fin (2 ^ (b * h))) (d : ZMod (2 ^ δ)) (m : Mem w),
        treeProbes (ds.prog (.update i d)) m ≤ t_u) →
      (∀ (i : Fin (2 ^ (b * h))) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q) →
      (t_u ≤ 2 ^ b * t_q → 32 * w * (2 ^ b * t_q) ≤ 2 ^ w → δ * (h - 1) ≤ 256 * w * t_q) ∧
      (t_q ≤ 2 ^ b * t_u → 128 * w * (2 ^ b * t_u) ≤ 2 ^ w → δ * (h - 1) ≤ 256 * w * t_u)) ∧
    (∀ {k δ w t_u t_q : ℕ} (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      CorrectPartialSumDS ds → 3 ≤ k → 1 ≤ δ → 1 ≤ w → k ≤ 2 ^ w →
      (∀ (idx : Fin (2 ^ k)) (delta : ZMod (2 ^ δ)) (m : Mem w),
        treeProbes (ds.prog (.update idx delta)) m ≤ t_u) →
      (∀ (idx : Fin (2 ^ k)) (m : Mem w),
        treeProbes (ds.prog (.query idx)) m ≤ t_q) →
      (1 / 768 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤ (max t_u t_q : ℝ)) :=
  ⟨fun ds hcorr hb hδ hw hu hq => pd06_dual_asymmetric_tradeoff ds hcorr hb hδ hw hu hq,
   fun ds hcorr hk hδ hw hkw hu hq =>
    (PNP.DynamicCellProbePD06Atlas.dynamic_cell_probe_pd06_atlas.update_query_tradeoff
      ds hcorr hk hδ hw hkw hu hq).2⟩

/-- **Polynomial separation corollaries.** Below the threshold `δ · (h - 1) / (256 · w)` a fast
query time forces `t_u > B · t_q` and a fast update time forces `t_q > B · t_u`, where
`B = N ^ (1 / h)`: constant time on one side forces polynomial time `N ^ Ω(1)` on the other. -/
theorem pd06_constant_time_forces_polynomial :
    (∀ {b h δ w t_u t_q : ℕ}
      (ds : CellProbeDS (PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      CorrectPartialSumDS ds → 2 ≤ b → 1 ≤ δ → 2 ≤ w →
      (∀ (i : Fin (2 ^ (b * h))) (d : ZMod (2 ^ δ)) (m : Mem w),
        treeProbes (ds.prog (.update i d)) m ≤ t_u) →
      (∀ (i : Fin (2 ^ (b * h))) (m : Mem w), treeProbes (ds.prog (.query i)) m ≤ t_q) →
      (256 * w * t_q < δ * (h - 1) → 32 * w * (2 ^ b * t_q) ≤ 2 ^ w → 2 ^ b * t_q < t_u) ∧
      (256 * w * t_u < δ * (h - 1) → 128 * w * (2 ^ b * t_u) ≤ 2 ^ w → 2 ^ b * t_u < t_q)) :=
  fun ds hcorr hb hδ hw hu hq =>
    ⟨fun h1 h2 => pd06_fast_query_forces_poly_update ds hcorr hb hδ hw hu hq h1 h2,
     fun h1 h2 => pd06_fast_update_forces_poly_query ds hcorr hb hδ hw hu hq h1 h2⟩

/-! ## Section 3: Bridges to the Live Binary Information-Transfer Tree -/

/-- **Bridge 1a (interval transfers generalize tree-node transfers).** The interval information
transfer of the two halves of a node of the live complete binary tree `T_k` is exactly the size
of the live information transfer set `IT(v)`. -/
theorem bridge_ivCard_treeNode {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) (v : TreeNode k) :
    ivCard ds ops v.leftStart v.half v.half v.midPoint_add_half_le =
      (infoTransferSet ds ops v).card :=
  nodeTransferEvents_length_eq_card ds ops v

/-- **Bridge 1b (the live double-counting identity is an instance).** Applying the generalized
rectangle-disjoint double counting to the family of all nodes of `T_k` (whose rectangles are
disjoint by uniqueness of lowest common ancestors) re-derives
`∑ v, |IT(v)| ≤ totalReads` of `PNP.PD06InformationTransferTreeCore`. -/
theorem bridge_binary_double_counting {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) :
    ∑ v : TreeNode k, (infoTransferSet ds ops v).card ≤ totalReads ds ops := by
  have h := ivCard_sum_le_totalReads ds ops (ι := TreeNode k)
    (fun v => v.leftStart) (fun v => v.half) (fun v => v.half)
    (fun v => v.midPoint_add_half_le) ?_
  · refine le_trans (le_of_eq ?_) h
    exact Finset.sum_congr rfl fun v _ => (bridge_ivCard_treeNode ds ops v).symm
  · intro v₁ v₂ tw tr a1 a2 a3 a4 b1 b2 b3 b4
    have h1 := v₁.midPoint_add_half_le
    have h2 := v₂.midPoint_add_half_le
    have e1 : v₁.midPoint = v₁.leftStart + v₁.half := rfl
    have e2 : v₂.midPoint = v₂.leftStart + v₂.half := rfl
    have htw : tw < 2 ^ k := by omega
    have htr : tr < 2 ^ k := by omega
    exact treeNode_lca_unique (t_w := ⟨tw, htw⟩) (t_r := ⟨tr, htr⟩)
      ⟨a1, a2⟩ ⟨a3, a4⟩ ⟨b1, b2⟩ ⟨b3, b4⟩

/-! ## Section 4: The Permutation-Grid Reduction (Semantic Core) -/

/-- Edge set of the layered permutation grid with `k + 1` columns of `m` rows: row `r` of column
`c` is joined to row `π c r` of column `c + 1`. -/
def gridEdges (k m : ℕ) (π : Fin k → Equiv.Perm (Fin m)) :
    Finset ((Fin (k + 1) × Fin m) × (Fin (k + 1) × Fin m)) :=
  (Finset.univ : Finset (Fin k × Fin m)).image
    fun p => ((p.1.castSucc, p.2), (p.1.succ, π p.1 p.2))

/-- Prefix composition `π_{c-1} ∘ ⋯ ∘ π_0` of the first `c` column permutations. -/
def prefixPerm {k m : ℕ} (π : Fin k → Equiv.Perm (Fin m)) : ℕ → Equiv.Perm (Fin m)
  | 0 => Equiv.refl (Fin m)
  | c + 1 => if h : c < k then (prefixPerm π c).trans (π ⟨c, h⟩) else prefixPerm π c

/-- One step of the prefix composition. -/
theorem prefixPerm_succ {k m : ℕ} (π : Fin k → Equiv.Perm (Fin m)) (c : ℕ) (hc : c < k) :
    prefixPerm π (c + 1) = (prefixPerm π c).trans (π ⟨c, hc⟩) := by
  change (if h : c < k then (prefixPerm π c).trans (π ⟨c, h⟩) else prefixPerm π c) = _
  simp only [hc, ↓reduceDIte]

/-- Every grid edge preserves the pulled-back row `(prefixPerm π c)⁻¹ r`. -/
theorem grid_adj_invariant {k m : ℕ} (π : Fin k → Equiv.Perm (Fin m))
    {u v : Fin (k + 1) × Fin m}
    (h : PNP.HDT01LevelDoublingConnectivityCore.Adj (gridEdges k m π) u v) :
    (prefixPerm π u.1.val).symm u.2 = (prefixPerm π v.1.val).symm v.2 := by
  have key : ∀ a b : Fin (k + 1) × Fin m, (a, b) ∈ gridEdges k m π →
      (prefixPerm π a.1.val).symm a.2 = (prefixPerm π b.1.val).symm b.2 := by
    intro a b hab
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hab
    have ha : a = (p.1.castSucc, p.2) := (congrArg Prod.fst hp).symm
    have hb : b = (p.1.succ, π p.1 p.2) := (congrArg Prod.snd hp).symm
    rw [ha, hb]
    change (prefixPerm π p.1.val).symm p.2 = (prefixPerm π (p.1.val + 1)).symm (π p.1 p.2)
    rw [prefixPerm_succ π p.1.val p.1.isLt, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  rcases h with h | h
  · exact key u v h
  · exact (key v u h).symm

/-- **Permutation-grid connectivity.** Row `r` of column `0` is connected to row `r'` of column
`c` exactly when `r'` is the image of `r` under the prefix composition of the first `c` column
permutations. This is the semantic core of the Pǎtraşcu–Demaine reduction from prefix
composition in the symmetric group to dynamic connectivity: replacing one column permutation
costs `2 m` edge updates and verifying a prefix composition costs `m` connectivity queries. -/
theorem grid_conn_iff {k m : ℕ} (π : Fin k → Equiv.Perm (Fin m)) (r r' : Fin m)
    (c : Fin (k + 1)) :
    PNP.HDT01LevelDoublingConnectivityCore.Conn (gridEdges k m π) (0, r) (c, r') ↔
      r' = prefixPerm π c.val r := by
  constructor
  · intro h
    have hinv : ∀ u v : Fin (k + 1) × Fin m,
        PNP.HDT01LevelDoublingConnectivityCore.Conn (gridEdges k m π) u v →
        (prefixPerm π u.1.val).symm u.2 = (prefixPerm π v.1.val).symm v.2 := by
      intro u v huv
      induction huv with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (grid_adj_invariant π hbc)
    have h0 := hinv _ _ h
    change r = (prefixPerm π c.val).symm r' at h0
    rw [h0, Equiv.apply_symm_apply]
  · intro h
    have hpath : ∀ (n : ℕ) (hn : n < k + 1),
        PNP.HDT01LevelDoublingConnectivityCore.Conn (gridEdges k m π) (0, r)
          (⟨n, hn⟩, prefixPerm π n r) := by
      intro n
      induction n with
      | zero =>
        intro hn
        exact PNP.HDT01LevelDoublingConnectivityCore.conn_refl _ _
      | succ n ih =>
        intro hn
        have hnk : n < k := by omega
        refine PNP.HDT01LevelDoublingConnectivityCore.conn_trans (ih (by omega))
          (PNP.HDT01LevelDoublingConnectivityCore.conn_of_adj (Or.inl ?_))
        refine Finset.mem_image.mpr ⟨(⟨n, hnk⟩, prefixPerm π n r), Finset.mem_univ _, ?_⟩
        rw [prefixPerm_succ π n hnk]
        rfl
    rw [h]
    exact hpath c.val c.isLt

/-- **Verify-composition by connectivity.** The prefix composition up to column `c` equals a
claimed permutation `σ` if and only if every row `r` of column `0` is connected to row `σ r` of
column `c`: `m` connectivity queries decide a "verify-sum" query over the symmetric group. -/
theorem grid_verify_composition {k m : ℕ} (π : Fin k → Equiv.Perm (Fin m))
    (σ : Equiv.Perm (Fin m)) (c : Fin (k + 1)) :
    (∀ r : Fin m, PNP.HDT01LevelDoublingConnectivityCore.Conn (gridEdges k m π) (0, r)
      (c, σ r)) ↔ prefixPerm π c.val = σ := by
  constructor
  · intro h
    exact Equiv.ext fun r => ((grid_conn_iff π r (σ r) c).mp (h r)).symm
  · intro h r
    exact (grid_conn_iff π r (σ r) c).mpr (by rw [h])

/-! ## Section 5: Bridges Between the Level-Doubling Forest, `⊕`-Sketches, and Linear Sketching -/

/-- Adjacency of the edge-labelled view (identifiers `V × V`, endpoints the two projections)
coincides with adjacency of the ordered-pair edge set. -/
theorem labelled_adj_iff {V : Type} (E : Finset (V × V)) (u v : V) :
    PNP.KKM13XorGraphSketchConnectivityCore.Adj E Prod.fst Prod.snd u v ↔
      PNP.HDT01LevelDoublingConnectivityCore.Adj E u v := by
  constructor
  · rintro ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl (by rw [← h1, ← h2]; exact hi)
    · exact Or.inr (by rw [← h1, ← h2]; exact hi)
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

/-- Connectivity of the edge-labelled view coincides with connectivity of the edge set. -/
theorem labelled_conn_iff {V : Type} (E : Finset (V × V)) (u v : V) :
    PNP.KKM13XorGraphSketchConnectivityCore.Conn E Prod.fst Prod.snd u v ↔
      PNP.HDT01LevelDoublingConnectivityCore.Conn E u v := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ((labelled_adj_iff E _ _).mp hbc)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ((labelled_adj_iff E _ _).mpr hbc)

/-- **Bridge 2 (the level-doubling forest certifies the `⊕`-sketch component test).** Under the
Holm–de Lichtenberg–Thorup invariant, the XOR of the `𝔽₂` incidence vectors of a vertex set `S`
(with every stored edge as its own identifier) vanishes if and only if `S` is closed under
connectivity in the maintained spanning forest: the deterministic forest and the randomized
sketch certify the same component structure. -/
theorem bridge_forest_certifies_xor_test {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : PNP.HDT01LevelDoublingConnectivityCore.LevelGraph V}
    (hG : PNP.HDT01LevelDoublingConnectivityCore.HDTInvariant n G) (S : Finset V) :
    (∑ v ∈ S, PNP.KKM13XorGraphSketchConnectivityCore.incVec G.edges Prod.fst Prod.snd v) = 0 ↔
      ∀ u ∈ S, ∀ v, PNP.HDT01LevelDoublingConnectivityCore.Conn G.tree u v → v ∈ S := by
  rw [PNP.KKM13XorGraphSketchConnectivityCore.xor_incVec_zero_iff_component_union G.edges
    Prod.fst Prod.snd hG.loopless S]
  constructor
  · intro h u hu v huv
    exact h u hu v ((labelled_conn_iff G.edges u v).mpr
      ((PNP.HDT01LevelDoublingConnectivityCore.hdt01_query_correct hG u v).mpr huv))
  · intro h u hu v huv
    exact h u hu v ((PNP.HDT01LevelDoublingConnectivityCore.hdt01_query_correct hG u v).mp
      ((labelled_conn_iff G.edges u v).mp huv))

section
open PNP.TurnstileFourierSubgroupCore PNP.LNW14LinearSketchCollapseCore
  PNP.KP20TurnstileROBPSeparationCore

/-- **Bridge 3 (turnstile linear sketching).** Graph `⊕`-sketches are linear sketches of the
edge turnstile stream reduced modulo `2`: insertions and deletions are the same XOR update
(`incVec_insert`, `incVec_erase`). On the live side, every turnstile algorithm computing a
function of the frequency vector collapses to a linear sketch (`LNW '14`), the stream length
determines the parity of the frequency vector, and order-sensitive edge-arrival predicates are
not linear sketches at all. -/
theorem bridge_turnstile_linear_sketching :
    (∀ {V ι : Type} [DecidableEq V] [DecidableEq ι] (E : Finset ι) (src dst : ι → V) (i : ι)
      (v : V),
      (i ∉ E → PNP.KKM13XorGraphSketchConnectivityCore.incVec (insert i E) src dst v =
        PNP.KKM13XorGraphSketchConnectivityCore.incVec E src dst v +
          PNP.KKM13XorGraphSketchConnectivityCore.touchVec src dst i v) ∧
      (i ∈ E → PNP.KKM13XorGraphSketchConnectivityCore.incVec (E.erase i) src dst v =
        PNP.KKM13XorGraphSketchConnectivityCore.incVec E src dst v +
          PNP.KKM13XorGraphSketchConnectivityCore.touchVec src dst i v)) ∧
    (∀ {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out),
      (∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) →
      ∃ (inst : Fintype (LNWQuot f)) (L : LinearSketch n (LNWQuot f) Out),
        @Fintype.card (LNWQuot f) inst ≤ A.numStates ∧ ∀ x : Fin n → Int, L.eval x = f x) ∧
    (∀ {n : Nat} (σ : TurnstileStream n), (σ.length : ZMod 2) = vecParity (freqVec σ)) ∧
    (∃ (edgePred : TurnstileStream 1 → Bool) (σ₁ σ₂ : TurnstileStream 1),
      σ₁.Perm σ₂ ∧ freqVec σ₁ = freqVec σ₂ ∧ edgePred σ₁ ≠ edgePred σ₂ ∧
      ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
        ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ edgePred σ) :=
  ⟨fun E src dst i v =>
    ⟨fun hi => PNP.KKM13XorGraphSketchConnectivityCore.incVec_insert E src dst i hi v,
     fun hi => PNP.KKM13XorGraphSketchConnectivityCore.incVec_erase E src dst i hi v⟩,
   fun f A hcorr => lnw14_turnstile_to_modular_sketch f A hcorr,
   PNP.TurnstileLinearSketchAndROBPAtlas.turnstile_sharpness_contrasts.2.2.2,
   PNP.TurnstileLinearSketchAndROBPAtlas.turnstile_sharpness_contrasts.2.2.1⟩

end

/-! ## Section 6: The `𝔽₂` / `Res(⊕)` Barrier Fence and Classical Barriers (Peano-Free) -/

/-- **Bridge 4 (`𝔽₂`-linearity fence).** The power of `⊕`-sketching is exactly `𝔽₂`-linear
cancellation, and `𝔽₂`-linear structure is algorithmically easy: the parallel-edge erasure
counterexample shows cancellation destroying information, and the live `Res(⊕)` / reduced
row-echelon engines (`PNP.RangeAvoidanceAndResXorAtlas.bridge_resxor_linear_algebra_core`) solve
and refute `𝔽₂`-linear systems efficiently. Nothing in this atlas yields `Res(⊕)` proof-size or
`𝔽₂`-circuit lower bounds. -/
theorem bridge_gf2_linearity_fence :
    ((PNP.KKM13XorGraphSketchConnectivityCore.boundary Finset.univ
        PNP.KKM13XorGraphSketchConnectivityCore.bridgeSrc
        PNP.KKM13XorGraphSketchConnectivityCore.bridgeDst ({0, 1} : Finset (Fin 4))).card = 2 ∧
      (∀ k : Fin 3, ∑ v ∈ ({0, 1} : Finset (Fin 4)),
        PNP.KKM13XorGraphSketchConnectivityCore.slotVec Finset.univ
          PNP.KKM13XorGraphSketchConnectivityCore.bridgeSrc
          PNP.KKM13XorGraphSketchConnectivityCore.bridgeDst
          PNP.KKM13XorGraphSketchConnectivityCore.bridgeKey v k = 0)) ∧
    (type_of% @PNP.RangeAvoidanceAndResXorAtlas.bridge_resxor_linear_algebra_core) :=
  ⟨⟨PNP.KKM13XorGraphSketchConnectivityCore.parallel_edge_erasure_counterexample.1,
    PNP.KKM13XorGraphSketchConnectivityCore.parallel_edge_erasure_counterexample.2.1⟩,
   @PNP.RangeAvoidanceAndResXorAtlas.bridge_resxor_linear_algebra_core⟩

/-- **Bridge 5 (classical barriers, Peano-free).** The data-structure lower bounds of this atlas
are information-theoretic counting arguments in the cell-probe model; they are fenced off from
circuit and proof-complexity lower bounds by the live algebrization barrier, the
Razborov–Rudich natural-proofs barrier, and the unprovability of witnessed circuit lower bounds
in `V⁰`. -/
theorem bridge_classical_barriers :
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional) :=
  ⟨@PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   @PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional⟩

/-! ## Section 7: Unified Peano-Free Atlas -/

/-- **Unified dynamic connectivity, sketching, and cell-probe atlas (Peano-free).** Packages
1. the dual asymmetric Pǎtraşcu–Demaine trade-offs and their polynomial separation corollaries;
2. the generalized rectangle-disjoint double counting behind them;
3. the semantic core of the permutation-grid reduction to dynamic connectivity;
4. the Holm–de Lichtenberg–Thorup level cap, query correctness, and amortized charging bound;
5. the Kapron–King–Mountjoy boundary identity, component test, and Borůvka halving;
6. the simple-graph precondition together with the parallel-edge erasure and adaptive
   sketch-reuse counterexamples. -/
theorem dynamic_connectivity_sketch_cell_probe_atlas :
    (type_of% @pd06_dual_asymmetric_tradeoff) ∧
    (type_of% @pd06_constant_time_forces_polynomial) ∧
    (type_of% @ivCard_sum_le_totalReads) ∧
    (type_of% @grid_conn_iff) ∧
    (type_of% @PNP.HDT01LevelDoublingConnectivityCore.hdt01_level_bound) ∧
    (type_of% @PNP.HDT01LevelDoublingConnectivityCore.hdt01_query_correct) ∧
    (type_of% @PNP.HDT01LevelDoublingConnectivityCore.hdt01_promotions_le) ∧
    (type_of% @PNP.KKM13XorGraphSketchConnectivityCore.sum_incVec_eq_boundary) ∧
    (type_of% @PNP.KKM13XorGraphSketchConnectivityCore.xor_incVec_zero_iff_component_union) ∧
    (type_of% @PNP.KKM13XorGraphSketchConnectivityCore.boruvka_halving) ∧
    (type_of% @PNP.KKM13XorGraphSketchConnectivityCore.slot_sketch_zero_iff_of_injOn) ∧
    (type_of% @PNP.KKM13XorGraphSketchConnectivityCore.parallel_edge_erasure_counterexample) ∧
    (type_of% @PNP.KKM13XorGraphSketchConnectivityCore.adaptive_reuse_failure) :=
  ⟨@pd06_dual_asymmetric_tradeoff, @pd06_constant_time_forces_polynomial,
   @ivCard_sum_le_totalReads, @grid_conn_iff,
   @PNP.HDT01LevelDoublingConnectivityCore.hdt01_level_bound,
   @PNP.HDT01LevelDoublingConnectivityCore.hdt01_query_correct,
   @PNP.HDT01LevelDoublingConnectivityCore.hdt01_promotions_le,
   @PNP.KKM13XorGraphSketchConnectivityCore.sum_incVec_eq_boundary,
   @PNP.KKM13XorGraphSketchConnectivityCore.xor_incVec_zero_iff_component_union,
   @PNP.KKM13XorGraphSketchConnectivityCore.boruvka_halving,
   @PNP.KKM13XorGraphSketchConnectivityCore.slot_sketch_zero_iff_of_injOn,
   PNP.KKM13XorGraphSketchConnectivityCore.parallel_edge_erasure_counterexample,
   @PNP.KKM13XorGraphSketchConnectivityCore.adaptive_reuse_failure⟩

/-! ## Section 8: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-conditional capstone.** The sole declaration of this four-module suite that
assumes `[FFL.Entailment.Consistent Peano]`: it pairs the Peano-free dual asymmetric trade-off
with the constructive active-variable SAT equivalence and the non-uniform
`diagonalHardLang ∉ P/poly` separation of
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and with the
four-barrier synthesis `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
Unrelativized `P` versus `NP` remains completely neutral and open. -/
theorem dynamic_connectivity_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    (type_of% @pd06_dual_asymmetric_tradeoff) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.1.1, hb.2.2.1.2.2, hb.2.2.2.1⟩,
   @pd06_dual_asymmetric_tradeoff⟩

end PNP.DynamicConnectivitySketchCellProbeAtlas
