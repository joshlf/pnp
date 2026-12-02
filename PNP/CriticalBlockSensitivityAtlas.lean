/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GoosPitassiTseitinAndTreeCPLB
import PNP.BSWWidthSizeAndExpanderRes
import PNP.LovaszSchrijverNOFLowerBoundsAtlas
import PNP.TreeVsDAGNearOptimalResolutionAtlas

/-!
# Atlas: Communication Lower Bounds via Critical Block Sensitivity (Göös–Pitassi)

This atlas packages a four-module development of Mika Göös and Toniann Pitassi,
*"Communication Lower Bounds via Critical Block Sensitivity"*, *SIAM Journal on Computing*
47(5):1778–1806 (2018), `doi:10.1137/16m1082007`; preliminary version in *Proceedings of the
46th Annual ACM Symposium on Theory of Computing (STOC 2014)*, pp. 847–856,
`doi:10.1145/2591796.2591838`.

## Architecture

1. `PNP.CriticalBlockSensitivityCore`: total search problems, critical inputs, the measure
   `cbs` exactly as in Definition 1 of the paper (a minimum over all solving functions of a
   maximum over critical inputs), the bound `cbs ≤ D^{dt}`, strong witnesses, CNF search, Tseitin
   search on arbitrary multigraphs (totality, the parity effect of flipping edges, the "move the
   violation" witness), and exact values `cbs = n` for the star and dipole Tseitin problems and
   the fan-in pebbling problem.
2. `PNP.GoosPitassiCBSLiftingEngine`: deterministic lifting with the index gadget (through the
   Göös–Pitassi–Watson theorem), the versatile gadget `VER`, public-coin protocols, the full
   Göös–Pitassi reduction from unique disjointness, Lindsey's lemma, the discrepancy method, the
   inner-product lower bound, and the `3 · D^{dt}` simulation.
3. `PNP.GoosPitassiTseitinAndTreeCPLB`: lifted Tseitin and pebbling bounds, the inner-product
   structure of the lifted dipole, semantic tree-like refutations with their balanced simulation
   by protocols, halfspace lines, and tree-like Cutting Planes size bounds.
4. `PNP.CriticalBlockSensitivityAtlas` (this module): the bundled statement
   `CriticalBlockSensitivityGP18Atlas`, its proof `critical_block_sensitivity_gp18_grand_atlas`,
   the published bridges, and small concrete instances.

## Honest Scope Notes

- **Unconditional.** Every field of the atlas except `rand_lifting_rel_udisj` is proved outright
  with the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
- **Gadget sizes.** Deterministic lifting uses the index gadget `Ind_m` with `m = M⁵` and
  `M ≥ 256 n`, so each coordinate costs `O(log n)` bits for Alice and `poly(n)` bits for Bob;
  the bound is `cbs(R) · log₂ M ≤ 2 · D(R ∘ Ind_m^n)`. The randomized results use the constant-size
  gadget `VER : ℤ₄ × ℤ₄ → {0, 1}` (two bits per party per coordinate).
- **Reduction choice.** The randomized engine is the paper's reduction from unique disjointness
  `UDISJ_k`, mechanized in full. The randomized `Ω(k)` bound for `UDISJ_k`
  (Kalyanasundaram–Schnitger, Razborov) is not proved; `rand_lifting_rel_udisj` therefore
  depends on the named hypothesis `UDisjHard`. Independently of it, the lifted dipole Tseitin
  problem computes inner product, so the inner-product discrepancy bound gives an unconditional
  randomized lower bound `(1 - 2ε)² · 2^k ≤ 4^{cost}` for that family.
- **Constants.** Deterministic: `k ≤ 2 · D` for the `VER`-lifted dipole and
  `k · log₂ M ≤ 2 · D` for index-lifted families. Tree-like Cutting Planes: `3^r < 2^r · L` once
  `2 (b + 1) r < k · log₂ M` (index) or `2 (b + 1) r < k` (`VER`), where `b` bounds the bit
  length of Alice-side coefficient sums.
- **Families.** The explicit Tseitin and pebbling instances have unbounded degree or fan-in. The
  bounded-degree κ-routable Tseitin bound and the pyramid pebbling bound of the paper
  (Theorems 3 and 4), the multi-party (number-on-forehead) version (Theorem 2), and the monotone
  circuit depth corollaries are outside this development.
-/

namespace PNP.CriticalBlockSensitivityAtlas

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (HasRelCCCost liftedRel)
open PNP.CriticalBlockSensitivityCore
open PNP.GoosPitassiCBSLiftingEngine
open PNP.GoosPitassiTseitinAndTreeCPLB

/-- The bundled statement of the atlas. Each field is a self-contained proposition; see the
module documentation for which field is conditional. -/
structure CriticalBlockSensitivityGP18Atlas : Prop where
  -- Critical block sensitivity lower-bounds decision-tree depth.
  cbs_le_dtDepth : type_of% @cbsGe_le_dtDepth
  -- The numeric form `cbs(R) ≤ D^{dt}(R)`.
  cbs_le_dt : type_of% @cbs_le_of_hasRelDTDepth
  -- A strong witness certifies `cbs ≥ k` for every solver.
  strong_witness : type_of% @cbsGe_of_strong
  -- Tseitin search is total for odd total charge.
  tseitin_total : type_of% @TseitinGraph.tseitin_total
  -- Disjoint blocks with odd degree at the unique violation certify `cbs ≥ k`.
  tseitin_odd_blocks : type_of% @TseitinGraph.tseitin_cbsGe_of_odd_blocks
  -- Exact critical block sensitivity of the star, dipole, and fan-in families.
  exact_values : (∀ k, cbs (tseitinStar k).tseitinSearch = k) ∧
    (∀ k, cbs (tseitinDipole k).tseitinSearch = k) ∧ (∀ k, cbs (pebFan k) = k + 1)
  -- Deterministic lifting with the index gadget.
  det_lifting : type_of% @gp_det_cbs_lifting
  -- The matching simulation upper bound for the index gadget.
  det_upper : type_of% @gp_det_upper
  -- `VER` embeds `AND`, is flippable, and is random-self-reducible.
  ver_versatile : (∀ a b : Bool, ver (bitZ a) (bitZ b) = (a && b)) ∧
    (∀ a b : ZMod 4, ver (a + 2) b = !ver a b) ∧
    (∀ (s : Bool × ZMod 4) (u v : ZMod 4), ver (rsrA s u) (rsrB s v) = ver u v) ∧
    (∀ u v u' v' : ZMod 4, ver u' v' = ver u v →
      ∃ s : Bool × ZMod 4, rsrA s u = u' ∧ rsrB s v = v') ∧
    (∀ (u v : ZMod 4) (s s' : Bool × ZMod 4),
      rsrA s u = rsrA s' u → rsrB s v = rsrB s' v → s = s')
  -- The Göös–Pitassi reduction from unique disjointness.
  gp_reduction : type_of% @gp_cbs_reduction
  -- Randomized lifting relative to the unique-disjointness hypothesis `UDisjHard`.
  rand_lifting_rel_udisj : type_of% @gp_rand_cbs_lifting_of_udisj
  -- Lindsey's lemma.
  lindsey : type_of% @lindsey_sq
  -- The randomized inner-product lower bound.
  ip_rand : type_of% @ip_rand_lower_bound
  -- The `3 · D^{dt}` simulation for `VER`.
  ver_upper : type_of% @ver_cc_upper
  -- Lifted star Tseitin with the index gadget.
  star_index_lb : type_of% @tseitinStar_index_lb
  -- Lifted fan-in pebbling with the index gadget.
  pebFan_index_lb : type_of% @pebFan_index_lb
  -- Lifted dipole Tseitin with `VER`: the randomized lower bound.
  dipole_ver_rand : type_of% @tseitinDipole_ver_rand_lb
  -- Lifted dipole Tseitin with `VER`: the deterministic lower bound.
  dipole_ver_det : type_of% @tseitinDipole_ver_det_lb
  -- Balanced simulation of semantic tree-like refutations.
  refTree_simulation : type_of% @RefTree.refTree_protocol
  -- Halfspace lines are decided with `b + 1` bits.
  halfspace_cost : type_of% @halfspaceProto_ccCost
  -- Tree-like Cutting Planes size bound for lifted star Tseitin (index gadget).
  treeCP_star : type_of% @treeCP_tseitinStar_index
  -- Tree-like Cutting Planes size bound for lifted dipole Tseitin (`VER`).
  treeCP_dipole : type_of% @treeCP_tseitinDipole_ver

/-- **Grand atlas.** Every field of `CriticalBlockSensitivityGP18Atlas` holds. -/
theorem critical_block_sensitivity_gp18_grand_atlas : CriticalBlockSensitivityGP18Atlas where
  cbs_le_dtDepth := @cbsGe_le_dtDepth
  cbs_le_dt := @cbs_le_of_hasRelDTDepth
  strong_witness := @cbsGe_of_strong
  tseitin_total := @TseitinGraph.tseitin_total
  tseitin_odd_blocks := @TseitinGraph.tseitin_cbsGe_of_odd_blocks
  exact_values := ⟨tseitinStar_cbs, tseitinDipole_cbs, pebFan_cbs⟩
  det_lifting := @gp_det_cbs_lifting
  det_upper := @gp_det_upper
  ver_versatile := ⟨ver_bitZ, ver_add_two, ver_rsr, rsr_exists, rsr_injective⟩
  gp_reduction := @gp_cbs_reduction
  rand_lifting_rel_udisj := @gp_rand_cbs_lifting_of_udisj
  lindsey := @lindsey_sq
  ip_rand := @ip_rand_lower_bound
  ver_upper := @ver_cc_upper
  star_index_lb := @tseitinStar_index_lb
  pebFan_index_lb := @pebFan_index_lb
  dipole_ver_rand := @tseitinDipole_ver_rand_lb
  dipole_ver_det := @tseitinDipole_ver_det_lb
  refTree_simulation := @RefTree.refTree_protocol
  halfspace_cost := @halfspaceProto_ccCost
  treeCP_star := @treeCP_tseitinStar_index
  treeCP_dipole := @treeCP_tseitinDipole_ver

/-- **Published bridges.** The deterministic query-to-communication lifting theorem of Göös,
Pitassi, and Watson used by `det_lifting`; the Ben-Sasson–Wigderson exponential resolution
lower bound for expander parity systems (a Tseitin-type family); the Beame–Pitassi–Segerlind
number-on-forehead inner-product bounds behind tree-like Lovász–Schrijver lower bounds; and the
tree-versus-DAG resolution atlas with its pebbling layer. -/
theorem gp18_published_bridges :
    type_of% @PNP.GPWQueryToCommLiftingTheorem.gpw_lifting_rel ∧
    type_of% @PNP.BSWWidthSizeAndExpanderRes.expanderMod2CNF_dagRes_lower_bound ∧
    type_of% @PNP.LovaszSchrijverNOFLowerBoundsAtlas.bps_lovasz_schrijver_nof_headline ∧
    type_of% @PNP.TreeVsDAGNearOptimalResolutionAtlas.tree_vs_dag_near_optimal_resolution_grand_atlas :=
  ⟨@PNP.GPWQueryToCommLiftingTheorem.gpw_lifting_rel,
    @PNP.BSWWidthSizeAndExpanderRes.expanderMod2CNF_dagRes_lower_bound,
    @PNP.LovaszSchrijverNOFLowerBoundsAtlas.bps_lovasz_schrijver_nof_headline,
    @PNP.TreeVsDAGNearOptimalResolutionAtlas.tree_vs_dag_near_optimal_resolution_grand_atlas⟩

/-! ## Concrete instances -/

/-- The Tseitin problem on the `5`-edge star has critical block sensitivity `5`, so every
decision tree solving it has depth at least `5`. -/
theorem star_five_cbs_and_depth {d : ℕ} (h : PNP.DeterministicQueryLiftingCore.HasRelDTDepth
    (tseitinStar 5).tseitinSearch d) : cbs (tseitinStar 5).tseitinSearch = 5 ∧ 5 ≤ d :=
  ⟨tseitinStar_cbs 5, (tseitinStar_cbs 5).symm ▸ cbs_le_of_hasRelDTDepth h⟩

/-- Every deterministic protocol for the `VER`-lifted Tseitin problem on the `16`-edge dipole
sends at least `8` bits, and `48` bits suffice. -/
theorem dipole_sixteen_ver_bounds :
    (∀ c, HasRelCCCost (liftVer (tseitinDipole 16).tseitinSearch) c → 8 ≤ c) ∧
    HasRelCCCost (liftVer (tseitinDipole 16).tseitinSearch) 48 := by
  refine ⟨fun c hc => ?_, tseitinDipole_ver_upper 16⟩
  have := tseitinDipole_ver_det_lb hc
  omega

/-- A public-coin protocol with error at most `1/4` for the `VER`-lifted Tseitin problem on the
`k`-edge dipole satisfies `2^k ≤ 4^{cost + 1}`. -/
theorem dipole_ver_quarter_error {k : ℕ}
    (P : RandProtocol (Fin k → ZMod 4) (Fin k → ZMod 4) Bool)
    (hP : P.ErrLe (liftVer (tseitinDipole k).tseitinSearch) (1 / 4)) :
    (2 : ℝ) ^ k ≤ 4 ^ (P.cost + 1) := by
  have h := tseitinDipole_ver_rand_lb P (1 / 4) (by norm_num) hP
  rw [pow_succ]
  norm_num at h ⊢
  linarith

end PNP.CriticalBlockSensitivityAtlas
