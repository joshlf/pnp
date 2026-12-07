/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BPSLovaszSchrijverLowerBounds
import PNP.ProofHardnessAmplificationAtlas

/-!
# Lovász–Schrijver & Multiparty NOF Lower Bounds Atlas

Capstone synthesis package for the Beame–Pitassi–Segerlind (2007) multiparty communication
complexity framework for tree-like Lovász–Schrijver (`Tree-LS`, `Tree-LS₊`) and degree-`d`
threshold (`Tree-Th(d)`) proof systems:

1. **`PNP.MultipartyNOFAndLSProtocolCore`:**
   - Exact finite `k`-party number-on-the-forehead (NOF) protocols, leaf cylinder-intersection
     partitions (`≤ 2 ^ cost`), and map/pullback combinators.
   - Explicit multilinear syntactic tree-like Lovász–Schrijver (`Tree-LS`) and semidefinite
     `Tree-LS₊` proof trees (with integer square cuts reconciled directly against
     `PNP.LovaszSchrijverPSDCore`), embedding `Tree-LS ⊆ Tree-LS₊ ⊆ Tree-Th(2)`, soundness, and
     the BPS proof-to-NOF-protocol simulations (`treeLS_to_nof_protocol`,
     `treeThD_to_nof_protocol`, `treeLSPlus_bounds_of_nof_search_lb`,
     `treeThD_bounds_of_nof_search_lb`).

2. **`PNP.BPSNOFDiscrepancyAndGIPBounds`:**
   - Exact finite NOF discrepancy and weighted generalized discrepancy lower bounds
     (`nof_approx_comm_lb_of_discrepancy`, `nof_comm_lb_of_discrepancy`,
     `nof_generalized_disc_lb`).
   - General `k`-party Babai–Nisan–Szegedy iterated Cauchy–Schwarz box-norm bounds
     (`bns_box_norm_bound`, `bns_box_norm_bound_at_zero`).
   - Unconditional `GIP_{n,k}` discrepancy and communication lower bounds (`ip_nof_comm_lb`,
     `gip3_nof_comm_lb`: `n ≤ 12 * π.cost + 2`, `gip_nof_comm_lb`: `n < 4 ^ m * (π.cost + 1)`).
   - Explicit binomial dual polynomial `orDualW d` on `{0, 1^2, ..., d^2}` (zero LP duality or
     real analysis), Walsh-Fourier BNS discrepancy on the indexing gadget, and unconditional
     `k`-party `DISJ_{k,N}` NOF lower bounds (`disj_nof_comm_lb`, `disj3_nof_comm_lb`:
     `Ω(N^{1/18})`).

3. **`PNP.BPSLovaszSchrijverLowerBounds`:**
   - Unconditional discharge of `BHPThKStrictHierarchyAndGaps.NOFSearchLB` on `H_{k, N}` for
     every `k ≥ 2` (`hForm_nofSearchLB_unconditional`, `hForm3_nofSearchLB_unconditional`).
   - Unconditional exponential size (`2^{Ω(N^{1/18} / b)}`) and rank (`Ω(N^{1/18} / b)`) lower
     bounds for `Tree-LS`, `Tree-LS₊`, and `Tree-Th(2)` on `H_{3, 262144 * d ^ 18}`, together
     with the equal-weight (`W = N`) superpolynomial separation against `Tree-Th(3)`
     (`hForm3_treeLSPlus_exp_lb`, `hForm3_treeLSPlus_beats_poly`).
   - Unconditional general-`k` strict threshold hierarchy `Th(k - 1) ⊊ Th(k)` and consistent
     rank-`ρ` semantic closures for every `k ≥ 2` (`unconditional_thK_strict_hierarchy`,
     `hForm_rank_closure_gap_unconditional`).
   - Direct `GIP_{n,k}` search lower bounds (`gipForm_nofSearchLB`), pure-CNF BPS transfer
     (`bps_cnf_treeLSPlus_lb_of_nof_search_lb`), and multi-system separation synthesis
     (`bps_multi_system_separations`).

4. **Neighboring Published Atlases:**
   - Links directly to `PNP.ProofHardnessAmplificationAtlas` (whose general-`k` `NOFSearchLB`
     assumption is unconditionally discharged here) and
     `PNP.SemiDefiniteInterpolationHorizonAtlas` (DAG `LS₀`/`LS`/`LS₊` hierarchy, `PHP_n`,
     monotone real/LP/SDP interpolation, and expander `𝔽₂`-Tseitin lower bounds).

## Scope

- All `GIP_{n,k}`, `DISJ_{k,N}`, `NOFSearchLB`, `Tree-LS`, `Tree-LS₊`, and `Tree-Th(k - 1)`
  lower bounds on `H_{k, N}` are completely unconditional with only standard Lean axioms
  (`propext`, `Quot.sound`, `Classical.choice`).
- As in deterministic `O(log W)`-bit threshold communication protocols, the `Tree-LS` /
  `Tree-LS₊` / `Tree-Th(d)` bounds apply to proofs with bounded integer coefficient weight
  `2 * W < 2 ^ b` (including equal-weight `W = N` where `b = O(log N)`).
- `H_{k, N}` consists of `N` width-`k` CNF clauses together with one degree-`k` threshold axiom
  `B`; for pure CNFs (all clauses degree `1`), `bps_cnf_treeLSPlus_lb_of_nof_search_lb` provides
  the general transfer from any 3-party NOF falsified-clause search lower bound.
- Tree-like lower bounds (`Tree-LS`, `Tree-LS₊`) are complementary to DAG `LS₊` bounds in
  `PNP.SemiDefiniteInterpolationHorizonAtlas`.

## References

- Paul Beame, Toniann Pitassi, and Nathan Segerlind, *Lower bounds for Lovász–Schrijver systems
  and beyond follow from multiparty communication complexity*, SIAM J. Comput. 37(3):845–869,
  2007 (prelim. version ICALP 2005).
- László Babai, Noam Nisan, and Mario Szegedy, *Multiparty protocols, pseudorandom generators for
  logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992.
- Paul Beame, Trinh Huynh, and Toniann Pitassi, *Hardness amplification in proof complexity*,
  STOC 2010, pp. 87–96.
- Toniann Pitassi and Nathan Segerlind, *Exponential lower bounds and integrality gaps for
  tree-like Lovász–Schrijver procedures*, SIAM J. Comput. 41(1):128–159, 2012.
-/

set_option maxHeartbeats 1600000

namespace PNP.LovaszSchrijverNOFLowerBoundsAtlas

open PNP.DegreeKThresholdAndCCProofCore
open PNP.BHPThKStrictHierarchyAndGaps
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.BPSLovaszSchrijverLowerBounds

/-- **Master Atlas Package (`LovaszSchrijverNOFLowerBoundsAtlasPackage`):**
Collects every core theorem across the NOF protocol/Tree-LS simulation layer, the BNS
discrepancy/`GIP_{n,k}`/`DISJ_{k,N}` lower-bound layer, the unconditional `Tree-LS`/`Tree-LS₊`/
`Tree-Th(k)` lower-bound and separation layer, and the neighboring hardness-amplification and
semidefinite-interpolation atlases. -/
structure LovaszSchrijverNOFLowerBoundsAtlasPackage : Prop where
  -- Leaf count bound `≤ 2 ^ cost` for NOF protocols.
  nofLeavesCard : type_of% @nofLeaves_length_le_two_pow_cost
  -- Every NOF protocol leaf defines a `k`-party cylinder intersection.
  nofLeavesCyl : type_of% @nofLeaves_are_cylinderIntersections
  -- NOF protocol leaves form an exact partition of the input domain.
  nofPartition : type_of% @nofProtocol_leaves_partition
  -- Monotonicity embedding `Tree-LS ⊆ Tree-LS₊`.
  lsEmbedsLSPlus :
    ∀ {V : Type} [DecidableEq V] {W : Nat} {Φ : List ((V → Bool) → Bool)},
      TreeLSProof W Φ → Nonempty (TreeLSPlusProof W Φ)
  -- Semantic embedding `Tree-LS₊ ⊆ Tree-Th(2)`.
  lsPlusEmbedsTh2 : type_of% @treeLSPlus_embeds_in_treeTh2
  -- Semantic soundness of `Tree-LS` and `Tree-LS₊`.
  lsPlusSound : type_of% @treeLSPlus_sound
  -- CNF unsatisfiability soundness of `Tree-LS` and `Tree-LS₊`.
  lsPlusCNFSound : type_of% @treeLSPlusCNF_sound
  -- Reconciliation of multilinear integer square cuts with `LovaszSchrijverPSDCore`.
  psdMatchesCore : type_of% @intSqCutMod01_matches_lovaszSchrijverPSD
  -- BPS 3-party NOF protocol simulation of `Tree-LS` and `Tree-LS₊`.
  treeLSToNOF : type_of% @treeLS_to_nof_protocol
  -- BPS `(d + 1)`-party NOF protocol simulation of `Tree-Th(d)`.
  treeThDToNOF : type_of% @treeThD_to_nof_protocol
  -- Contrapositive `Tree-LS`/`Tree-LS₊` size and rank bounds from 3-party NOF search bounds.
  treeLSBoundsOfNOF : type_of% @treeLSPlus_bounds_of_nof_search_lb
  -- Contrapositive `Tree-Th(d)` size and rank bounds from `(d + 1)`-party NOF search bounds.
  treeThDBoundsOfNOF : type_of% @treeThD_bounds_of_nof_search_lb
  -- Error-tolerant NOF discrepancy lower bound.
  nofApproxDiscLB : type_of% @nof_approx_comm_lb_of_discrepancy
  -- Exact NOF discrepancy lower bound.
  nofExactDiscLB : type_of% @nof_comm_lb_of_discrepancy
  -- Weighted generalized discrepancy lower bound.
  nofGenDiscLB : type_of% @nof_generalized_disc_lb
  -- General `k`-party Babai–Nisan–Szegedy box-norm bound.
  bnsBoxNorm : type_of% @bns_box_norm_bound
  -- Coordinate-`0`-inner BNS box-norm bound for asymmetric indexing domains.
  bnsBoxNormAtZero : type_of% @bns_box_norm_bound_at_zero
  -- Exact integer BNS discrepancy bound for `GIP_{n,k}`.
  gipBnsDisc : type_of% @gip_bns_discrepancy_bound
  -- Unconditional 2-party `IP_n` lower bound (`n ≤ 2 * cost`).
  ipNOFLB : type_of% @ip_nof_comm_lb
  -- Unconditional 3-party `GIP_{n,3}` lower bound (`n ≤ 12 * cost + 2`).
  gip3NOFLB : type_of% @gip3_nof_comm_lb
  -- Unconditional general-`k` `GIP_{n,k}` lower bound (`n < 4 ^ m * (cost + 1)`).
  gipNOFLB : type_of% @gip_nof_comm_lb
  -- Exact low-degree Walsh-Fourier orthogonality of the explicit `OR` dual `orDualFn d`.
  orDualFourierZero : type_of% @orDualFn_fourier_zero
  -- Exact `OR` correlation `2 * C(2d, d)` of `orDualFn d`.
  orDualCorr : type_of% @orDualFn_corr_or
  -- Unconditional NOF lower bound for `OR_{d^2} ∘ indEval`.
  indGadgetNOFLB : type_of% @indGadget_or_nof_comm_lb
  -- Unconditional general-`k` `DISJ_{k, N}` NOF lower bound (`Ω(N^{ε_k})`).
  disjNOFLB : type_of% @disj_nof_comm_lb
  -- Unconditional 3-party `DISJ_{3, 262144 * d ^ 18}` NOF lower bound (`Ω(N^{1/18})`).
  disj3NOFLB : type_of% @disj3_nof_comm_lb
  -- Unconditional discharge of `NOFSearchLB k (bpsDisjN (k - 1) d) d` for all `k ≥ 2`.
  hFormNOFUncond : type_of% @hForm_nofSearchLB_unconditional
  -- Unconditional discharge of `NOFSearchLB 3 (262144 * d ^ 18) d`.
  hForm3NOFUncond : type_of% @hForm3_nofSearchLB_unconditional
  -- Unconditional exponential `Tree-LS` and `Tree-LS₊` lower bounds on `H_{3, N}`.
  treeLSPlusExpLB : type_of% @hForm3_treeLSPlus_exp_lb
  -- Named specialization to `Tree-LS`.
  treeLSExpLB : type_of% @hForm3_treeLS_exp_lb
  -- Named specialization to semidefinite `Tree-LS₊`.
  treeLSPlusOnlyExpLB : type_of% @hForm3_treeLSPlus_only_exp_lb
  -- Equal-weight superpolynomial separation `Tree-LS` / `Tree-LS₊` vs `Tree-Th(3)`.
  treeLSPlusBeatsPoly : type_of% @hForm3_treeLSPlus_beats_poly
  -- Unconditional `Tree-Th(k - 1)` rank and tree-size lower bounds on `H_{k, N}`.
  treeThDUncondBounds : type_of% @hForm_treeThD_unconditional_bounds
  -- Unconditional rank-closure consistency gap for every `k ≥ 2`.
  rankClosureGapUncond : type_of% @hForm_rank_closure_gap_unconditional
  -- Unconditional strict `Th(k - 1) ⊊ Th(k)` hierarchy for every `k ≥ 2`.
  strictThKHierarchy : type_of% @unconditional_thK_strict_hierarchy
  -- Unconditional `GIP_{n,k}` search lower bound on `gipForm`.
  gipFormSearchLB : type_of% @gipForm_nofSearchLB
  -- Pure-CNF BPS transfer from 3-party NOF search lower bounds to `Tree-LS` / `Tree-LS₊`.
  cnfTransfer : type_of% @bps_cnf_treeLSPlus_lb_of_nof_search_lb
  -- Multi-system separation context (`Tree-CP`, `DAG-CP`, `DAGRes`, `LS₊` DAG, `SoS`, `fMC`).
  multiSystemSeps : type_of% @bps_multi_system_separations
  -- Neighboring proof-complexity hardness-amplification atlas.
  hardnessAmpAtlas : PNP.ProofHardnessAmplificationAtlas.ProofHardnessAmplificationAtlasPackage
  -- Neighboring semidefinite and Lovász–Schrijver DAG interpolation atlas.
  sdpHorizonAtlas :
    type_of% @PNP.SemiDefiniteInterpolationHorizonAtlas.ls_lsplus_dag_interpolation_grand_atlas

/-- **Master Lovász–Schrijver & Multiparty NOF Lower Bounds Atlas
(`lovasz_schrijver_nof_lower_bounds_atlas`):**
Witnesses `LovaszSchrijverNOFLowerBoundsAtlasPackage` with zero sorrys and standard Lean axioms
only. -/
theorem lovasz_schrijver_nof_lower_bounds_atlas : LovaszSchrijverNOFLowerBoundsAtlasPackage where
  nofLeavesCard := @nofLeaves_length_le_two_pow_cost
  nofLeavesCyl := @nofLeaves_are_cylinderIntersections
  nofPartition := @nofProtocol_leaves_partition
  lsEmbedsLSPlus := fun π => ⟨treeLS_embeds_in_treeLSPlus π⟩
  lsPlusEmbedsTh2 := @treeLSPlus_embeds_in_treeTh2
  lsPlusSound := @treeLSPlus_sound
  lsPlusCNFSound := @treeLSPlusCNF_sound
  psdMatchesCore := @intSqCutMod01_matches_lovaszSchrijverPSD
  treeLSToNOF := @treeLS_to_nof_protocol
  treeThDToNOF := @treeThD_to_nof_protocol
  treeLSBoundsOfNOF := @treeLSPlus_bounds_of_nof_search_lb
  treeThDBoundsOfNOF := @treeThD_bounds_of_nof_search_lb
  nofApproxDiscLB := @nof_approx_comm_lb_of_discrepancy
  nofExactDiscLB := @nof_comm_lb_of_discrepancy
  nofGenDiscLB := @nof_generalized_disc_lb
  bnsBoxNorm := @bns_box_norm_bound
  bnsBoxNormAtZero := @bns_box_norm_bound_at_zero
  gipBnsDisc := @gip_bns_discrepancy_bound
  ipNOFLB := @ip_nof_comm_lb
  gip3NOFLB := @gip3_nof_comm_lb
  gipNOFLB := @gip_nof_comm_lb
  orDualFourierZero := @orDualFn_fourier_zero
  orDualCorr := @orDualFn_corr_or
  indGadgetNOFLB := @indGadget_or_nof_comm_lb
  disjNOFLB := @disj_nof_comm_lb
  disj3NOFLB := @disj3_nof_comm_lb
  hFormNOFUncond := @hForm_nofSearchLB_unconditional
  hForm3NOFUncond := @hForm3_nofSearchLB_unconditional
  treeLSPlusExpLB := @hForm3_treeLSPlus_exp_lb
  treeLSExpLB := @hForm3_treeLS_exp_lb
  treeLSPlusOnlyExpLB := @hForm3_treeLSPlus_only_exp_lb
  treeLSPlusBeatsPoly := @hForm3_treeLSPlus_beats_poly
  treeThDUncondBounds := @hForm_treeThD_unconditional_bounds
  rankClosureGapUncond := @hForm_rank_closure_gap_unconditional
  strictThKHierarchy := @unconditional_thK_strict_hierarchy
  gipFormSearchLB := @gipForm_nofSearchLB
  cnfTransfer := @bps_cnf_treeLSPlus_lb_of_nof_search_lb
  multiSystemSeps := @bps_multi_system_separations
  hardnessAmpAtlas := PNP.ProofHardnessAmplificationAtlas.proof_hardness_amplification_atlas
  sdpHorizonAtlas :=
    PNP.SemiDefiniteInterpolationHorizonAtlas.ls_lsplus_dag_interpolation_grand_atlas

/-- **Elementary Headline Theorem (`bps_lovasz_schrijver_nof_headline`):**
Restates the four main unconditional theorems in self-contained elementary terms:
1. **Multiparty `GIP_{n,k}` NOF lower bound:** for all `m ≥ 1`, every `(m + 1)`-party NOF
   protocol computing `GIP_{n, m + 1}` satisfies `n < 4 ^ m * (π.cost + 1)` (and for `k = 3`,
   `n ≤ 12 * π.cost + 2`).
2. **Multiparty `DISJ_{k, N}` NOF lower bound:** for all `m_p ≥ 1` and `d ≥ 4`, every
   `(m_p + 1)`-party NOF protocol computing `DISJ_{m_p + 1, bpsDisjN m_p d}` costs at least `d`
   (and for `k = 3`, `d ≤ π.cost` on `N = 262144 * d ^ 18`, i.e., `Ω(N^{1/18})`).
3. **Unconditional exponential `Tree-LS` and `Tree-LS₊` lower bounds vs `Tree-Th(3)`:** for
   every `d ≥ 4`, `N = 262144 * d ^ 18`, `H_{3, N}` has a `Tree-Th(3)` refutation of weight `N`,
   depth `⌈log₂ N⌉ + 1`, and size `2 ^ (⌈log₂ N⌉ + 1) + 1`, while every `Tree-LS` and
   semidefinite `Tree-LS₊` refutation with weights `5 ≤ W`, `2 * W < 2 ^ b` has rank
   `d ≤ 3 * b * depth` and exponential tree size `3 ^ t < 2 ^ t * size` whenever
   `3 * b * (t + 3) < d` (beating every fixed polynomial at equal weight `W = N`).
4. **Unconditional strict threshold hierarchy `Th(k - 1) ⊊ Th(k)` for all `k ≥ 2`:** for every
   `k ≥ 2` and `d ≥ 4`, `H_{k, bpsDisjN (k - 1) d}` has a `Tree-Th(k)` refutation of depth
   `⌈log₂ N⌉ + 1`, while every `Tree-Th(k - 1)` refutation with weights `2 * k - 1 ≤ W`,
   `2 * W < 2 ^ b` has rank `d ≤ k * b * T.depth` and `3 ^ t < 2 ^ t * T.axLeaves` whenever
   `k * b * (t + 3) < d`. -/
theorem bps_lovasz_schrijver_nof_headline :
    ((∀ (m n : Nat), 1 ≤ m →
        ∀ π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool,
          (∀ x, π.eval x = gip (m + 1) n x) → n < 4 ^ m * (π.cost + 1)) ∧
      (∀ (n : Nat) (π : NOFProtocol 3 (fun _ => Fin n → Bool) Bool),
        (∀ x, π.eval x = gip 3 n x) → n ≤ 12 * π.cost + 2)) ∧
    ((∀ (m_p d : Nat), 1 ≤ m_p → 4 ≤ d →
        ∀ π : NOFProtocol (m_p + 1) (fun _ => Fin (bpsDisjN m_p d) → Bool) Bool,
          (∀ x, π.eval x = disj (m_p + 1) (bpsDisjN m_p d) x) → d ≤ π.cost) ∧
      (∀ (d : Nat), 4 ≤ d →
        ∀ π : NOFProtocol 3 (fun _ => Fin (262144 * d ^ 18) → Bool) Bool,
          (∀ x, π.eval x = disj 3 (262144 * d ^ 18) x) → d ≤ π.cost)) ∧
    ((∀ (d : Nat), 4 ≤ d →
        let N := 262144 * d ^ 18
        (∃ T : SemTree (HVar 3 N → Bool),
          ThKRefutation 3 N (hForm 3 N) T ∧
          T.depth = Nat.clog 2 N + 1 ∧
          T.size = 2 ^ (Nat.clog 2 N + 1) + 1) ∧
        ∀ (allowPSD : Bool) (W b : Nat), 5 ≤ W → 2 * W < 2 ^ b →
          ∀ π_ls : TreeLSRefutation allowPSD W (hForm 3 N),
            d ≤ 3 * b * π_ls.deriv.depth ∧
            (∀ t, 3 * b * (t + 3) < d →
              3 ^ t < 2 ^ t * π_ls.deriv.axLeaves ∧ 3 ^ t < 2 ^ t * π_ls.deriv.size)) ∧
      (∀ c deg : Nat, ∃ d : Nat, 4 ≤ d ∧
        ∀ (allowPSD : Bool) (π_ls : TreeLSRefutation allowPSD (262144 * d ^ 18)
          (hForm 3 (262144 * d ^ 18))),
          c * (262144 * d ^ 18 + 2) ^ deg < π_ls.deriv.size)) ∧
    (∀ (k d : Nat), 2 ≤ k → 4 ≤ d →
      let N := bpsDisjN (k - 1) d
      (∃ T : SemTree (HVar k N → Bool),
        ThKRefutation k N (hForm k N) T ∧ T.depth = Nat.clog 2 N + 1) ∧
      ∀ (W b : Nat), 2 * k - 1 ≤ W → 2 * W < 2 ^ b →
        ∀ T : SemTree (HVar k N → Bool), ThKRefutation (k - 1) W (hForm k N) T →
          d ≤ (k * b) * T.depth ∧
          ∀ t, (k * b) * (t + 3) < d → 3 ^ t < 2 ^ t * T.axLeaves) := by
  refine ⟨⟨fun m n hm π h => gip_nof_comm_lb hm n π h,
      fun n π h => gip3_nof_comm_lb n π h⟩,
    ⟨fun m_p d hm hd π h => disj_nof_comm_lb hm hd π h,
      fun d hd π h => disj3_nof_comm_lb hd π h⟩,
    ⟨fun d hd => ?_, fun c deg => ?_⟩,
    fun k d hk hd => ?_⟩
  · have hNpos : 1 ≤ 262144 * d ^ 18 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    exact ⟨hForm_thK_refutation 3 (262144 * d ^ 18) (by decide) hNpos,
      fun allowPSD W b hW hb π_ls =>
        ⟨(hForm3_treeLSPlus_exp_lb hd hW hb π_ls).1,
         (hForm3_treeLSPlus_exp_lb hd hW hb π_ls).2.1⟩⟩
  · obtain ⟨d, hd, _, hlb⟩ := hForm3_treeLSPlus_beats_poly c deg
    exact ⟨d, hd, hlb⟩
  · obtain ⟨⟨T, hT, hdep, _⟩, hlb, _⟩ := unconditional_thK_strict_hierarchy.2 k d hk hd
    exact ⟨⟨T, hT, hdep⟩, fun W b hW hb T' hT' => ⟨(hlb W b hW hb T' hT').1,
      (hlb W b hW hb T' hT').2.1⟩⟩

end PNP.LovaszSchrijverNOFLowerBoundsAtlas
