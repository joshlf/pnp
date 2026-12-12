/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJW16GadgetAndBenesRoutabilityCore
import PNP.GJW16HomogeneityAndTseitinInfoLBCore
import PNP.GJW16IndSetPolytopeAndQueryLBTheorem
import PNP.GoosPitassiTseitinAndTreeCPLB
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.HHL20SignRankVsDiscrepancyAtlas

/-!
# Atlas: Extension Complexity of Independent Set Polytopes & Optimal `Ω(n)` Tseitin Query LB (`GJW16`)

This synthesis atlas unifies the strictly additive, zero-black-box four-module formalization of
Mika Göös, Rahul Jain, and Thomas Watson, *"Extension Complexity of Independent Set Polytopes"*
(*FOCS 2016*, `https://doi.org/10.1109/FOCS.2016.67`; *SIAM J. Comput.* 47(1):241–269, 2018,
`https://doi.org/10.1137/16M109884X`; `https://doi.org/10.48550/arXiv.1604.07062`), using zero
direct `Mathlib` imports (`PNP.*` only) and only standard Lean 4 axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Architecture

1. `PNP.GJW16GadgetAndBenesRoutabilityCore`: defines the `8 × 8` gadget `gjwGadget`, involutive
   flips `aliceFlip`/`bobFlip`, transitive symmetry, all `192` windows (`windowsOf`), closed-form
   directed flips (`directedLeft`/`directedDiag`/`directedUp`), uniqueness of stretched AND/NAND
   embeddings (with the `4 × 4` refutation `gadget4_no_stretched_and_nand`), explicit `L = 192`
   Eulerian tours and `384`-step walk marginals (`eulerTour_verified`, `gadgetWalk_endpoints_count`,
   `gadgetWalk_step_count`), Tseitin parity/cycle-space invariants (`violSet_odd_card`,
   `exists_edgeAssign_with_violSet`, `card_assignsWithViol`), and the explicit connected `4`-regular
   wrapped Beneš butterfly graph `benesButterflyGraph d hd` proven `(2^(d - 1) - 1)`-routable
   (`benesButterflyGraph_kRoutable`) directly atop `Valiant76BenesSwitchNetworkCore`.
2. `PNP.GJW16HomogeneityAndTseitinInfoLBCore`: proves inline TV/Pinsker/Jensen/direct-sum bounds,
   `claim9_pointwise_algebra`, `fano_pointwise_budget`, the multi-gadget Homogeneity Lemma
   (`homogeneity_expectation_lb` with explicit constant `384 · √(2 · I)`,
   `homogeneity_high_prob_corollary`, `homogeneity_block_expectation`), Eulerian smoothing
   (`smoothNonnegFactor_eulerian_inv`, `rectWeight_flipMultiWin_eulerian`,
   `rectWeight_grid_prod_eq`, `rectWeight_disjoint_of_one_viol`), and the non-asymptotic all-`k ≥ 3`
   `1-vs-3` (`one_vs_three_expectation_lb`) and `3-vs-7` (`three_vs_seven_expectation_lb`) bounds.
3. `PNP.GJW16IndSetPolytopeAndQueryLBTheorem`: formalizes the cyclic Fano plane `PG(2, 2)`
   (`fano_verified`), proves `Theorem 3` (`gjw16_theorem3_tseitin_nonneg_rank_lb`), `Corollary 4`
   (`gjw16_corollary4_benes_nonneg_rank_lb`), monotone CSP-SAT and the bounded-degree conflict graph
   `K` (`cspConflictAdj_degree_le` `≤ 20479`), repaired `Fact 2` relaxation transfer
   (`polyhedralEF_relaxation_yields_nonnegFactor`), **`Theorem 1`**
   (`gjw16_theorem1_indSet_polytope_ef_lb`, `2 ^ Ω(N / log N)` independent-set polytope extension
   complexity), **`Theorem 13`** (`gjw16_theorem13_tseitin_conical_junta_lb` and unconditional
   instantiation `gjw16_theorem13_expander_family` on `Urquhart87` expanders), the randomized
   decision tree → `(1 ± ε)` conical junta compiler (`randDT_to_approx_conicalJunta_spec`,
   `gjw16_tseitin_rand_query_lb`, resolving the Lovász–Naor–Newman–Wigderson conjecture), and all
   five sharp boundary refutations.
4. `PNP.GJW16IndSetExtensionComplexityAtlas` (this module): verifies concrete kernel `decide`
   witnesses, bridges `PolyhedralEF` to `PSDMatFactor` via `RothvossMatchingPolytopeEFLBCore`,
   bundles all flagship theorems in `GJW16IndSetExtensionComplexityAtlasPackage`, constructs
   clocked `Type 0` `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` evaluators for `gjwGadget` and
   its `aliceFlip` negation via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`, connects
   Peano-freely to live Tseitin/lifting/EF anchors and all four complexity barriers, and isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final capstone
   `gjw16_grand_barrier_and_escape_capstone`.
-/

set_option autoImplicit false

namespace PNP.GJW16IndSetExtensionComplexityAtlas

open PNP.GJW16GadgetAndBenesRoutabilityCore
open PNP.GJW16HomogeneityAndTseitinInfoLBCore
open PNP.GJW16IndSetPolytopeAndQueryLBTheorem

/-! ## Section 1: Concrete Kernel Witnesses, PSD Bridge, & Master `GJW16` Theorem Package -/

/-- **Concrete Kernel-Checked `GJW16` Witnesses (`concrete_gjw16_witnesses`):**
Verifies exact evaluations of `gjwGadget`, `aliceFlip`, `windowsOf_card = 96`, cyclic Fano plane
`PG(2, 2)` incidence (`fano_verified`), the `d = 3` Beneš butterfly graph dimensions (`40` vertices,
`80` edges), odd `k - 1` parity at `k = 4`, and `Nat.choose 3 5 = 0`. -/
theorem concrete_gjw16_witnesses :
    gjwGadget 0 0 = false ∧
    gjwGadget 1 0 = true ∧
    gjwGadget (aliceFlip 3) 5 = !gjwGadget 3 5 ∧
    (windowsOf false).card = 96 ∧
    (windowsOf true).card = 96 ∧
    type_of% @fano_verified ∧
    (benesButterflyGraph 3 (by decide)).numV = 40 ∧
    (benesButterflyGraph 3 (by decide)).numE = 80 ∧
    2 * ((4 - 1) / 2) ≠ 4 - 1 ∧
    Nat.choose 3 5 = 0 :=
  ⟨by decide, by decide, by decide, windowsOf_card false, windowsOf_card true, fano_verified,
   by decide, by decide, by decide, by decide⟩

/-- **Independent-Set Polytope EF → PSD Factorization Anchor (`gjw16_ef_to_psd_anchor`):**
Every size-`r` polyhedral extended formulation of `P_K` (directly or via `Fact 2` Farkas domination
of outer polyhedron `Q`) yields an explicit positive-semidefinite factorization (`PSDMatFactor`) of
the slack matrix `polytopeSlackMat` of rank `r` (resp. `r + 1`) via
`RothvossMatchingPolytopeEFLBCore.nonnegMatFactor_to_psdMatFactor`. -/
theorem gjw16_ef_to_psd_anchor (G : PNP.Urquhart87ExpanderTseitinCore.UrqGraph)
    (σ : PNP.Urquhart87ExpanderTseitinCore.VertexCharge G.numV) :
    (∀ {r : ℕ},
      PNP.RothvossMatchingPolytopeEFLBCore.PolyhedralEF
        (cspIndSetPolyA G σ) (cspIndSetPolyB G) (cspIndSetVerts G) r →
      Nonempty (PNP.RothvossMatchingPolytopeEFLBCore.PSDMatFactor
        (PNP.RothvossMatchingPolytopeEFLBCore.polytopeSlackMat
          (cspIndSetPolyA G σ) (cspIndSetPolyB G) (cspIndSetVerts G)) r)) ∧
    (∀ {RP r : ℕ} {aP : Fin RP → Fin (Fintype.card (CSPBit G)) → ℝ} {bP : Fin RP → ℝ}
      (_E : PNP.RothvossMatchingPolytopeEFLBCore.PolyhedralEF aP bP (cspIndSetVerts G) r)
      (lam : Fin (8 ^ G.numE) → Fin RP → ℝ) (shift : Fin (8 ^ G.numE) → ℝ),
      (∀ j i, 0 ≤ lam j i) → (∀ j, 0 ≤ shift j) →
      (∀ j p, ∑ i : Fin RP, lam j i * aP i p = cspIndSetPolyA G σ j p) →
      (∀ j, (∑ i : Fin RP, lam j i * bP i) + shift j = cspIndSetPolyB G j) →
      Nonempty (PNP.RothvossMatchingPolytopeEFLBCore.PSDMatFactor
        (PNP.RothvossMatchingPolytopeEFLBCore.polytopeSlackMat
          (cspIndSetPolyA G σ) (cspIndSetPolyB G) (cspIndSetVerts G)) (r + 1))) :=
  ⟨fun E =>
    ⟨PNP.RothvossMatchingPolytopeEFLBCore.nonnegMatFactor_to_psdMatFactor
      (PNP.RothvossMatchingPolytopeEFLBCore.polyhedralEF_yields_nonnegMatFactor E)⟩,
   fun E lam shift hlam hsh hda hdb =>
    ⟨PNP.RothvossMatchingPolytopeEFLBCore.nonnegMatFactor_to_psdMatFactor
      (polyhedralEF_relaxation_yields_nonnegFactor E lam shift hlam hsh hda hdb)⟩⟩

/-- Master theorem bundle covering every core lemma, main theorem (`Theorem 1`, `Theorem 3`,
`Corollary 4`, `Theorem 13`, LNNW95 randomized query LB), Beneš `k`-routability construction,
and all five formal boundary refutations across `GJW16`
(`https://doi.org/10.1109/FOCS.2016.67`, `https://doi.org/10.1137/16M109884X`). -/
structure GJW16IndSetExtensionComplexityAtlasPackage : Prop where
  -- Gadget symmetry, balance (`32`/`32`), and transitive symmetry group.
  gadget_symm : type_of% @gjwGadget_symm
  gadget_balanced : type_of% @gjwGadget_balanced
  gadget_transitive_symm : type_of% @gjwGadget_transitive_symmetry
  -- `192` windows (`96` per output bit), stretched AND/NAND uniqueness, bijections, cut-and-paste.
  windows_card : type_of% @windowsOf_card
  directed_stretched : type_of% @directed_isStretchedAndNand
  stretched_unique : type_of% @stretched_embedding_unique
  directed_bijective : type_of% @directed_flips_bijective
  directed_cut_and_paste : type_of% @directedDiag_cut_and_paste
  window_membership : type_of% @window_membership_counts
  -- Negative control: the `4 × 4` gadget admits zero stretched AND/NAND embeddings.
  gadget4_refutation : type_of% @gadget4_no_stretched_and_nand
  -- Explicit `L = 192` Eulerian tours and `Claim 12` walk marginals (`384` steps).
  euler_tour_verified : type_of% @eulerTour_verified
  walk_endpoints : type_of% @gadgetWalk_endpoints_count
  walk_steps : type_of% @gadgetWalk_step_count
  -- Tseitin parity/cycle-space calculus.
  viol_odd_card : type_of% @violSet_odd_card
  exists_viol_assign : type_of% @exists_edgeAssign_with_violSet
  card_viol_coset : type_of% @card_assignsWithViol
  -- Explicit connected `4`-regular wrapped Beneš butterfly graph `(2^(d - 1) - 1)`-routability.
  benes_four_regular : type_of% @benesButterflyGraph_isRegular_four
  benes_connected : type_of% @benesButterflyGraph_isConnected
  benes_k_routable :
    ∀ (d : ℕ) (hd : 2 ≤ d), Nonempty (KRoutable (benesButterflyGraph d hd) (2 ^ (d - 1) - 1))
  -- Direct-sum, `Claim 9` algebra, `Fano` pointwise budget, and Homogeneity Lemma (`384 √(2I)`).
  direct_sum_blocks : type_of% @direct_sum_disjoint_blocks
  claim9_algebra : type_of% @claim9_pointwise_algebra
  fano_budget : type_of% @fano_pointwise_budget
  homogeneity_exp : type_of% @homogeneity_expectation_lb
  homogeneity_high_prob : type_of% @homogeneity_high_prob_corollary
  homogeneity_block : type_of% @homogeneity_block_expectation
  -- Eulerian smoothing & `1-vs-3` / `3-vs-7` non-asymptotic bounds.
  smooth_eulerian_inv : type_of% @smoothNonnegFactor_eulerian_inv
  rect_eulerian_inv : type_of% @rectWeight_flipMultiWin_eulerian
  rect_grid_prod : type_of% @rectWeight_grid_prod_eq
  rect_disjoint_one_viol : type_of% @rectWeight_disjoint_of_one_viol
  one_vs_three_lb : type_of% @one_vs_three_expectation_lb
  three_vs_seven_lb : type_of% @three_vs_seven_expectation_lb
  -- Cyclic Fano plane `PG(2, 2)`, `Theorem 3`, and `Corollary 4`.
  fano_plane : type_of% @fano_verified
  theorem3_nonneg_rank_lb : type_of% @gjw16_theorem3_tseitin_nonneg_rank_lb
  corollary4_benes_lb : type_of% @gjw16_corollary4_benes_nonneg_rank_lb
  -- Monotone CSP-SAT, conflict graph `K` (`Δ ≤ 20479`), valid inequalities `(2)`, and `Theorem 1`.
  csp_bit_card : type_of% @card_cspBit_of_isRegular_four
  csp_sat_monotone : type_of% @cspSat_monotone
  csp_alice_minterm : type_of% @aliceCSP_isMinterm
  csp_bob_false : type_of% @cspSat_bobCSP_false
  csp_witness_count : type_of% @card_csp_witnesses_eq_violSet
  conflict_degree_le : type_of% @cspConflictAdj_degree_le
  indset_max_iff_alice : type_of% @indSet_card_eq_iff_aliceIndSet
  indset_valid_eq2 : type_of% @indSet_valid_ineq
  indset_slack_eq : type_of% @polytopeSlackMat_cspIndSet_eq_tseitin
  indset_poly_sound : type_of% @cspIndSetPoly_sound
  indset_ef_to_psd : type_of% @gjw16_ef_to_psd_anchor
  theorem1_indset_ef_lb : type_of% @gjw16_theorem1_indSet_polytope_ef_lb
  -- `Claim 14`, `Lemma 16`/`Claim 17`, `Theorem 13`, `Urquhart87` family, & LNNW95 query LB.
  claim14_giant_comp : type_of% @exists_giant_component_avoid
  lemma16_cube_ratio : type_of% @cube_mu5_ge_ratio_mu3
  theorem13_conical_junta_lb : type_of% @gjw16_theorem13_tseitin_conical_junta_lb
  theorem13_urq87_family : type_of% @gjw16_theorem13_expander_family
  rand_dt_compiler : type_of% @randDT_to_approx_conicalJunta_spec
  lnnw95_rand_query_lb : type_of% @gjw16_tseitin_rand_query_lb
  -- All five formal boundary refutations.
  refute_sec44_r1 : type_of% @refutation_sec44_r_eq_one
  refute_sec67_odd_km1 : type_of% @refutation_sec67_odd_k_minus_one
  refute_sec64_k2_fano : type_of% @refutation_sec64_k_eq_two_no_fano
  refute_sec72_eps_quarter : type_of% @refutation_sec72_eps_quarter_and_n3
  refute_claim14_equal_cut : type_of% @refutation_claim14_equal_halves_cut

/-- Canonical inhabited witness of `GJW16IndSetExtensionComplexityAtlasPackage` verified using only
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem gjw16_indset_extension_complexity_grand_atlas :
    GJW16IndSetExtensionComplexityAtlasPackage where
  gadget_symm := @gjwGadget_symm
  gadget_balanced := @gjwGadget_balanced
  gadget_transitive_symm := @gjwGadget_transitive_symmetry
  windows_card := @windowsOf_card
  directed_stretched := @directed_isStretchedAndNand
  stretched_unique := @stretched_embedding_unique
  directed_bijective := @directed_flips_bijective
  directed_cut_and_paste := @directedDiag_cut_and_paste
  window_membership := @window_membership_counts
  gadget4_refutation := @gadget4_no_stretched_and_nand
  euler_tour_verified := @eulerTour_verified
  walk_endpoints := @gadgetWalk_endpoints_count
  walk_steps := @gadgetWalk_step_count
  viol_odd_card := @violSet_odd_card
  exists_viol_assign := @exists_edgeAssign_with_violSet
  card_viol_coset := @card_assignsWithViol
  benes_four_regular := @benesButterflyGraph_isRegular_four
  benes_connected := @benesButterflyGraph_isConnected
  benes_k_routable := fun d hd => ⟨benesButterflyGraph_kRoutable d hd⟩
  direct_sum_blocks := @direct_sum_disjoint_blocks
  claim9_algebra := @claim9_pointwise_algebra
  fano_budget := @fano_pointwise_budget
  homogeneity_exp := @homogeneity_expectation_lb
  homogeneity_high_prob := @homogeneity_high_prob_corollary
  homogeneity_block := @homogeneity_block_expectation
  smooth_eulerian_inv := @smoothNonnegFactor_eulerian_inv
  rect_eulerian_inv := @rectWeight_flipMultiWin_eulerian
  rect_grid_prod := @rectWeight_grid_prod_eq
  rect_disjoint_one_viol := @rectWeight_disjoint_of_one_viol
  one_vs_three_lb := @one_vs_three_expectation_lb
  three_vs_seven_lb := @three_vs_seven_expectation_lb
  fano_plane := @fano_verified
  theorem3_nonneg_rank_lb := @gjw16_theorem3_tseitin_nonneg_rank_lb
  corollary4_benes_lb := @gjw16_corollary4_benes_nonneg_rank_lb
  csp_bit_card := @card_cspBit_of_isRegular_four
  csp_sat_monotone := @cspSat_monotone
  csp_alice_minterm := @aliceCSP_isMinterm
  csp_bob_false := @cspSat_bobCSP_false
  csp_witness_count := @card_csp_witnesses_eq_violSet
  conflict_degree_le := @cspConflictAdj_degree_le
  indset_max_iff_alice := @indSet_card_eq_iff_aliceIndSet
  indset_valid_eq2 := @indSet_valid_ineq
  indset_slack_eq := @polytopeSlackMat_cspIndSet_eq_tseitin
  indset_poly_sound := @cspIndSetPoly_sound
  indset_ef_to_psd := @gjw16_ef_to_psd_anchor
  theorem1_indset_ef_lb := @gjw16_theorem1_indSet_polytope_ef_lb
  claim14_giant_comp := @exists_giant_component_avoid
  lemma16_cube_ratio := @cube_mu5_ge_ratio_mu3
  theorem13_conical_junta_lb := @gjw16_theorem13_tseitin_conical_junta_lb
  theorem13_urq87_family := @gjw16_theorem13_expander_family
  rand_dt_compiler := @randDT_to_approx_conicalJunta_spec
  lnnw95_rand_query_lb := @gjw16_tseitin_rand_query_lb
  refute_sec44_r1 := @refutation_sec44_r_eq_one
  refute_sec67_odd_km1 := @refutation_sec67_odd_k_minus_one
  refute_sec64_k2_fano := @refutation_sec64_k_eq_two_no_fano
  refute_sec72_eps_quarter := @refutation_sec72_eps_quarter_and_n3
  refute_claim14_equal_cut := @refutation_claim14_equal_halves_cut

/-! ## Section 2: `Type 0` Clocked `BinaryMachine` Witness & Peano-Free Four-Barrier Bridge -/

private def wordBitWindow :
    Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private theorem core_boolNot {p : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [!p w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp
    (PNP.HeytingFPBinaryBridge.core_const [false])
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun w => by cases p w <;> rfl

private theorem core_boolAnd {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w && q w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp hq
    (PNP.HeytingFPBinaryBridge.core_const [false])).of_eq fun w => by cases p w <;> rfl

private theorem core_boolXor {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [xor (p w) (q w)]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp (core_boolNot hq) hq).of_eq fun w => by
    cases p w <;> cases q w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating the `8 × 8` `GJW16` gadget
`g(x, y) = x₁ ⊕ y₁ ⊕ (x₂ ∧ y₂) ⊕ (x₃ ∧ y₃)` on 6-bit words
`[bit0 x, bit1 x, bit2 x, bit0 y, bit1 y, bit2 y]`. -/
def gjwGadgetWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  xor (xor (wordBitBool 0 w) (wordBitBool 3 w))
    (xor (wordBitBool 1 w && wordBitBool 4 w) (wordBitBool 2 w && wordBitBool 5 w))

/-- Constructive `Type 0` Boolean decider evaluating the Alice-flipped `GJW16` gadget
`g(aliceFlip x, y) = !g(x, y)` on 6-bit words
`[bit0 x, bit1 x, bit2 x, bit0 y, bit1 y, bit2 y]`. -/
def gjwGadgetFlipWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  xor (xor (!wordBitBool 0 w) (wordBitBool 3 w))
    (xor (wordBitBool 1 w && wordBitBool 4 w) (wordBitBool 2 w && wordBitBool 5 w))

/-- Exact semantic agreement between `gjwGadgetWord` / `gjwGadgetFlipWord` on 6-bit words and
`gjwGadget` / `gjwGadget (aliceFlip x) y` across all `64` input pairs `(x, y : Fin 8)`. -/
theorem gjwGadgetWord_eq_gjwGadget (x y : Fin 8) :
    gjwGadgetWord [bit0 x, bit1 x, bit2 x, bit0 y, bit1 y, bit2 y] = gjwGadget x y ∧
    gjwGadgetFlipWord [bit0 x, bit1 x, bit2 x, bit0 y, bit1 y, bit2 y] =
      gjwGadget (aliceFlip x) y := by
  revert x y
  decide

/-- Both `gjwGadgetWord` and `gjwGadgetFlipWord` are clocked `Type 0` polynomial-time computable in
`CorePolyTimeFn`, `BMPolyTimeFn` (via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`),
and `PolyTimeFn`. -/
theorem gjw16_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gjwGadgetWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [gjwGadgetWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [gjwGadgetWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gjwGadgetFlipWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [gjwGadgetFlipWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [gjwGadgetFlipWord w])) := by
  have hTail : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w =>
      [xor (wordBitBool 1 w && wordBitBool 4 w) (wordBitBool 2 w && wordBitBool 5 w)]) :=
    core_boolXor (core_boolAnd (core_wordBitBool 1) (core_wordBitBool 4))
      (core_boolAnd (core_wordBitBool 2) (core_wordBitBool 5))
  have hcore_g : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gjwGadgetWord w]) :=
    core_boolXor (core_boolXor (core_wordBitBool 0) (core_wordBitBool 3)) hTail
  have hcore_gf : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gjwGadgetFlipWord w]) :=
    core_boolXor (core_boolXor (core_boolNot (core_wordBitBool 0)) (core_wordBitBool 3)) hTail
  exact ⟨⟨hcore_g,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_g,
      hcore_g.toPolyTimeFn⟩,
    ⟨hcore_gf,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_gf,
      hcore_gf.toPolyTimeFn⟩⟩

/-- **Unconditional `GJW16` + `Type 0` Clocked `BMPolyTimeFn` + Peano-Free Four-Barrier Synthesis:**
Unites `GJW16IndSetExtensionComplexityAtlasPackage`, concrete `decide` witnesses, clocked `Type 0`
evaluators for `gjwGadget` and `gjwGadgetFlip`, live extended-formulation / conical-junta /
Tseitin anchors (`RothvossMatchingPolytopeEFLBCore`, `ConicalJuntaAndNonnegRankCore`,
`GoosPitassiTseitinAndTreeCPLB`, `Urquhart87TseitinExpResLBTheorem`), `HeytingFPBinaryBridge`
search-ideal synthesis,
`HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge`, all
four Peano-free complexity barriers (Natural Proofs, Algebrization, Indirect-Diagonalization
Time-Space Ceiling, Williams/Pich Bounded Arithmetic), and choice-free constructive separations
(`unconditional_constructive_separations_choice_free`), with zero Peano-consistency assumption. -/
theorem gjw16_type0_and_peano_free_barriers_bridge :
    GJW16IndSetExtensionComplexityAtlasPackage ∧
    type_of% @concrete_gjw16_witnesses ∧
    ((PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gjwGadgetWord w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [gjwGadgetWord w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [gjwGadgetWord w]) ∧
        (∀ x y : Fin 8,
          gjwGadgetWord [bit0 x, bit1 x, bit2 x, bit0 y, bit1 y, bit2 y] = gjwGadget x y)) ∧
      (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gjwGadgetFlipWord w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [gjwGadgetFlipWord w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [gjwGadgetFlipWord w]) ∧
        (∀ x y : Fin 8,
          gjwGadgetFlipWord [bit0 x, bit1 x, bit2 x, bit0 y, bit1 y, bit2 y] =
            gjwGadget (aliceFlip x) y))) ∧
    type_of% @PNP.RothvossMatchingPolytopeEFLBCore.rothvoss_matching_ef_exp_lb ∧
    type_of% @PNP.RothvossMatchingPolytopeEFLBCore.matching_lp_ef_embeds_in_psd_ef ∧
    type_of% @PNP.ConicalJuntaAndNonnegRankCore.subcubePartition_to_conicalJunta_spec ∧
    type_of% @PNP.ConicalJuntaAndNonnegRankCore.conicalJunta_lift_nonnegRank ∧
    type_of% @PNP.GoosPitassiTseitinAndTreeCPLB.tseitinStar_index_lb ∧
    type_of% @PNP.GoosPitassiTseitinAndTreeCPLB.tseitinDipole_ver_rand_lb ∧
    type_of% @PNP.Urquhart87TseitinExpResLBTheorem.urquhart87_exists_linear_expander_family ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨gjw16_indset_extension_complexity_grand_atlas,
   @concrete_gjw16_witnesses,
   ⟨⟨gjw16_words_clocked_polytime.1.1, gjw16_words_clocked_polytime.1.2.1,
     gjw16_words_clocked_polytime.1.2.2, fun x y => (gjwGadgetWord_eq_gjwGadget x y).1⟩,
    ⟨gjw16_words_clocked_polytime.2.1, gjw16_words_clocked_polytime.2.2.1,
     gjw16_words_clocked_polytime.2.2.2, fun x y => (gjwGadgetWord_eq_gjwGadget x y).2⟩⟩,
   @PNP.RothvossMatchingPolytopeEFLBCore.rothvoss_matching_ef_exp_lb,
   @PNP.RothvossMatchingPolytopeEFLBCore.matching_lp_ef_embeds_in_psd_ef,
   @PNP.ConicalJuntaAndNonnegRankCore.subcubePartition_to_conicalJunta_spec,
   @PNP.ConicalJuntaAndNonnegRankCore.conicalJunta_lift_nonnegRank,
   @PNP.GoosPitassiTseitinAndTreeCPLB.tseitinStar_index_lb,
   @PNP.GoosPitassiTseitinAndTreeCPLB.tseitinDipole_ver_rand_lb,
   @PNP.Urquhart87TseitinExpResLBTheorem.urquhart87_exists_linear_expander_family,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 3: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`gjw16_grand_barrier_and_escape_capstone`):**
The sole declaration in the `GJW16` four-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`GJW16IndSetExtensionComplexityAtlasPackage`, the Peano-free four-barrier bridge,
`HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem gjw16_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    GJW16IndSetExtensionComplexityAtlasPackage ∧
    type_of% @gjw16_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨gjw16_indset_extension_complexity_grand_atlas,
   @gjw16_type0_and_peano_free_barriers_bridge,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.GJW16IndSetExtensionComplexityAtlas
