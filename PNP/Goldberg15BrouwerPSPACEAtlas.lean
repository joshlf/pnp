/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Goldberg15WireGridCore
import PNP.Goldberg15QBFWidgetReductionTheorem
import PNP.Goldberg15SpernerPathFollowTheorem
import PNP.SelfReduciblePSPACE
import PNP.AlternationCKS81Atlas
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.MP91TFNPModelAndReductionCore
import PNP.TFNPBoundedArithLattice
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Goldberg (2015) `2D-Discrete-Brouwer` & `2D-Sperner` `PSPACE`-Completeness Atlas

Zero-Mathlib synthesis module (`import PNP.*` only) uniting the constructive QBF-to-`2D-Discrete-
Brouwer` (`Theorem 1.1`) and `2x` `2D-Sperner` (`Corollary 1.1`) path-following completeness
theorems of Paul W. Goldberg (*"The Complexity of the Path-following Solutions of Two-dimensional
Sperner/Brouwer Functions"*, `https://arxiv.org/abs/1506.04882v1`,
`doi:10.48550/arXiv.1506.04882`) with:

1. **Headline Reduction & Erratum Package (`Section 1`):** packages `WireGridCore`,
   `QBFWidgetReductionTheorem`, and `SpernerPathFollowTheorem` (`Theorem 1.1`, `Corollary 1.1`,
   the `4 × 4` checkerboard erratum `checkerboard_4x4_erratum`, concrete `n = 0, 1, 2` `decide`
   witnesses + negative controls, and the unordered `inmSquare` `TFNP` contrast).
2. **Live Repository `PSPACE` / `TFNP` Bridges (`Section 2`):** connects `qbfBrouwer` and
   `qbfSperner` directly to `qbfATM` (`CKS81`), `dfsEval` (`DSPACE`), `SelfReduciblePSPACE`,
   `MP91` (`TFNP` vs `FP`), and `TFNPBoundedArithLattice` (`PV1 + EOL <-> PPAD`, `EOPL`).
3. **`Type 0` Clocked `BinaryMachine` & Peano-Free Barriers (`Section 3`):** compiles the `6`-bit
   local `localCornerColor` LSB gate into `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` via a
   total decision-tree evaluator without `OracleRAM`, and joins the Peano-free four-barriers suite.
4. **Isolated `Peano`-Consistent Grand Synthesis (`Section 4`):** proves the single
   `Consistent 𝗣𝗔` capstone uniting Goldberg 2015 `PSPACE`-completeness with
   `four_barrier_and_escape_route_synthesis`, `hl25_grand_barrier_synthesis`, and
   `unconditional_constructive_separations_choice_free`.
-/

set_option autoImplicit false

namespace PNP.Goldberg15BrouwerPSPACEAtlas

open PNP.FiniteSearch
open PNP.SelfReduciblePSPACE
open PNP.AlternationCKS81Atlas
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.MP91
open PNP.TFNPBoundedArithLattice
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.HL25DecisionTreeAndSmallBiasBarrier
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis
open PNP.Goldberg15WireGridCore
open PNP.Goldberg15QBFWidgetReductionTheorem
open PNP.Goldberg15SpernerPathFollowTheorem

/-! ## Section 1: Headline `Goldberg15` Reduction, Simulation & Erratum Package -/

/-- Bundled `Prop` certificate assembling every major theorem of Modules 1–3 (`WireGridCore`,
`QBFWidgetReductionTheorem`, and `SpernerPathFollowTheorem`). -/
structure Goldberg15BrouwerSpernerPackage : Prop where
  -- Outer-corner parity invariants (`[GOL15-E2]`).
  outer_corner_safe : type_of% @localCornerColor_outer_corner_safe
  -- Closed-form prefix box coordinate `x_L(x)`.
  box_x_left_closed : type_of% @boxXLeft_closed_form
  -- Distinct variable prefixes maintain gap `>= 16` (`[GOL15-E1]`).
  prefix_gap_ge_16 : type_of% @distinct_prefixes_gap_ge_16
  -- Exact `Def 1.6` Brouwer path-following matches `EOL` without checkerboards.
  brouwer_matches_eol : type_of% @brouwerFollow_matches_eol_of_noCheckerboard
  -- Pairwise distinct terminal solution squares (`yesSquare`, `noSquare`, `inmSquare`).
  terminals_distinct : type_of% @terminals_pairwise_ne
  -- Terminal vertex color signatures on `qbfBrouwer`.
  terminal_verts : type_of% @qbfBrouwer_terminal_verts
  -- `qbfBrouwer` is strictly checkerboard-free.
  qbf_no_checkerboard : type_of% @qbfBrouwer_noCheckerboard
  -- Exact zero-spurious-solutions equivalence for `qbfBrouwer`.
  qbf_brouwer_sol_iff : type_of% @qbfBrouwer_sol_iff
  -- Exact recursive wire-path decomposition on every subformula box (`subWireSpec`).
  sub_wire_paths : type_of% @subWireSpec_paths_exact
  -- Internal loop disjointness inside `subWireSpec`.
  sub_wire_loop : type_of% @subWireSpec_internal_loop
  -- Root-to-terminal wire paths and disjointness (`qbfWireSpec`).
  qbf_wire_paths : type_of% @qbfWireSpec_paths_exact
  -- Goldberg (2015) `Theorem 1.1`: `2D-Discrete-Brouwer` `PSPACE`-completeness.
  theorem1_1 : type_of% @goldberg15_theorem1_1_brouwer_qbf_reduction
  -- Exact even-coordinate zero-spurious-solutions characterization for `brouwerToSperner`.
  sperner_even_bounds : type_of% @brouwerToSperner_sol_even_bounds
  -- Zero-spurious-solutions equivalence on `qbfSperner`.
  qbf_sperner_sol_iff : type_of% @qbfSperner_sol_iff
  -- Exact macro-square simulation of `brouwerFollow` by `spernerFollow`.
  sperner_simulates_brouwer : type_of% @brouwerToSperner_simulates_brouwerFollow
  -- Every `qbfBrouwer` solution square is a pure sink (`outDoors4 = []`).
  qbf_pure_sinks : type_of% @qbfBrouwer_pureSinks
  -- Goldberg (2015) `Corollary 1.1`: `2D-Sperner` `PSPACE`-completeness.
  corollary1_1 : type_of% @goldberg15_cor1_1_sperner_qbf_reduction
  -- Explicit `4 × 4` checkerboard counterexample (`NoCheckerboard` necessity).
  checkerboard_erratum : type_of% @checkerboard_4x4_erratum
  -- Concrete `n = 0, 1, 2` `decide` witnesses and negative controls (`[GOL15-E3]`).
  concrete_witnesses : type_of% @goldberg15_concrete_qbf_witnesses_and_controls
  -- Unordered `TFNP` contrast via third sink `inmSquare` (`S_M`).
  unordered_tfnp_contrast : type_of% @inmSquare_unordered_tfnp_contrast

/-- Canonical inhabitant proving `Goldberg15BrouwerSpernerPackage` constructively from Modules 1–3. -/
theorem goldberg15_brouwer_sperner_atlas : Goldberg15BrouwerSpernerPackage where
  outer_corner_safe := @localCornerColor_outer_corner_safe
  box_x_left_closed := @boxXLeft_closed_form
  prefix_gap_ge_16 := @distinct_prefixes_gap_ge_16
  brouwer_matches_eol := @brouwerFollow_matches_eol_of_noCheckerboard
  terminals_distinct := @terminals_pairwise_ne
  terminal_verts := @qbfBrouwer_terminal_verts
  qbf_no_checkerboard := @qbfBrouwer_noCheckerboard
  qbf_brouwer_sol_iff := @qbfBrouwer_sol_iff
  sub_wire_paths := @subWireSpec_paths_exact
  sub_wire_loop := @subWireSpec_internal_loop
  qbf_wire_paths := @qbfWireSpec_paths_exact
  theorem1_1 := @goldberg15_theorem1_1_brouwer_qbf_reduction
  sperner_even_bounds := @brouwerToSperner_sol_even_bounds
  qbf_sperner_sol_iff := @qbfSperner_sol_iff
  sperner_simulates_brouwer := @brouwerToSperner_simulates_brouwerFollow
  qbf_pure_sinks := @qbfBrouwer_pureSinks
  corollary1_1 := @goldberg15_cor1_1_sperner_qbf_reduction
  checkerboard_erratum := @checkerboard_4x4_erratum
  concrete_witnesses := @goldberg15_concrete_qbf_witnesses_and_controls
  unordered_tfnp_contrast := @inmSquare_unordered_tfnp_contrast

/-! ## Section 2: Live Repository `PSPACE`, Alternation & `TFNP` Lattice Bridges -/

/-- Direct composition linking Goldberg (2015) `2D-Discrete-Brouwer` and `2D-Sperner`
path-following directly to alternating QBF evaluation (`qbfATM.eval`) and linear-depth `DSPACE`
DFS evaluation (`dfsEval qbfATM`), alongside `SelfReduciblePSPACE`, `CKS81`, `MP91`, and
`TFNPBoundedArithLattice`. -/
theorem goldberg15_live_repository_bridges :
    Goldberg15BrouwerSpernerPackage ∧
    (∀ (qs : List Bool) (f : Formula qs.length) (fuelB fuelS : Nat),
      totalFuel qs.length ≤ fuelB →
      5 * totalFuel qs.length + 5 ≤ fuelS →
      brouwerFollow (qbfBrouwer qs f) fuelB =
        (if qbfATM.eval qs.length ⟨qs, f⟩ then yesSquare qs.length else noSquare qs.length) ∧
      brouwerFollow (qbfBrouwer qs f) fuelB =
        (if CKSAlternatingTimeVsSpaceCore.dfsEval qbfATM ⟨qs, f⟩ qs.length [] then
          yesSquare qs.length else noSquare qs.length) ∧
      (∃ tf : TriCoord,
        IsSpernerSol (qbfSperner qs f) tf = true ∧
        spernerFollow (qbfSperner qs f) fuelS = .inl tf ∧
        gSperner tf =
          (if CKSAlternatingTimeVsSpaceCore.dfsEval qbfATM ⟨qs, f⟩ qs.length [] then
            yesSquare qs.length else noSquare qs.length))) ∧
    (type_of% @qbfWordFast_eq_qbfWord) ∧
    (type_of% @no_uniform_qbf_collapsing_solver) ∧
    (type_of% @cks81_atlas) ∧
    (type_of% @aptime_pspace_simulations) ∧
    (type_of% @qbf_in_dspace) ∧
    (type_of% @mp91_np_inter_conp_embeds_in_tfnp) ∧
    (type_of% @mp91_p_ne_np_inter_conp_implies_fp_ne_tfnp) ∧
    (type_of% @mp91_p_eq_np_implies_tfnp_eq_fp) ∧
    (type_of% @pv1_plus_eol_iff_ppad) ∧
    (∀ {ctx : Nat} {Γ Δ : List (KPTStudentTeacherAndT12PLS.Sigma1bFormula ctx)},
      Nonempty (PV1PlusAxProof true .eol Γ Δ) → Nonempty (PV1PlusAxProof true .lonely Γ Δ)) ∧
    (∀ {ctx : Nat} {Γ Δ : List (KPTStudentTeacherAndT12PLS.Sigma1bFormula ctx)},
      Nonempty (PV1PlusAxProof true .eopl Γ Δ) →
        Nonempty (PV1PlusAxProof true .eol Γ Δ) ∧ Nonempty (PV1PlusAxProof true .pls Γ Δ)) ∧
    (type_of% @tfnp_bounded_arith_lattice_synthesis) := by
  refine ⟨goldberg15_brouwer_sperner_atlas, fun qs f fuelB fuelS hb hs => ?_,
    qbfWordFast_eq_qbfWord, no_uniform_qbf_collapsing_solver, cks81_atlas,
    aptime_pspace_simulations, qbf_in_dspace, @mp91_np_inter_conp_embeds_in_tfnp,
    mp91_p_ne_np_inter_conp_implies_fp_ne_tfnp, mp91_p_eq_np_implies_tfnp_eq_fp,
    @pv1_plus_eol_iff_ppad, fun ⟨h⟩ => ⟨pv1_eol_subseteq_lonely h⟩,
    fun ⟨h⟩ => ⟨⟨(pv1_eopl_subseteq_eol_and_pls h).1⟩, ⟨(pv1_eopl_subseteq_eol_and_pls h).2⟩⟩,
    tfnp_bounded_arith_lattice_synthesis⟩
  have hthm := (goldberg15_theorem1_1_brouwer_qbf_reduction qs f hb).2.2
  obtain ⟨tf, hsp, hf, hg⟩ := goldberg15_cor1_1_sperner_qbf_reduction qs f hs
  have hatm := cks81_atlas.2.2.2.2.2.2.2.2.2.2.2.2 qs f
  have hdfs := (qbf_in_dspace qs f).1
  refine ⟨?_, ?_, tf, hsp, hf, ?_⟩
  · simpa [hatm] using hthm
  · simpa [hdfs] using hthm
  · simpa [hdfs] using hg

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Bridge & Peano-Free Barriers -/

private def wordBitAt : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, [] => []
  | 0, b :: _ => [b]
  | k + 1, w => wordBitAt k w.tail

private theorem core_wordBitAt (i : Nat) : CorePolyTimeFn (wordBitAt i) := by
  induction i with
  | zero =>
      have h0 : wordBitAt 0 = fun x => match x with | [] => [] | b :: _ => [b] :=
        funext fun x => by cases x <;> rfl
      rw [h0]; exact core_headBit
  | succ k ih =>
      have hs : wordBitAt (k + 1) = fun x => wordBitAt k x.tail := funext fun _ => rfl
      rw [hs]; exact core_comp ih core_tailW

private def wordBitBool (i : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitAt i w == [true]

private theorem core_wordBitBool (i : Nat) : CorePolyTimeFn (fun w => [wordBitBool i w]) :=
  core_eq (core_wordBitAt i) (core_const [true])

private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w = true then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w

private theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact core_const [leaf acc]
  | succ r ih =>
      have heq : (fun w => [bitTreeEval leaf idx (r + 1) acc w]) =
          fun w => if wordBitBool idx w = true then [bitTreeEval leaf (idx + 1) r (2 * acc + 1) w]
            else [bitTreeEval leaf (idx + 1) r (2 * acc) w] := by
        funext w; dsimp only [bitTreeEval]; split_ifs <;> rfl
      rw [heq]
      exact core_iteBool (core_wordBitBool idx) (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))

private def dirOfBits (b1 b0 : Bool) : Dir :=
  match b1, b0 with
  | false, false => .E
  | false, true => .N
  | true, false => .W
  | true, true => .S

private def fin2OfBit (b : Bool) : Fin 2 := if b then 1 else 0

/-- Ground Boolean oracle for the odd-parity bit (`c.val % 2 == 1`) of `localCornerColor` on
`(dIn, dOut, ox, oy)` encoded as `6` Booleans `[dIn1, dIn0, dOut1, dOut0, ox, oy]`. -/
def goldberg15LocalCornerLSB (d1 d0 e1 e0 bx by_ : Bool) : Bool :=
  (localCornerColor (dirOfBits d1 d0) (dirOfBits e1 e0) (fin2OfBit bx) (fin2OfBit by_)).val % 2 == 1

private def goldberg15CornerLeaf (acc : Nat) : Bool :=
  goldberg15LocalCornerLSB
    ((acc / 32) % 2 == 1) ((acc / 16) % 2 == 1) ((acc / 8) % 2 == 1)
    ((acc / 4) % 2 == 1) ((acc / 2) % 2 == 1) (acc % 2 == 1)

/-- Pure `Word → Word` clocked transducer evaluator implementing `goldberg15LocalCornerLSB` on
`6`-bit binary inputs `w = [dIn1, dIn0, dOut1, dOut0, ox, oy]` via a `6`-level `bitTreeEval`. -/
def goldberg15CornerLSBWord (w : PNP.HeytingRefutationLattice.Word) :
    PNP.HeytingRefutationLattice.Word :=
  [bitTreeEval goldberg15CornerLeaf 0 6 0 w]

/-- **Constructive `Type 0` Clocked `BinaryMachine` Theorem (`Goldberg15` Local Gate):**
`goldberg15CornerLSBWord` matches `goldberg15LocalCornerLSB` on all `64` `6`-bit inputs (`decide`),
witnesses positive/negative parity cases, and compiles into `CorePolyTimeFn`, physical clocked
`BMPolyTimeFn`, and `WordExpr` `PolyTimeFn`. -/
theorem goldberg15_type0_word_clocked_polytime :
    (∀ d1 d0 e1 e0 bx by_ : Bool,
      goldberg15CornerLSBWord [d1, d0, e1, e0, bx, by_] =
        [goldberg15LocalCornerLSB d1 d0 e1 e0 bx by_]) ∧
    (goldberg15CornerLSBWord [false, false, false, false, false, false] = [false] ∧
      goldberg15CornerLSBWord [false, false, false, false, false, true] = [true] ∧
      goldberg15CornerLSBWord [false, false, true, true, false, false] = [false] ∧
      goldberg15CornerLSBWord [false, false, true, true, true, true] = [true]) ∧
    CorePolyTimeFn goldberg15CornerLSBWord ∧
    BMPolyTimeFn goldberg15CornerLSBWord ∧
    PolyTimeFn goldberg15CornerLSBWord := by
  have hbit : ∀ d1 d0 e1 e0 bx by_ : Bool,
      goldberg15CornerLSBWord [d1, d0, e1, e0, bx, by_] =
        [goldberg15LocalCornerLSB d1 d0 e1 e0 bx by_] := by
    intro d1 d0 e1 e0 bx by_
    cases d1 <;> cases d0 <;> cases e1 <;> cases e0 <;> cases bx <;> cases by_ <;> decide
  have hcore : CorePolyTimeFn goldberg15CornerLSBWord := core_bitTreeEval goldberg15CornerLeaf 0 6 0
  have hbm : BMPolyTimeFn goldberg15CornerLSBWord :=
    (corePolyTimeFn_iff_bmPolyTimeFn goldberg15CornerLSBWord).mp hcore
  have hpoly : PolyTimeFn goldberg15CornerLSBWord := bm_to_wordExpr_polyTimeFn hbm
  exact ⟨hbit, ⟨by decide, by decide, by decide, by decide⟩, hcore, hbm, hpoly⟩

/-- **Peano-Free `Type 0` + Four-Barriers Synthesis (`Goldberg15`):** unites the `Goldberg15`
reduction/simulation atlas, live `PSPACE`/`TFNP` bridges, the `Type 0` clocked `BMPolyTimeFn` gate,
`bm_heyting_search_lattice_synthesis`, `hl25_consistency_free_barriers`,
`algebrization_prevents_p_eq_np_and_p_neq_np`, `razborov_rudich_natural_proofs_barrier`, and Pich's
unprovability theorems (`VTC0`, depth-3 `VTC0`, `VNC1`) with zero `Consistent 𝗣𝗔` assumptions. -/
theorem goldberg15_type0_and_peano_free_barriers_bridge :
    (type_of% @goldberg15_live_repository_bridges) ∧
    (type_of% @goldberg15_type0_word_clocked_polytime) ∧
    (type_of% @bm_heyting_search_lattice_synthesis) ∧
    (type_of% @hl25_consistency_free_barriers) ∧
    (type_of% @algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) :=
  ⟨goldberg15_live_repository_bridges, goldberg15_type0_word_clocked_polytime,
    bm_heyting_search_lattice_synthesis, hl25_consistency_free_barriers,
    algebrization_prevents_p_eq_np_and_p_neq_np, @razborov_rudich_natural_proofs_barrier,
    @vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
    @vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
    @vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf⟩

/-! ## Section 4: Isolated `Peano`-Consistent Grand Barrier & Escape-Route Capstone -/

/-- **Isolated `Peano`-Consistent Grand Capstone (`Goldberg15`):** the sole theorem in this batch
assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`goldberg15_type0_and_peano_free_barriers_bridge` with `four_barrier_and_escape_route_synthesis`,
`hl25_grand_barrier_synthesis`, and `unconditional_constructive_separations_choice_free`. -/
theorem goldberg15_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @goldberg15_type0_and_peano_free_barriers_bridge) ∧
    (type_of% @four_barrier_and_escape_route_synthesis) ∧
    (type_of% @hl25_grand_barrier_synthesis) ∧
    (type_of% @unconditional_constructive_separations_choice_free) :=
  ⟨goldberg15_type0_and_peano_free_barriers_bridge, four_barrier_and_escape_route_synthesis,
    hl25_grand_barrier_synthesis, unconditional_constructive_separations_choice_free⟩

end PNP.Goldberg15BrouwerPSPACEAtlas
