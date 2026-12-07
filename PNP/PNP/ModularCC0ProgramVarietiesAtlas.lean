/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CC0GroupProgramVarietiesCore
import PNP.SemigroupProgramVarietiesTheorem
import PNP.MonoidCircuitEvalDichotomyCore
import PNP.WireLinearAC0AndQLDAAtlas
import PNP.FiniteMonoidsNC1BT88Atlas
import PNP.ComplexModPolyBarringtonStraubing94Atlas
import PNP.ParallelTaxonomyDETCook85Atlas
import PNP.BCDRT89ComplementationAndSharpnessTheorem
import PNP.BBR94Mod6DegreeUpperBound
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Modular `CC⁰` Circuits, Finite Program Varieties, & Circuit Evaluation Atlas

Capstone synthesis (`0` direct `Mathlib.*` imports) unifying the three core formalization modules
(`PNP.CC0GroupProgramVarietiesCore`, `PNP.SemigroupProgramVarietiesTheorem`, and
`PNP.MonoidCircuitEvalDichotomyCore`) with eight live atlas and barrier libraries across the
repository (including formalized foundations aligned with `google-deepmind/formal-papers` and
`cslib-community/cslib-frontier`):

1. **Choice-Free `decide` Witness Atlas (`modular_cc0_choice_free_witness_atlas`):**
   Strictly `Classical.choice`-free (`[propext, Quot.sound]`) conjunction uniting kernel-verified
   algebraic witnesses (`UT₃(𝔽₂)`, `S₃`, `A₅`), the `29`-gate `{0,1}`-weight `MOD_2 ∘ MOD_6`
   witness for `AND_6`, the `KPT '05` / `CP '22` `WLAC⁰` / `QLDA` `decide` witnesses, and
   `diagonalHardLang ∉ P/poly`.
2. **Modular `CC⁰` / `FO[<]+MOD` ↔ `BT88` / `KPT05` / `CPS06` / `CP22` Program Varieties
   (`cc0_program_varieties_bt88_qlda_bridge`):**
   Unites `CC⁰ = P(G_sol)`, `CC⁰[p] = P(G_p)`, nilpotent group `AND_n` walls (`BST '90`),
   semigroup/monoid program varieties `P(V * LI)` (`PST '97`), `B₁`/`DA` incomparability,
   pure modular first-order compilation, and `WLAC⁰` / `DA` / `QLDA` / `FO²[reg]` bridges
   (`doi:10.1145/1060590.1060629`, `doi:10.1016/j.tcs.2006.01.039`,
   `doi:10.1007/s00236-022-00432-2`).
3. **Complete `BMPT '97` Evaluation Classification ↔ `Cook '85` & `BCDRT '89`
   (`bmpt97_cook85_bcdrt89_eval_taxonomy_bridge`):**
   Bridges non-solvable `P`-complete DAG evaluation (`doi:10.1137/S0097539793249530`), solvable
   unitriangular `DET` elimination into `Cook '85` (`doi:10.1016/s0019-9958(85)80041-3`) and
   Berkowitz `DET ⊆ NC²`, Heisenberg `UT₃(ℤ/pℤ)` `MOD_pL = co-MOD_pL`, `U₁` `NL` equivalence paired
   with `BCDRT '89` `NL = co-NL` (`doi:10.1137/0218038`), `RZ2` `LGraph` pointer chasing (`L`),
   and bounded-nilpotency semigroup collapse (`AC⁰`) paired with `AC⁰ ⊊ NC¹`.
4. **Coprime `CGPT '06`, `BBR '94` / `BS '94` Mod-`6` Degree Gap, Davenport, & `KLPT '06` EF Bridge
   (`cgpt06_bbr94_bs94_klpt06_frontier_bridge`):**
   Connects coprime `MOD_{p^k} ∘ AND` exponential bounds (`doi:10.1109/FOCS.2006.46`) and
   sharp non-coprime `MOD_6 → MOD_2, MOD_3` counterexamples, exact `D(ℤ/mℤ) = m`, the `BBR '94`
   `O(√n)` mod-`6` weak-degree upper bound vs. `Ω(n)` prime-power degree walls, Ehrenfeucht–Fraïssé
   `FO[<]` parity indistinguishability (`doi:10.1109/CCC.2006.12`), and `CompositeCC06OpenFrontier`.
5. **Peano-Free Natural Proofs & Barrier Bridge (`modular_cc0_natural_proofs_bridge`):**
   Pairs `CC⁰ ⊆ ACC⁰`, `WLAC⁰` depth-2 `Ω(n²)` lower bounds, Razborov–Rudich natural proofs, and
   `firstHardTable` anti-largeness without assuming `Entailment.Consistent Peano`.
6. **Final Peano-Conditional Capstone (`modular_cc0_peano_synthesis`):**
   Strictly isolates `[FFL.Entailment.Consistent Peano]` to the final capstone uniting all modular
   program-variety and circuit-evaluation separations with Gödelian unprovability.
-/

set_option autoImplicit false

namespace PNP.ModularCC0ProgramVarietiesAtlas

open Matrix
open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen InPPoly diagonalHardLang HasCircuitOfBitSize)
open PNP.AC0ParityLowerBound (parityWord AC0Circuit)
open PNP.WilliamsACC0Bridge (ACC0Circuit)
open PNP.AllenderKouckyTC0Amplification (InACC0 InTC0Wires InNearLinearTC0Wires)
open PNP.BT88MonoidProgramCore (PolyMonoidComputes MonoidProgram acc0GateIsPure)
open PNP.BT88AperiodicMonoidAC0Equiv (AperiodicMonoid U1Elem InPureAC0)
open PNP.BT88SolvableMonoidACC0Equiv (SolvableMonoid A5)
open PNP.FiniteMonoidsNC1BT88Atlas (bt88_three_level_trichotomy)
open PNP.CC0GroupProgramVarietiesCore (acc0GateIsCC0 InCC0 InCC0Any InCC0ModPower InCC0PrimePower
  inCC0_implies_inACC0 InPGsol InPGp InPGnil InPGab inPGab_subset_inPGnil
  inPGp_subset_inPGnil inPGnil_subset_inPGsol inCC0_two_strict_subset_four
  bst90_cc0_eq_p_gsol bst90_cc0_p_eq_p_gp inCC0ModPower_iff_inPGp cc0_primePower_not_or_and
  bst90_nilpotent_group_and_wall s3_computes_and_exp cc0_group_variety_decide_witnesses
  andWord orWord UT3 S3)
open PNP.SemigroupProgramVarietiesTheorem (RZ2 MonoidVarietyPred aperiodicMonoidVariety
  solvableGroupVariety PolySemigroupComputes InMonoidProgVariety InProgVarietyStarLI
  WreathSemigroup Null2 zmod2Window PureModFOFormula InB1 inMonoidProgVariety_bool_closure
  nullSemigroup_not_bool_closed pst97_aperiodic_star_li_eq_aperiodic
  pst97_solvable_star_li_eq_solvable p_zmod2_strict_subset_zmod2_star_li
  subregular_hierarchy_and_b1_da_incomparability b1_and_da_incomparable
  pureModFO_in_cc0Any_and_p_gsol cc0_in_acc0_frontier_summary)
open PNP.BDHM92ModpLAndABO99CeqLRank (GapLClass InModpL)
open PNP.MonoidCircuitEvalDichotomyCore (BoolDAGCircuit MonoidCircuit ModDAGCircuit
  IsStrictLowerTri boolDAGToMonoidCircuitA5 boolDAGToMonoidCircuitA5_spec
  bmpt97_nonSolvable_cvp_reduces_eval strictLowerTri_one_sub_det_eq_one
  zmodCircuit_eval_eq_adjugate zmodCircuitLowerMatrix zmodCircuitLeafVec monoidEvalGates
  bmpt97_solvable_derived_abelian_factors ut3_monoidCircuit_to_modDAG
  bmpt97_modpL_vs_coModqL_regime u1CircuitToInputGraph
  bmpt97_u1_eval_in_nl bmpt97_nlGraph_to_u1_circuit rz2CircuitToLGraph
  rz2CircuitToLGraph_eval SemigroupDAGCircuit IsNilpotentSemigroup SemigroupLeafTree
  bmpt97_nilpotent_semigroup_eval_collapse cgpt06_coprime_primePow_exp_lb
  noncoprime_mod6_computes_mod2 noncoprime_mod6_computes_mod3 CGPTCoprimeWirePrinciple
  davenport_zmod_zero_sum davenport_zmod_sharp mod2Mod6And6Gates
  mod2_mod6_and6_29_gates_witness WordFOL ef_parity_indistinguishable
  KLPTWireEFPrinciple klpt06_ef_wire_lower_bound_bridge CompositeCC06OpenFrontier
  bmpt97_cgpt06_klpt06_synthesis)
open PNP.BS94ModCircuitLowerBoundTheorem (ModAndCircuit modQFin)
open PNP.WireLinearAC0AndQLDAAtlas (kpt05_wlac0_hierarchy_bridge
  cps06_stamp_variety_da_bridge cp22_qlda_fo2reg_decidability_bridge
  wire_linear_ac0_vs_acc0_tc0_ct19_bridge wire_linear_ac0_natural_proofs_bridge
  wire_linear_ac0_qlda_choice_free_witness_atlas grand_wire_linear_ac0_qlda_peano_synthesis)
open PNP.KPT05WireLinearAC0LowerBoundCore (InWLAC0AtDepth InWLAC0 lambdaInv d1_2_word
  u2Word pairSplit d1_3_word kB2Word)
open PNP.CP22QLDADecidabilityAndWitnessCore (InQLDADFA FaultyMonoidQLDA checkQLDACert
  checkReachNonDA dfa_d1_2 dfa_r1_3 dfa_d1_3 dfa_kB2 dfa_parity)
open PNP.CPS06StampVarietiesAndWreathCore (InDA BrandtB2Monoid dfaStamp)
open PNP.ComplexModPolyBarringtonStraubing94Atlas (bs94_ac0_parity_and_natural_proofs_bridge)
open PNP.ParallelTaxonomyDETCook85Atlas (parityProblem parityProblem_inNC1
  ac0_strictly_below_nc1_via_parity cook85_nc1_vs_det_matrix_product_bridge
  cook85_berkowitz_det_bridge cook85_carry_save_bounded_arith_bridge
  cook85_parallel_taxonomy_atlas)
open PNP.Cook85NC1Reducibility (BoolProblem InNC1 InNC2 InNC InNCk NC1Equiv NC1Reduces)
open PNP.Cook85DETEquivalenceWeb (NLGraph itMatProdProblem intDetProblem InDET)
open PNP.Cook85DETInNC2AndTaxonomy (InL cvpProblem)
open PNP.IdealProofSystem (InVP)
open PNP.MultilinearCircuitVsFormulaAtlas (detFamily)
open PNP.BerkowitzNC2Determinant (InVNC2 detF2Bool InBoolNC2)
open PNP.BCDRT89ComplementationAndSharpnessTheorem (immerman_szelepcsenyi_nl_eq_co_nl InCoNL)
open PNP.BBR94Mod6DegreeUpperBound (bbr94Mod6Poly bbr94_weakRep_or_mod6_sqrt_deg
  primePow_vs_mod6_strict_degree_separation zmod6_smolensky_obstruction_witnesses)
open PNP.CompositeModulusPolynomialCore (hammingWeightBool andFin orFin WeakRepMod
  StrongRepMod ZModMLPoly)
open PNP.NaturalProofsBarrier (TruthTableProperty PRFEnsemble PRFSecure ConstructiveProperty
  LargeDensity UsefulAgainstBitSize isFirstHardProp uniformHits
  razborov_rudich_natural_proofs_barrier firstHardTable_useful_yet_anti_large
  pa_cannot_prove_no_contradiction_trigger switchedNonCollapsePiSentence)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  unconditional_proved_separations_and_conservativity_panorama
  four_barrier_and_escape_route_synthesis)

/-! ## Section 1: Choice-Free `decide` Witness Atlas (`[propext, Quot.sound]`) -/

/-- **Choice-Free `decide` Witness Atlas (`modular_cc0_choice_free_witness_atlas`):**
Strictly `Classical.choice`-free (`[propext, Quot.sound]`) synthesis packaging verified finite
algebraic, modular-circuit, `WLAC⁰`/`QLDA`, and constructive lower-bound witnesses:
1. `UT₃(𝔽₂)` Heisenberg non-commutativity over `Fin 2 × Fin 2 × Fin 2`, `𝔽₂`-affine `AND_2`
   impossibility, and `S₃` non-abelian commutator identity over `Fin 3`;
2. `29`-gate `{0,1}`-weight `MOD_2 ∘ MOD_6` witness computing `AND_6` on all `64` Boolean inputs;
3. `KPT '05` `lambdaInv` thresholds and `CP '22` `QLDA` vs. `FaultyMonoidQLDA` witnesses;
4. Constructive Shannon non-uniform lower bound (`diagonalHardLang ∉ P/poly`). -/
theorem modular_cc0_choice_free_witness_atlas :
    ((let mulUT3 (x y : Fin 2 × Fin 2 × Fin 2) : Fin 2 × Fin 2 × Fin 2 :=
        (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1)
      mulUT3 (1, 0, 0) (0, 1, 0) ≠ mulUT3 (0, 1, 0) (1, 0, 0)) ∧
      (∀ a b d : Fin 2, ¬ (decide (a ≠ 0) = false ∧ decide (a + d ≠ 0) = false ∧
        decide (a + b ≠ 0) = false ∧ decide (a + b + d ≠ 0) = true)) ∧
      (let sw : Fin 3 → Fin 3 | 0 => 1 | 1 => 0 | _ => 2
       let cy : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | _ => 0
       ∀ i : Fin 3, sw (cy (sw (cy (cy i)))) = cy i)) ∧
    (mod2Mod6And6Gates.length = 29 ∧
      ∀ b0 b1 b2 b3 b4 b5 : Bool,
        ((mod2Mod6And6Gates.countP fun g =>
          decide ((g.1 + (g.2.countP fun i : Fin 6 =>
            match i.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5)) % 6 ≠ 0)) % 2 ≠ 0) ↔
          ((b0 && b1 && b2 && b3 && b4 && b5) = true)) ∧
    ((lambdaInv 0 6 = 2 ∧ lambdaInv 1 6 = 1 ∧ lambdaInv 1 7 = 2 ∧ lambdaInv 2 14 = 1) ∧
      (checkQLDACert [false, true] dfa_d1_2 4 = some true ∧
        checkReachNonDA [false, true] dfa_d1_2 2 = true) ∧
      (checkQLDACert [false, true] dfa_r1_3 6 = some true ∧
        checkReachNonDA [false, true] dfa_r1_3 2 = true) ∧
      checkQLDACert [false, true] dfa_d1_3 6 = some false ∧
      checkQLDACert [0, 1, 2] dfa_kB2 2 = some false ∧
      checkQLDACert [false, true] dfa_parity 1 = some false) ∧
    ¬ InPPoly diagonalHardLang :=
  ⟨⟨by decide, by decide, by decide⟩,
   by decide,
   wire_linear_ac0_qlda_choice_free_witness_atlas,
   unconditional_constructive_separations_choice_free.2.1⟩

/-! ## Section 2: `CC⁰` / `FO[<]+MOD` ↔ `BT88` / `KPT05` / `CPS06` / `CP22` Program Varieties -/

/-- **Bridge 1 (`cc0_program_varieties_bt88_qlda_bridge`, Peano-free):**
Unifies `CC⁰` modular circuits and finite group/semigroup program varieties across `BST '90`,
`PST '97`, `BT '88`, `KPT '05`, `CPS '06`, and `CP '22`:
1. `CC⁰ = P(G_sol)`, `CC⁰[p] = P(G_p)`, `G_ab ⊆ G_nil ⊆ G_sol`, `CC⁰[2] ⊊ CC⁰[4]`, prime-power
   `CC⁰[p]` wall for `OR_n`/`AND_n`, nilpotent `G_nil` `AND_n` degree wall vs. `S₃` exponential
   `AND_n` upper bound;
2. `P(V)` Boolean closure (`PST '97`), `Null2` non-closure negative control, `V * LI` preservation
   (`A * LI = A`, `G_sol * LI = G_sol`, `P(ZMod 2) ⊊ P(ZMod 2 * LI)`), `B₁`/`DA` incomparability,
   uniform `FO[<]+MOD` compilation into `CC⁰ = P(G_sol)`, and `CC⁰ ⊆ ACC⁰`;
3. `BT '88` three-level trichotomy (`AC⁰`, `ACC⁰`, `NC¹`) and `WLAC⁰` / `DA` / `QLDA` bridges. -/
theorem cc0_program_varieties_bt88_qlda_bridge :
    ((∀ L, InCC0Any L ↔ InPGsol L) ∧
      (∀ (p : Nat) [Fact p.Prime] (L : Word → Bool), InCC0PrimePower p L ↔ InPGp p L) ∧
      (∀ (p : Nat) [Fact p.Prime] (L : Word → Bool), InCC0ModPower p L ↔ InPGp p L) ∧
      (∀ L, InPGab L → InPGnil L) ∧ (∀ (p : Nat) [Fact p.Prime] L, InPGp p L → InPGnil L) ∧
      (∀ L, InPGnil L → InPGsol L) ∧
      (InCC0 4 CC0GroupProgramVarietiesCore.and2Word ∧
        ¬ InCC0 2 CC0GroupProgramVarietiesCore.and2Word) ∧
      (∀ (p : Nat) [Fact p.Prime],
        ¬ InCC0ModPower p orWord ∧ ¬ InCC0PrimePower p orWord ∧
        ¬ InCC0ModPower p andWord ∧ ¬ InCC0PrimePower p andWord) ∧
      ((∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], Group.IsNilpotent G →
          ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ P : MonoidProgram G n, ¬ ∀ x ∈ wordsOfLen n, P.eval x = andWord x) ∧
        ¬ InPGnil andWord ∧ ¬ InPGab andWord ∧ ∀ p : Nat, [Fact p.Prime] → ¬ InPGp p andWord) ∧
      (∀ n : Nat, ∃ P : MonoidProgram S3 n,
        P.instrs.length ≤ 4 ^ n ∧ ∀ x ∈ wordsOfLen n, P.eval x = andWord x)) ∧
    ((∀ V : MonoidVarietyPred,
        (∀ {L}, InMonoidProgVariety V L → InMonoidProgVariety V (fun x => !(L x))) ∧
        (∀ {L₁ L₂}, InMonoidProgVariety V L₁ → InMonoidProgVariety V L₂ →
          InMonoidProgVariety V (fun x => L₁ x && L₂ x)) ∧
        (∀ {L₁ L₂}, InMonoidProgVariety V L₁ → InMonoidProgVariety V L₂ →
          InMonoidProgVariety V (fun x => L₁ x || L₂ x))) ∧
      (PolySemigroupComputes Null2 (fun x => lookup x 0) ∧
        PolySemigroupComputes Null2 (fun x => lookup x 1) ∧
        ¬ PolySemigroupComputes Null2 CC0GroupProgramVarietiesCore.and2Word) ∧
      (∀ L, InProgVarietyStarLI aperiodicMonoidVariety L ↔
        InMonoidProgVariety aperiodicMonoidVariety L) ∧
      (∀ L, InProgVarietyStarLI solvableGroupVariety L ↔ InPGsol L) ∧
      (¬ PolyMonoidComputes (Multiplicative (ZMod 2)) zmod2Window ∧
        PolySemigroupComputes (WreathSemigroup RZ2 (Multiplicative (ZMod 2))) zmod2Window) ∧
      ((¬ ∀ (S : Type) [Semigroup S] [Fintype S] [DecidableEq S], InB1 S → InDA S) ∧
        (¬ ∀ (S : Type) [Semigroup S] [Fintype S] [DecidableEq S], InDA S → InB1 S)) ∧
      (∀ {m : Nat}, 2 ≤ m → ∀ φ : PureModFOFormula m 0,
        InCC0Any (fun x => φ.eval x Fin.elim0) ∧ InPGsol (fun x => φ.eval x Fin.elim0)) ∧
      (∀ L, InCC0Any L → ∃ m : Nat, 3 ≤ m ∧ InACC0 m L)) ∧
    ((∀ L, InPureAC0 L ↔
        ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
          AperiodicMonoid M ∧ PolyMonoidComputes M L) ∧
      (∀ L, InWLAC0 L → InPureAC0 L) ∧ ¬ InWLAC0 parityWord ∧
      (AperiodicMonoid BrandtB2Monoid ∧ ¬ InDA BrandtB2Monoid) ∧
      (InQLDADFA dfa_d1_2 ∧ ¬ FaultyMonoidQLDA (dfaStamp dfa_d1_2)) ∧
      ¬ InQLDADFA dfa_d1_3 ∧ ¬ InQLDADFA dfa_parity) :=
  ⟨⟨bst90_cc0_eq_p_gsol, fun p _ => bst90_cc0_p_eq_p_gp p, fun p _ => inCC0ModPower_iff_inPGp p,
     fun _ => inPGab_subset_inPGnil, fun _ _ _ => inPGp_subset_inPGnil, fun _ => inPGnil_subset_inPGsol,
     inCC0_two_strict_subset_four, fun p _ => cc0_primePower_not_or_and p,
     bst90_nilpotent_group_and_wall, s3_computes_and_exp⟩,
   ⟨inMonoidProgVariety_bool_closure, nullSemigroup_not_bool_closed,
     pst97_aperiodic_star_li_eq_aperiodic, pst97_solvable_star_li_eq_solvable,
     p_zmod2_strict_subset_zmod2_star_li, b1_and_da_incomparable,
     fun hm φ => pureModFO_in_cc0Any_and_p_gsol hm φ,
     fun _ h => (cc0_in_acc0_frontier_summary _).2 h⟩,
   ⟨bt88_three_level_trichotomy.1, kpt05_wlac0_hierarchy_bridge.1,
     kpt05_wlac0_hierarchy_bridge.2.1,
     ⟨cps06_stamp_variety_da_bridge.2.1.2.1, cps06_stamp_variety_da_bridge.2.1.2.2⟩,
     cp22_qlda_fo2reg_decidability_bridge.2.1.1,
     cp22_qlda_fo2reg_decidability_bridge.2.1.2.2.1,
     cp22_qlda_fo2reg_decidability_bridge.2.1.2.2.2.2⟩⟩

/-! ## Section 3: Complete `BMPT '97` Evaluation Dichotomy ↔ `Cook '85` & `BCDRT '89` -/

/-- **Bridge 2 (`bmpt97_cook85_bcdrt89_eval_taxonomy_bridge`, Peano-free):**
Collects all seven regimes of the `BMPT '97` circuit-evaluation classification
(`doi:10.1137/S0097539793249530`) and bridges them to `Cook '85` (`doi:10.1016/s0019-9958(85)80041-3`)
and `BCDRT '89` (`doi:10.1137/0218038`):
1. Non-solvable finite monoids (`A₅` and every `¬ SolvableMonoid M`) are `P`-complete (`CVP`),
   paired with `CVP ∈ P/poly` completeness in `cook85_parallel_taxonomy_atlas`;
2. Solvable groups resolve along abelian derived-series factors into cyclic `ZMod m` `DET`
   adjugate elimination (`v = (1 - L).adjugate *ᵥ b`), paired with `Cook '85` `DET` / `Berkowitz`
   `NC²` bridges;
3. `UT₃(ZMod m)` monoid circuits compile linearly (`5x` gates) to `ModDAGCircuit m`, separating
   prime `MOD_pL = co-MOD_pL` from composite `ZMod 6` zero divisors;
4. `U₁` evaluation reduces bidirectionally to `BCDRT '89` `InputGraph` / `NLGraph` (`NL`), paired
   with `NL = co-NL` (`immerman_szelepcsenyi_nl_eq_co_nl`);
5. `RZ2` DAG evaluation compiles into `LGraph` pointer chasing (`L`) and bounded-nilpotency
   semigroup trees collapse to constant zero (`AC⁰`), paired with `AC⁰ ⊊ NC¹` via `PARITY`. -/
theorem bmpt97_cook85_bcdrt89_eval_taxonomy_bridge :
    ((∀ C : BoolDAGCircuit, C.WellFormed →
        (boolDAGToMonoidCircuitA5 C).WellFormed ∧
        (boolDAGToMonoidCircuitA5 C).varCount = C.varCount ∧
        (boolDAGToMonoidCircuitA5 C).gates.length = 19 * C.gates.length ∧
        ∀ x : Word, (boolDAGToMonoidCircuitA5 C).eval x = C.eval x) ∧
      (∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M], ¬ SolvableMonoid M →
        ∃ K : Nat, 1 ≤ K ∧ ∀ C : BoolDAGCircuit, C.WellFormed →
          ∃ CM : MonoidCircuit M, CM.WellFormed ∧ CM.varCount = C.varCount ∧
            CM.gates.length ≤ K * C.gates.length ∧ ∀ x : Word, CM.eval x = C.eval x) ∧
      (PNP.Cook85NC1Reducibility.InPPoly cvpProblem ∧
        (InNC cvpProblem ↔ ∀ f, (∀ n, f.outLen n = 1) → PNP.Cook85NC1Reducibility.InPPoly f → InNC f))) ∧
    ((∀ (R : Type) [CommRing R] (n : Nat) (L : Matrix (Fin n) (Fin n) R),
        IsStrictLowerTri L → (1 - L).det = 1) ∧
      (∀ {m : Nat} [NeZero m] (C : MonoidCircuit (Multiplicative (ZMod m))),
          C.WellFormed → ∀ (x : Word),
        let L : Matrix (Fin C.gates.length) (Fin C.gates.length) (ZMod m) :=
          (zmodCircuitLowerMatrix C).map Int.cast
        let b : Fin C.gates.length → ZMod m := fun i => (zmodCircuitLeafVec C x i : ZMod m)
        let v : Fin C.gates.length → ZMod m := fun i =>
          Multiplicative.toAdd ((monoidEvalGates x C.gates []).getD i.val 1)
        IsStrictLowerTri L ∧ (1 - L).det = 1 ∧ v = (1 - L).adjugate *ᵥ b) ∧
      (∀ (G : Type) [Group G] [Fintype G], Group.IsSolvable G →
        ∃ d : Nat, derivedSeries G d = ⊥) ∧
      (NC1Equiv itMatProdProblem intDetProblem ∧ InNC2 intDetProblem ∧
        (∀ f, InDET f → InNC2 f) ∧ (∀ (R : Type) [CommRing R], InVNC2 R (detFamily R) ∧ InVP R (detFamily R)))) ∧
    ((∀ (m : Nat) (C : MonoidCircuit (UT3 (ZMod m))), C.WellFormed →
        ∃ C12 C23 C13 : ModDAGCircuit m,
          C12.WellFormed ∧ C23.WellFormed ∧ C13.WellFormed ∧
          C12.varCount = C.varCount ∧ C23.varCount = C.varCount ∧ C13.varCount = C.varCount ∧
          C12.gates.length = 5 * C.gates.length ∧ C23.gates.length = 5 * C.gates.length ∧
          C13.gates.length = 5 * C.gates.length ∧
          ∀ x : Word, C.evalVal x = ⟨C12.evalVal x, C23.evalVal x, C13.evalVal x⟩) ∧
      (∀ {I : Type} (G : GapLClass I) (p : Nat) [Fact p.Prime] {L₁ L₂ : I → Prop},
        InModpL G p L₁ → InModpL G p L₂ →
        InModpL G p (fun x => ¬ L₁ x) ∧ InModpL G p (fun x => L₁ x ∧ L₂ x)) ∧
      ((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0)) ∧
    ((∀ (C : MonoidCircuit U1Elem), C.WellFormed →
        C.accept = (fun u => decide (u = U1Elem.zero)) →
        (u1CircuitToInputGraph C).numVerts = C.gates.length + 2 ∧
        ∀ x : Fin C.varCount → Bool,
          (u1CircuitToInputGraph C).reachWithin x (u1CircuitToInputGraph C).numVerts
            (u1CircuitToInputGraph C).src (u1CircuitToInputGraph C).dst =
            C.eval ((List.finRange C.varCount).map x)) ∧
      (∀ {inN : Nat} (G : NLGraph inN) (x : Fin inN → Bool),
        ∃ C : MonoidCircuit U1Elem, C.WellFormed ∧
          C.gates.length ≤ (G.numStates + 1) * (G.numStates * (G.numStates + 1)) ∧
          (C.eval [] = true ↔ G.eval x = true)) ∧
      (∀ L : List Bool → Bool, PNP.BCDRT89SemiUnboundedCircuitCore.InNL L ↔ InCoNL L)) ∧
    ((∀ (C : SemigroupDAGCircuit RZ2) (hC : C.WellFormed) (x : Fin C.varCount → Bool),
        let G := rz2CircuitToLGraph C hC
        decide (G.run x G.numStates ⟨C.output, by have := hC.1; simp [G, rz2CircuitToLGraph]; omega⟩ =
          G.accept) = C.accept (C.evalVal 0 ((List.finRange C.varCount).map x))) ∧
      (∀ {k : Nat} {S : Type} [Semigroup S] {z : S},
        IsNilpotentSemigroup k S z → ∀ (t : SemigroupLeafTree S), k ≤ t.leaves →
          ∀ x : Word, t.eval x = z) ∧
      (InNC1 parityProblem ∧ InL parityProblem ∧ InDET parityProblem ∧ InNC2 parityProblem)) :=
  ⟨⟨boolDAGToMonoidCircuitA5_spec, bmpt97_nonSolvable_cvp_reduces_eval,
     cook85_parallel_taxonomy_atlas.2.2.2.2⟩,
   ⟨fun _ _ _ L hL => (strictLowerTri_one_sub_det_eq_one L hL).1,
     fun C hC x => zmodCircuit_eval_eq_adjugate C hC x,
     fun _ _ _ hG => (bmpt97_solvable_derived_abelian_factors _ hG).2.1,
     ⟨cook85_nc1_vs_det_matrix_product_bridge.2, cook85_berkowitz_det_bridge.1,
       cook85_berkowitz_det_bridge.2.1, cook85_berkowitz_det_bridge.2.2.1⟩⟩,
   ⟨ut3_monoidCircuit_to_modDAG, fun G p _ _ _ h1 h2 => (bmpt97_modpL_vs_coModqL_regime G).1 p h1 h2,
     bmpt97_cgpt06_klpt06_synthesis.2.2.2.2.1⟩,
   ⟨bmpt97_u1_eval_in_nl, fun G x => bmpt97_nlGraph_to_u1_circuit G x,
     fun _ => immerman_szelepcsenyi_nl_eq_co_nl⟩,
   ⟨rz2CircuitToLGraph_eval, fun hNil t ht x => bmpt97_nilpotent_semigroup_eval_collapse hNil t ht x,
     ⟨ac0_strictly_below_nc1_via_parity.1, ac0_strictly_below_nc1_via_parity.2.1,
       ac0_strictly_below_nc1_via_parity.2.2.2.1, ac0_strictly_below_nc1_via_parity.2.2.2.2.1⟩⟩⟩

/-! ## Section 4: `CGPT '06`, Davenport, `BBR '94` / `BS '94` Mod-`6` Gap, & `KLPT '06` EF Bridge -/

/-- **Bridge 3 (`cgpt06_bbr94_bs94_klpt06_frontier_bridge`, Peano-free):**
Unites coprime modular circuit bounds (`CGPT '06`), additive zero-sum combinatorics, composite
`MOD_6` degree breaks (`BBR '94` vs `BS '94`), and Ehrenfeucht–Fraïssé wire bounds (`KLPT '06`):
1. `CGPT '06` exponential depth-2 prime-power bound under `Nat.Coprime (p ^ k) q`, sharp `1`-gate
   non-coprime `MOD_6 → MOD_2, MOD_3` counterexamples, `CGPTCoprimeWirePrinciple`, and exact
   Davenport constant `D(ZMod m) = m`;
2. `29`-gate `{0,1}`-weight `MOD_2 ∘ MOD_6` circuit for `AND_6`, paired with `BBR '94`'s `O(√n)`
   weak-degree upper bound for `OR_n` modulo `6`, asymptotic separation against every `Ω(n)`
   prime-power weak rep, and `ZMod 6` strong-rep `deg = n` obstruction;
3. `KLPT '06` Ehrenfeucht–Fraïssé `FO[<]` parity indistinguishability, unconditional depth-2 `WLAC⁰`
   wire bounds, and explicit frontier `CompositeCC06OpenFrontier ↔ ∃ L : Word → Bool, ¬ InCC0 6 L`. -/
theorem cgpt06_bbr94_bs94_klpt06_frontier_bridge :
    ((∀ {p k q q' m : Nat} [Fact p.Prime] [Fact q'.Prime],
        1 ≤ k → 2 ≤ p ^ k → 2 ≤ q → q' ∣ q → Nat.Coprime (p ^ k) q → 16 * (p ^ k) ^ 2 ≤ m →
        ∀ C : ModAndCircuit (p ^ k) (2 * m + q'),
          (∀ x : Fin (2 * m + q') → Bool, C.eval x = modQFin q' (2 * m + q') x) →
          2 ^ ((m / (16 * (p ^ k) ^ 2)) / 2) ≤ (2 * m + 1) * C.size) ∧
      (∀ n : Nat,
        (∃ C : ACC0Circuit 6, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ 1 ∧ C.gates.length = n + 1 ∧
          (∀ g ∈ C.gates, acc0GateIsCC0 g = true) ∧
          ∀ x : Word, x.length = n →
            C.eval x = decide ((hammingWeightBool (fun i : Fin n => lookup x i.val)) % 2 ≠ 0)) ∧
        (∃ C : ACC0Circuit 6, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ 1 ∧ C.gates.length = n + 1 ∧
          (∀ g ∈ C.gates, acc0GateIsCC0 g = true) ∧
          ∀ x : Word, x.length = n →
            C.eval x = decide ((hammingWeightBool (fun i : Fin n => lookup x i.val)) % 3 ≠ 0))) ∧
      (∀ {m : Nat}, 1 ≤ m → ∀ xs : List (ZMod m), m ≤ xs.length →
        ∃ a b : Nat, a < b ∧ b ≤ xs.length ∧ ((xs.take b).drop a).sum = 0) ∧
      (∀ {m : Nat}, 1 ≤ m → ∀ l : List (ZMod m), l.Sublist (List.replicate (m - 1) (1 : ZMod m)) →
        l ≠ [] → l.sum ≠ 0)) ∧
    ((mod2Mod6And6Gates.length = 29 ∧
        ∀ x : Fin 6 → Bool,
          ((mod2Mod6And6Gates.countP fun g =>
            decide ((g.1 + (g.2.countP fun i => x i)) % 6 ≠ 0)) % 2 ≠ 0) ↔
            (andFin 6 x = true)) ∧
      (∀ n : Nat, WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
        (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n) ∧
      (∀ {p k : Nat} [Fact p.Prime], 1 ≤ k → ∀ C : Nat,
        ∃ n₀ : Nat, ∀ n ≥ n₀,
          WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
          ∀ P : ZModMLPoly (p ^ k) n, WeakRepMod (p ^ k) n (orFin n) P →
            C * (bbr94Mod6Poly n).degree < P.degree) ∧
      (∀ n ≥ 10,
        WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
        (bbr94Mod6Poly n).degree < n ∧
        ∀ P : ZModMLPoly 6 n, StrongRepMod 6 n (orFin n) P → P.degree = n)) ∧
    ((∀ (r : Nat) (φ : WordFOL 0), φ.qRank ≤ r →
        φ.eval (List.replicate (2 ^ r) true) Fin.elim0 =
          φ.eval (List.replicate (2 ^ r + 1) true) Fin.elim0 ∧
        parityWord (List.replicate (2 ^ r) true) ≠ parityWord (List.replicate (2 ^ r + 1) true)) ∧
      (InWLAC0AtDepth 2 d1_2_word ∧ ¬ InWLAC0AtDepth 2 u2Word ∧
        (∃ L : Word → Bool, InWLAC0AtDepth 3 L ∧ ¬ InWLAC0AtDepth 2 L) ∧
        (KLPTWireEFPrinciple → ¬ InWLAC0 d1_3_word ∧ ¬ InWLAC0 kB2Word)) ∧
      (CGPTCoprimeWirePrinciple → CGPTCoprimeWirePrinciple) ∧
      (CompositeCC06OpenFrontier ↔ ∃ L : Word → Bool, ¬ InCC0 6 L)) :=
  ⟨⟨fun hk h2p h2q hq' hcop hm C hcomp => cgpt06_coprime_primePow_exp_lb hk h2p h2q hq' hcop hm C hcomp,
     fun n => ⟨noncoprime_mod6_computes_mod2 n, noncoprime_mod6_computes_mod3 n⟩,
     fun hm xs hlen => davenport_zmod_zero_sum hm xs hlen,
     fun hm l hsub hne => davenport_zmod_sharp hm l hsub hne⟩,
   ⟨mod2_mod6_and6_29_gates_witness,
     bbr94_weakRep_or_mod6_sqrt_deg,
     fun hk C => primePow_vs_mod6_strict_degree_separation hk C,
     zmod6_smolensky_obstruction_witnesses.2.2⟩,
   ⟨ef_parity_indistinguishable,
     klpt06_ef_wire_lower_bound_bridge,
     fun h => h,
     Iff.rfl⟩⟩

/-! ## Section 5: Peano-Free Natural Proofs, Depth-2 Wire Bounds, & `ACC⁰` Frontier -/

/-- **Bridge 4 (`modular_cc0_natural_proofs_bridge`, Peano-free):**
Unites `CC⁰ = P(G_sol) ⊆ ACC⁰`, `WLAC⁰ ⊆ AC⁰ ⊆ NearLinearTC0`, `PARITY ∉ AC⁰`, unconditional depth-2
`Ω(n²)` `WLAC⁰` wire lower bounds, Razborov–Rudich natural proofs (`razborov_rudich_natural_proofs_barrier`),
and `firstHardTable` anti-largeness evasion (`firstHardTable_useful_yet_anti_large`), strictly
without assuming `Entailment.Consistent Peano`. -/
theorem modular_cc0_natural_proofs_bridge :
    ((∀ L, InCC0Any L → ∃ m : Nat, 3 ≤ m ∧ InACC0 m L) ∧
      (∀ L : Word → Bool, InWLAC0 L → InPureAC0 L ∧ InTC0Wires L ∧ ∀ t ≥ 1, InNearLinearTC0Wires t L)) ∧
    (∀ {C : ACC0Circuit 2} {n : Nat}, 16 ≤ n → C.WellFormed → C.varCount = n → C.depth ≤ 2 →
      (∀ g ∈ C.gates, acc0GateIsPure g = true) →
      (∀ x ∈ wordsOfLen n, C.eval x = u2Word x) →
      (n / 4) * (n / 4) ≤ 2 * PNP.KPT05WireLinearAC0LowerBoundCore.acc0WireCount C) ∧
    (∀ {C : ACC0Circuit 2} {n : Nat}, 16 ≤ n → C.WellFormed → C.varCount = n → C.depth ≤ 2 →
      (∀ g ∈ C.gates, acc0GateIsPure g = true) →
      (∀ x ∈ wordsOfLen n, C.eval x = pairSplit x) →
      (n / 4) * (n / 4) ≤ 2 * PNP.KPT05WireLinearAC0LowerBoundCore.acc0WireCount C) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
        (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
          ¬ LargeDensity (isFirstHardProp S) invDenom)) ∧
    ¬ InPPoly diagonalHardLang ∧
    (∀ {S : Nat → Nat} (F : PRFEnsemble S), PRFSecure F (fun _ => 2) →
      ∀ P : TruthTableProperty, LargeDensity P (fun _ => 2) → UsefulAgainstBitSize P S →
        ¬ ConstructiveProperty P) :=
  ⟨⟨fun _ h => (cc0_in_acc0_frontier_summary _).2 h,
     wire_linear_ac0_vs_acc0_tc0_ct19_bridge.1⟩,
   wire_linear_ac0_natural_proofs_bridge.1,
   wire_linear_ac0_natural_proofs_bridge.2.1,
   wire_linear_ac0_natural_proofs_bridge.2.2.1,
   wire_linear_ac0_natural_proofs_bridge.2.2.2.1,
   wire_linear_ac0_natural_proofs_bridge.2.2.2.2,
   fun F hSec => (bs94_ac0_parity_and_natural_proofs_bridge.2.2 F hSec).2⟩

/-! ## Section 6: Final Peano-Conditional Capstone (`[Entailment.Consistent Peano]`) -/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic in
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic in
/-- **Final Modular `CC⁰` & Program-Variety Peano Capstone (`modular_cc0_peano_synthesis`):**
Strictly isolates `[FFL.Entailment.Consistent Peano]` to this single final synthesis uniting:
1. All choice-free `decide` witnesses (`UT₃(𝔽₂)`, `S₃`, `A₅`, `29`-gate `MOD_2 ∘ MOD_6` `AND_6`,
   `WLAC⁰`/`QLDA`, `diagonalHardLang ∉ P/poly`);
2. Full `CC⁰ = P(G_sol)` / `CC⁰[p] = P(G_p)` / `G_nil` wall / `PST '97` `P(V * LI)` equivalences;
3. Full `BMPT '97` circuit-evaluation dichotomy (`A₅`, `DET`, `UT₃`, `U₁`, `RZ2`, nilpotent);
4. Full `CGPT '06` / `BBR '94` / `BS '94` / `KLPT '06` composite mod-`6` and EF wire bridges;
5. Constructive `Σ₃^p` / `Σ₂^p` lower bounds and Peano unprovability (`Peano ⊬ switchedNonCollapsePiSentence`). -/
theorem modular_cc0_peano_synthesis [Entailment.Consistent Peano] :
    ((UT3.e12 (1 : ZMod 2) * UT3.e23 1 ≠ UT3.e23 1 * UT3.e12 1) ∧
      (¬ Group.IsSolvable A5 ∧ Group.IsSolvable S3 ∧ ¬ Group.IsNilpotent S3) ∧
      (mod2Mod6And6Gates.length = 29 ∧
        ∀ x : Fin 6 → Bool,
          ((mod2Mod6And6Gates.countP fun g =>
            decide ((g.1 + (g.2.countP fun i => x i)) % 6 ≠ 0)) % 2 ≠ 0) ↔
            (andFin 6 x = true))) ∧
    ((∀ L, InCC0Any L ↔ InPGsol L) ∧
      (∀ (p : Nat) [Fact p.Prime] (L : Word → Bool), InCC0PrimePower p L ↔ InPGp p L) ∧
      (∀ L, InProgVarietyStarLI solvableGroupVariety L ↔ InPGsol L) ∧
      (∀ L, InProgVarietyStarLI aperiodicMonoidVariety L ↔
        InMonoidProgVariety aperiodicMonoidVariety L)) ∧
    ((∀ C : BoolDAGCircuit, C.WellFormed →
        (boolDAGToMonoidCircuitA5 C).WellFormed ∧
        (boolDAGToMonoidCircuitA5 C).gates.length = 19 * C.gates.length ∧
        ∀ x : Word, (boolDAGToMonoidCircuitA5 C).eval x = C.eval x) ∧
      (∀ (M : Type) [Monoid M] [Fintype M] [DecidableEq M], ¬ SolvableMonoid M →
        ∃ K : Nat, 1 ≤ K ∧ ∀ C : BoolDAGCircuit, C.WellFormed →
          ∃ CM : MonoidCircuit M, CM.WellFormed ∧ CM.gates.length ≤ K * C.gates.length ∧
            ∀ x : Word, CM.eval x = C.eval x) ∧
      (∀ (R : Type) [CommRing R] (n : Nat) (L : Matrix (Fin n) (Fin n) R),
        IsStrictLowerTri L → (1 - L).det = 1) ∧
      ((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0) ∧
      (∀ (r : Nat) (φ : WordFOL 0), φ.qRank ≤ r →
        φ.eval (List.replicate (2 ^ r) true) Fin.elim0 =
          φ.eval (List.replicate (2 ^ r + 1) true) Fin.elim0)) ∧
    ((∀ n : Nat, WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
        (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n) ∧
      (∀ {p k : Nat} [Fact p.Prime], 1 ≤ k → ∀ C : Nat,
        ∃ n₀ : Nat, ∀ n ≥ n₀,
          WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
          ∀ P : ZModMLPoly (p ^ k) n, WeakRepMod (p ^ k) n (orFin n) P →
            C * (bbr94Mod6Poly n).degree < P.degree)) ∧
    (¬ InPPoly diagonalHardLang ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬ HasCircuitOfBitSize (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      (Peano ⊬ switchedNonCollapsePiSentence)) :=
  ⟨⟨cc0_group_variety_decide_witnesses.1,
     cc0_group_variety_decide_witnesses.2.2.2,
     mod2_mod6_and6_29_gates_witness⟩,
   ⟨cc0_program_varieties_bt88_qlda_bridge.1.1,
     cc0_program_varieties_bt88_qlda_bridge.1.2.1,
     cc0_program_varieties_bt88_qlda_bridge.2.1.2.2.2.1,
     cc0_program_varieties_bt88_qlda_bridge.2.1.2.2.1⟩,
   ⟨bmpt97_cgpt06_klpt06_synthesis.1,
     bmpt97_cgpt06_klpt06_synthesis.2.1,
     bmpt97_cgpt06_klpt06_synthesis.2.2.1,
     bmpt97_cgpt06_klpt06_synthesis.2.2.2.2.1,
     bmpt97_cgpt06_klpt06_synthesis.2.2.2.2.2⟩,
   ⟨cgpt06_bbr94_bs94_klpt06_frontier_bridge.2.1.2.1,
     fun {_ _} _ hk C => cgpt06_bbr94_bs94_klpt06_frontier_bridge.2.1.2.2.1 hk C⟩,
   ⟨grand_wire_linear_ac0_qlda_peano_synthesis.2.2.2.1,
     fun c k => (unconditional_proved_separations_and_conservativity_panorama.1.1.2.1 c k).2,
     grand_wire_linear_ac0_qlda_peano_synthesis.2.2.2.2⟩⟩

end PNP.ModularCC0ProgramVarietiesAtlas
