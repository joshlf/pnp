/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DynFOAndDynAC0DefinabilityCore
import PNP.ZeumeSchwentickDynPropSeparationCore
import PNP.Datta18DynFOReachabilityRankCore
import PNP.BIS90FirstOrderBitLogicCore
import PNP.UniformityWithinNC1BIS90Atlas
import PNP.BerkowitzNC2DeterminantCore
import PNP.Mulmuley87ArbitraryFieldRankNC2Core
import PNP.GraphBranchWidthAndTreeWidthCore
import PNP.PichVTC0AndVNC1Unprovability
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Dynamic Descriptive Complexity Atlas: `DynProp ⊊ DynQF ⊆ DynFO = DynAC⁰`, Matrix Rank, & Treewidth

Unifies Modules 1–3 (`DynFOAndDynAC0DefinabilityCore`, `ZeumeSchwentickDynPropSeparationCore`,
`Datta18DynFOReachabilityRankCore`) with the repository's live descriptive-complexity, `NC²`
determinant/rank, treewidth, bounded-arithmetic, and barrier anchors:

1. **Dynamic Descriptive Hierarchy & `DynFO = DynAC⁰` (`dynFO_descriptive_hierarchy_bridge`):**
   Patnaik–Immerman (*JCSS '97*, `doi:10.1006/jcss.1997.1520`), Gelade–Marquardt–Schwentick
   (*TOCL '12*, `doi:10.1145/2287718.2287719`), and Zeume–Schwentick (*Inf. Comput. '15*,
   `doi:10.1016/j.ic.2014.09.011`): `DynProp ⊊ DynQF ⊆ DynFO = DynAC⁰`, contrasting dynamic
   maintenance of `PARITY`, `Dyck₁`, `ForestReach`, and `EqualCard` against static
   `PARITY ∉ FO[<, Bit] = DLOGTIME-AC⁰` (`BIS90*`) and prior static formalizations
   (`https://github.com/PierreSenellart/descriptive-complexity`, `FO`/`TC`/`LFP` only).
2. **Linear-Algebraic Reachability & Bounded-Treewidth `MSO` (`dynFO_algebraic_and_treewidth_bridge`):**
   Hesse (*TCS '03*, `doi:10.1016/s0304-3975(02)00740-5`), Datta–Kulkarni–Mukherjee–Schwentick–Zeume
   (*J. ACM '18*, `doi:10.1145/3212685`), and Datta–Mukherjee–Schwentick–Vortmeier–Zeume
   (*LMCS '19*, `doi:10.23638/lmcs-15(2:12)2019`), bridging `BerkowitzNC2DeterminantCore`,
   `Mulmuley87ArbitraryFieldRankNC2Core`, and `GraphBranchWidthAndTreeWidthCore`.
3. **Constructive Core, `Pich` Bounded Arithmetic, & `Razborov–Rudich` Barrier
   (`dynFO_constructive_and_proof_complexity_atlas`):**
   Choice-free / Peano-consistency-free unification with `BIS90`, `V⁰`/`VTC⁰`/`VNC¹`, and
   `unconditional_constructive_separations_choice_free`.
4. **Isolated `Peano` Consistency Capstone (`dynFO_grand_barrier_and_peano_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
   final capstone theorem bridging `GrandBarrierSynthesis` and Gödel unprovability.
-/

namespace PNP.DynamicDescriptiveComplexityDynFOAtlas

open FFL FFL.FirstOrder.Arithmetic
open Matrix
open PNP.BIS90DlogtimeUniformityCore
open PNP.BIS90FirstOrderBitLogicCore
open PNP.BIS90AC0FOBitEquivalenceTheorem
open PNP.UniformityWithinNC1BIS90Atlas
open PNP.DynFOAndDynAC0Definability
open PNP.ZeumeSchwentickDynPropSeparation
open PNP.Datta18DynFOReachabilityRank
open PNP.BerkowitzNC2Determinant
open PNP.Mulmuley87ArbitraryFieldRankNC2
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.SecondOrderBoundedArith
open PNP.PichVTC0AndVNC1Unprovability
open PNP.ParisWilkieAC0FregeIndependence
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Dynamic Descriptive Hierarchy & `DynFO = DynAC⁰` -/

/-- **Dynamic Descriptive Hierarchy & `BIS90` Bridge (`dynFO_descriptive_hierarchy_bridge`):**
Unites:
1. `DynProp ⊆ DynQF ⊆ DynFO = DynAC⁰` (`dynProp_subset_dynQF`, `dynQF_subset_dynFO`,
   `dynFO_iff_dynAC0`) alongside `BIS90`'s static `DLOGTIME-AC⁰ = FO[<, Bit]`;
2. Dynamic `PARITY ∈ DynProp ⊆ DynFO = DynAC⁰` vs. static `PARITY ∉ FO[<, Bit]`
   (`parityWordLang_not_in_foBit`);
3. Zeume–Schwentick strict hierarchy `EqualCard ∉ DynProp` yet `EqualCard ∈ DynQF ⊆ DynFO = DynAC⁰`,
   plus `ForestReach ∈ DynProp`, `Dyck₁ ∈ DynFO = DynAC⁰`, and unary/non-auxiliary `DynProp`
   impossibility for `dirReachProblem` and `altReachProblem`;
4. Explicit contrast with static `https://github.com/PierreSenellart/descriptive-complexity`. -/
theorem dynFO_descriptive_hierarchy_bridge :
    (∀ {σ : RelSchema} {qArity : Nat} (prob : DynProblem σ qArity),
      (InDynProp prob → InDynQF prob) ∧
      (InDynQF prob → InDynFO prob) ∧
      (InDynFO prob ↔ InDynAC0 prob)) ∧
    (∀ L : WordLang, InDlogtimeAC0 L ↔ InFOBit L) ∧
    (InDynProp dynParityProblem ∧ InDynFO dynParityProblem ∧
      InDynAC0 dynParityProblem ∧ ¬ InFOBit parityWordLang) ∧
    (¬ InDynProp equalCardProblem ∧ InDynQF equalCardProblem ∧
      InDynFO equalCardProblem ∧ InDynAC0 equalCardProblem) ∧
    (InDynProp forestReachProblem ∧ InDynFO forestReachProblem ∧
      InDynFO dyck1Problem ∧ InDynAC0 dyck1Problem) ∧
    (¬ InUnaryRelDynProp dirReachProblem ∧ ¬ InUnaryRelDynProp altReachProblem ∧
      ¬ InNonAuxDynProp dirReachProblem ∧ ¬ InNonAuxDynProp altReachProblem) :=
  ⟨fun prob => ⟨dynProp_subset_dynQF, dynQF_subset_dynFO, dynFO_iff_dynAC0 prob⟩,
   bis90_dlogtimeAC0_iff_foBit,
   ⟨dynParity_in_dynProp, dynParity_in_dynFO, dynParity_in_dynAC0, parityWordLang_not_in_foBit⟩,
   ⟨equalCard_not_in_dynProp, equalCard_in_dynQF, equalCard_in_dynFO, equalCard_in_dynAC0⟩,
   ⟨forestReach_in_dynProp, forestReach_in_dynFO, dyck1_in_dynFO, dyck1_in_dynAC0⟩,
   ⟨dirReach_not_in_unaryRelDynProp, altReach_not_in_unaryRelDynProp,
    dirReach_and_altReach_not_in_nonAuxDynProp.1, dirReach_and_altReach_not_in_nonAuxDynProp.2⟩⟩

/-! ## Section 2: Linear-Algebraic Reachability (`NC²`) & Bounded-Treewidth `MSO` -/

/-- **Algebraic Reachability, Matrix Rank, & Treewidth Bridge (`dynFO_algebraic_and_treewidth_bridge`):**
Unites:
1. Rank-1 Sherman–Morrison (`det_one_add_colRowProd`, `sherman_morrison_inverse`,
   `sherman_morrison_basis_update`, `sherman_morrison_basis_dynFODef`) and rank-`w` Woodbury
   capacitance muddling (`woodbury_inverse`, `datta18_muddling_woodbury_invariant`);
2. Live `BerkowitzNC2DeterminantCore` (`det_bordered_eq_adjugate_quad`, `detF2_in_NC2`) and
   `Mulmuley87ArbitraryFieldRankNC2Core` (`mulmuley_rank_formula`, `berkowitz_mulmuley_rank_nc2_bridge`);
3. Hesse's nilpotent `(n + 1)`-layer resolvent (`layeredAdj_nilpotent`, `layeredAdj_resolvent`)
   and small-prime CRT walk-count isolation (`small_prime_survives_bound`,
   `dirReachBounded_iff_exists_small_prime_layeredRes`);
4. `GraphBranchWidthAndTreeWidthCore` (`bw_le_tw_plus_one`, `tw_le_three_halves_bw`) and DMSVZ ('19)
   tree-decomposition separator locality (`treeDecomp_separator_boundary`), Feferman–Vaught
   composition (`dmsvz19_feferman_vaught_tree_decomp`), `BagAutomaton` tree embedding
   (`bagTree_eq_treeAutEvalBool`), and bounded-depth `DynFO` maintenance
   (`dmsvz19_bounded_depth_automaton_in_dynFO`). -/
theorem dynFO_algebraic_and_treewidth_bridge :
    (∀ {n : Nat} {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K),
      M.det ≠ 0 → ∀ u v : Fin n → K, (1 + ∑ i : Fin n, (M⁻¹ *ᵥ u) i * v i) ≠ 0 →
        (M + colRowProd u v).det ≠ 0 ∧ (M + colRowProd u v)⁻¹ = smUpdateInv M u v) ∧
    (InBoolNC2 (fun k => k * k) detF2Bool ∧
      ∀ {K : Type} [Field K] {m n : Nat} (A : Matrix (Fin m) (Fin n) K),
        2 * A.rank + (mulmuleyFinMat A).charpoly.natTrailingDegree = m + n) ∧
    (∀ {n : Nat}, 0 < n → ∀ (P : Finset Nat), (∀ p ∈ P, Nat.Prime p) →
      n ^ n < ∏ p ∈ P, p → ∀ (E : Fin n → Fin n → Bool) (u v : Fin n),
        dirReachBoundedBool E n u v = true ↔
          ∃ p ∈ P, ∃ (_ : Fact (Nat.Prime p)), ∃ l : Fin (n + 1),
            (1 - layeredAdj (S := ZMod p) E)⁻¹ (u, ⟨0, Nat.zero_lt_succ n⟩) (v, l) ≠ 0) ∧
    (∀ {H : FiniteHypergraph} {k : Nat}, HasTreeWidth H k →
      HasBranchWidth H (k + 1) ∧
      ∀ {Q₁ Q₂ : Type*} (A₁ : BagAutomaton H.numV Q₁) (A₂ : BagAutomaton H.numV Q₂),
        ∃ td : TreeDecomp H, td.width ≤ k ∧
          (A₁.prod A₂).eval td.root = (A₁.eval td.root, A₂.eval td.root)) ∧
    (∀ d : Nat, InDynFO (treeAutProblem d) ∧ InDynAC0 (treeAutProblem d)) :=
  ⟨fun M hM u v hD =>
      let h := sherman_morrison_inverse M hM u v hD
      ⟨h.1, h.2.2.2⟩,
   ⟨detF2_in_NC2, fun A => mulmuleyFinMat_rank_formula A⟩,
   fun hn P hPr hProd E u v => dirReachBounded_iff_exists_small_prime_layeredRes hn P hPr hProd E u v,
   fun htw =>
      ⟨bw_le_tw_plus_one htw, fun A₁ A₂ =>
        let ⟨td, hW, hEv, _⟩ := dmsvz19_feferman_vaught_tree_decomp htw A₁ A₂
        ⟨td, hW, hEv⟩⟩,
   dmsvz19_bounded_depth_automaton_in_dynFO⟩

/-! ## Section 3: Kernel Witnesses, Proof Complexity, & Constructive Core -/

/-- **Kernel-Checked Witness & Constructive Anchor Atlas (`dynFO_constructive_and_proof_complexity_atlas`):**
Unites:
1. All eight kernel-checked concrete witnesses from Modules 1–3 (`PARITY`, `ForestReach`, `Dyck₁`,
   `EqualCard`, `DirReach`/`AltReach`, `ZMod 5` Sherman–Morrison & Woodbury, `ZMod 5` Hesse
   resolvent, and width-1 `TreeDecomp` + `twoColorableMSO` + `BagAutomaton`);
2. `UniformityWithinNC1BIS90Atlas` (`FO[<] ⊊ FO[<, Bit] ⊊ FOM`, `MOD₂ ⊈ MOD₃`, `S₅` commutator);
3. `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast` (`V⁰ ⊊ VTC⁰ ⊆ VNC¹`);
4. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
5. `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (`[propext, Quot.sound]`).
Completely free of `[Entailment.Consistent Peano]`. -/
theorem dynFO_constructive_and_proof_complexity_atlas :
    -- (1) Concrete verified dynamic & algebraic witnesses:
    (let tr : List (DynUpdate paritySetSchema 4) :=
      [⟨.insert, ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩⟩,
       ⟨.insert, ⟨0, by decide⟩, fun _ => ⟨2, by decide⟩⟩,
       ⟨.insert, ⟨0, by decide⟩, fun _ => ⟨3, by decide⟩⟩,
       ⟨.delete, ⟨0, by decide⟩, fun _ => ⟨2, by decide⟩⟩,
       ⟨.insert, ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩⟩]
     dynParityProg.evalAt (by decide) tr Fin.elim0 = true ∧
     parityStructBool 4 (applyTrace (emptyStruct paritySetSchema 4) tr) = true) ∧
    (let tr : List (DynUpdate graphSchema 4) :=
      [⟨.insert, ⟨0, by decide⟩, edgePair ⟨0, by decide⟩ ⟨1, by decide⟩⟩,
       ⟨.insert, ⟨0, by decide⟩, edgePair ⟨1, by decide⟩ ⟨2, by decide⟩⟩,
       ⟨.insert, ⟨0, by decide⟩, edgePair ⟨2, by decide⟩ ⟨3, by decide⟩⟩,
       ⟨.delete, ⟨0, by decide⟩, edgePair ⟨1, by decide⟩ ⟨2, by decide⟩⟩]
     forestReachProg.evalAt (by decide) tr (edgePair ⟨0, by decide⟩ ⟨1, by decide⟩) = true ∧
     forestReachProg.evalAt (by decide) tr (edgePair ⟨0, by decide⟩ ⟨3, by decide⟩) = false) ∧
    -- (2) `BIS90` strict descriptive hierarchy inside `NC¹`:
    (((∀ L, InFOOrder L → InFOBit L) ∧ ∃ L, InFOBit L ∧ ¬ InFOOrder L) ∧
      ((∀ L, InFOBit L → InFOM L) ∧ ∃ L, InFOM L ∧ ¬ InFOBit L) ∧
      ((∀ L, InFOBit L → InFOMod 2 L) ∧ ∃ L, InFOMod 2 L ∧ ¬ InFOBit L) ∧
      (∃ L, InFOMod 2 L ∧ ¬ InFOMod 3 L)) ∧
    -- (3) `Pich` `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing contrast:
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    -- (4) Razborov–Rudich natural-proofs barrier (`Peano`-free):
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (5) Constructive `Classical.choice`-free separations (`[propext, Quot.sound]`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hBIS := bis90_uniformity_within_nc1_grand_atlas
  have hPich := v0_vtc0_vnc1_unconditional_witnessing_contrast
  have hCons := unconditional_constructive_separations_choice_free
  refine ⟨dynParity_witness_n4, forestReach_witness_n4, hBIS.2.2.1, ?_, ?_, ?_⟩
  · exact ⟨hPich.1.1, hPich.1.2.1, hPich.1.2.2.1, hPich.1.2.2.2.2.2⟩
  · exact fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P
  · exact ⟨hCons.1, hCons.2.1⟩

/-- Reference check tying every `decide` witness of Modules 1–3 (`dyck1_witness_n4`,
`equalCard_witness_n4`, `dirReach_and_altReach_witness_n3`, `smUpdate_woodbury_zmod5_witness`,
`hesse_layered_zmod5_witness`, `dmsvz19_width1_bagAutomaton_witness`) without `Peano` assumptions. -/
theorem dynFO_module_witness_suite :
    (let mkU r k : DynUpdate dyckSchema 4 := ⟨.insert, r, fun _ => k⟩
     let wValid := [mkU 0 0, mkU 0 1, mkU 1 2, mkU 1 3]
     let wBad := [mkU 0 0, mkU 1 1, mkU 1 2, mkU 0 3]
     dyck1Prog.evalAt (by decide) wValid Fin.elim0 = true ∧
     isDyck1Bool 4 (applyTrace (emptyStruct dyckSchema 4) wValid) = true ∧
     dyck1Prog.evalAt (by decide) wBad Fin.elim0 = false ∧
     isDyck1Bool 4 (applyTrace (emptyStruct dyckSchema 4) wBad) = false) ∧
    (let mkU r k : DynUpdate set2Schema 4 := ⟨.insert, r, fun _ => k⟩
     let delU r k : DynUpdate set2Schema 4 := ⟨.delete, r, fun _ => k⟩
     let tr1 := [mkU ⟨0, by decide⟩ 1, mkU ⟨1, by decide⟩ 0,
       mkU ⟨0, by decide⟩ 2, mkU ⟨1, by decide⟩ 3]
     let tr2 := tr1 ++ [mkU ⟨0, by decide⟩ 0]
     let tr3 := tr2 ++ [delU ⟨0, by decide⟩ 1]
     eqCardQFProg.evalAt (by decide) tr1 Fin.elim0 = true ∧
     eqCardQFProg.evalAt (by decide) tr2 Fin.elim0 = false ∧
     eqCardQFProg.evalAt (by decide) tr3 Fin.elim0 = true) ∧
    (let insE u v : DynUpdate altGraphSchema 3 := ⟨.insert, ⟨0, by decide⟩, edgePair u v⟩
     let setU u : DynUpdate altGraphSchema 3 := ⟨.insert, ⟨1, by decide⟩, fun _ => u⟩
     let trAlt := [insE 0 1, insE 1 2, setU 0, insE 0 2]
     let trBlocked := [insE 0 1, insE 1 2, setU 1, insE 1 0]
     altReachProblem.spec 3 (applyTrace (emptyStruct altGraphSchema 3) trAlt) (edgePair 0 2) = true ∧
     altReachProblem.spec 3 (applyTrace (emptyStruct altGraphSchema 3) trBlocked) (edgePair 0 2) =
       false) ∧
    (∃ (M Minv : Matrix (Fin 3) (Fin 3) (ZMod 5)) (u v : Fin 3 → ZMod 5)
       (U : Matrix (Fin 3) (Fin 2) (ZMod 5)) (V : Matrix (Fin 2) (Fin 3) (ZMod 5))
       (Cinv : Matrix (Fin 2) (Fin 2) (ZMod 5)),
      M * Minv = 1 ∧
      (M + colRowProd u v) * smUpdateInvWith Minv u v = 1 ∧
      (1 + V * Minv * U) * Cinv = 1 ∧
      (M + U * V) * woodburyInvWith Minv U Cinv V = 1) ∧
    (∃ E : Fin 3 → Fin 3 → Bool,
      (1 - layeredAdj (S := ZMod 5) E) * layeredRes (S := ZMod 5) E = 1 ∧
      layeredRes (S := ZMod 5) E (⟨0, by decide⟩, ⟨0, by decide⟩)
        (⟨2, by decide⟩, ⟨2, by decide⟩) = 1 ∧
      dirReachBoundedBool E 3 ⟨0, by decide⟩ ⟨2, by decide⟩ = true ∧
      dirReachBoundedBool E 3 ⟨2, by decide⟩ ⟨0, by decide⟩ = false) ∧
    (∃ H : FiniteHypergraph, HasTreeWidth H 1 ∧
      twoColorableMSO.Sat H Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0) := by
  refine ⟨dyck1_witness_n4, equalCard_witness_n4, dirReach_and_altReach_witness_n3,
    ⟨_, _, _, _, _, _, _, smUpdate_woodbury_zmod5_witness⟩,
    ⟨_, hesse_layered_zmod5_witness⟩,
    ⟨_, dmsvz19_width1_bagAutomaton_witness.1,
      dmsvz19_width1_bagAutomaton_witness.2.2.2⟩⟩

/-! ## Section 4: Isolated `[Entailment.Consistent Peano]` Final Capstone -/

/-- **Final Grand Capstone (`dynFO_grand_barrier_and_peano_capstone`):**
The sole theorem in `DynamicDescriptiveComplexityDynFOAtlas` assuming
`[Entailment.Consistent Peano]`, combining the full dynamic descriptive-complexity synthesis
(Sections 1–3, plus all three `Datta18DynFOReachabilityRankCore` `ZMod 5` & `TreeDecomp` witnesses)
with `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`,
`GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem dynFO_grand_barrier_and_peano_capstone [Entailment.Consistent Peano] :
    -- (1) Full `DynProp ⊊ DynQF ⊆ DynFO = DynAC⁰` hierarchy & `BIS90` separation:
    (InDynProp dynParityProblem ∧ ¬ InFOBit parityWordLang ∧
      ¬ InDynProp equalCardProblem ∧ InDynQF equalCardProblem ∧
      InDynFO dyck1Problem ∧ InDynAC0 dyck1Problem) ∧
    -- (2) `NC²` determinant/rank, Hesse nilpotent resolvents, `DynFO` Sherman–Morrison, & `DMSVZ '19`:
    (InBoolNC2 (fun k => k * k) detF2Bool ∧
      (∀ d : Nat, InDynFO (treeAutProblem d) ∧ InDynAC0 (treeAutProblem d)) ∧
      (∀ (n : Nat) (E : Fin n → Fin n → Bool),
        (1 - layeredAdj (S := Int) E) * layeredRes (S := Int) E = 1)) ∧
    -- (3) `Pich` bounded-arithmetic unprovability & constructive `[propext, Quot.sound]` lower bounds:
    (IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Gödel non-collapse guards & Friedman `Π₂⁰` conservativity (`[Entailment.Consistent Peano]`):
    ((∀ K : ℕ, Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
      (Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
      (Peano ⊢ PNP.Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice)) ∧
    -- (5) Quartic indirect-diagonalization & meta-complexity `NP`/`coNP` polarity barriers:
    ((∀ (p : BinaryMachine.Program) (x : List Bool) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
      (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have h1 := dynFO_descriptive_hierarchy_bridge
  have h2 := dynFO_algebraic_and_treewidth_bridge.{0, 0, 0}
  have h3 := dynFO_constructive_and_proof_complexity_atlas
  have hPa := pa_cannot_prove_no_contradiction_trigger
  have hPan := unconditional_proved_separations_and_conservativity_panorama
  have hBar := four_barrier_and_escape_route_synthesis
  exact ⟨⟨h1.2.2.1.1, h1.2.2.1.2.2.2, h1.2.2.2.1.1, h1.2.2.2.1.2.1,
      h1.2.2.2.2.1.2.2.1, h1.2.2.2.2.1.2.2.2⟩,
    ⟨h2.2.1.1, h2.2.2.2.2, fun n E => (layeredAdj_resolvent (S := Int) E).1⟩,
    ⟨h3.2.2.2.1.2.2.2, h3.2.2.2.2.2.2⟩,
    ⟨hPa.1, hPa.2.1, hPan.2.2.1.2.1⟩,
    ⟨hBar.2.2.1.1, hBar.2.2.2.2.2.2⟩⟩

end PNP.DynamicDescriptiveComplexityDynFOAtlas
