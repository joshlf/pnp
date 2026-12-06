/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AvoidDualGoldwasserSipserAMCore
import PNP.AvoidInAMIntersectCoAMTheorem
import PNP.AvgNPToTFNPWitnessingCore
import PNP.AvoidAndIntuitionisticBounds
import PNP.RangeAvoidanceAndNktAsymmetry
import PNP.WeakPigeonholeTFNPSubclasses
import PNP.NearMaxCircuitAndLinearBounds
import PNP.InteractiveAndProbabilisticProofAtlas
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Range Avoidance, Arthur–Merlin (`AM ∩ coAM`), and Distributional `TFNP` Atlas

Unifies the four-part Range Avoidance, Arthur–Merlin, and `TFNP` synthesis without direct
Mathlib imports or external polynomial-hierarchy collapse imports:

1. **Concrete Multi-Output Circuit Bridges (`Section 1`):**
   - Connects `BWord n` and `List Bool` (`Word`), lifting `MultiOutputCircuit` stretching
     generators (`IsStretchingGenerator`, `IsAvoidSolution`) into `AvoidInst` / `AvoidWitness`
     and proving `multiOutput_stretch_avoid_prob` and `universalTTGen_am_intersect_coam`.
2. **Main `AM ∩ coAM` & `TFNP` Atlas (`Section 2`):**
   - `avoid_arthur_merlin_tfnp_atlas`: combines Modules 1–3 with all non-collapsing repository
     anchors (`AvoidAndIntuitionisticBounds`, `RangeAvoidanceAndNktAsymmetry`,
     `WeakPigeonholeTFNPSubclasses`, `NearMaxCircuitAndLinearBounds`, `InteractiveProofAtlas`,
     `MerlinArthurProofSystems`, `NaturalProofsBarrier`, and the constructive core of
     `GrandBarrierSynthesis`) strictly within `[propext, Classical.choice, Quot.sound]`.
3. **Isolated Peano Consistency Capstone (`Section 3`):**
   - `avoid_arthur_merlin_peano_synthesis`: pairs `avoid_arthur_merlin_tfnp_atlas` with
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under
     `[Entailment.Consistent Peano]`.
-/

namespace PNP.AvoidArthurMerlinAndTFNPAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.AvoidDualGoldwasserSipserAMCore
open PNP.AvoidInAMIntersectCoAMTheorem
open PNP.AvgNPToTFNPWitnessingCore
open PNP.AvoidAndIntuitionisticBounds
open PNP.RangeAvoidanceAndNktAsymmetry
open PNP.WeakPigeonholeTFNPSubclasses
open PNP.NearMaxCircuitAndLinearBounds
open PNP.InteractiveProofAtlas
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ### Section 1: `Word ↔ BWord` and `MultiOutputCircuit ↔ AvoidInst` Bridges -/

/-- Convert a `List Bool` word `w` into a fixed-length `BWord n` by reading bit `i` with
`false` padding beyond `w.length`. -/
def wordToBWord (n : Nat) (w : PNP.OracleCircuit.Word) : BWord n :=
  fun i => w.getD i.val false

/-- Convert a fixed-length `BWord n` into a `List Bool` word of exact length `n`. -/
def bwordToWord {n : Nat} (w : BWord n) : PNP.OracleCircuit.Word :=
  List.ofFn w

/-- Length invariant `(bwordToWord w).length = n`. -/
@[simp] theorem bwordToWord_length {n : Nat} (w : BWord n) :
    (bwordToWord w).length = n := by
  simp [bwordToWord]

/-- Round-trip `wordToBWord n (bwordToWord w) = w`. -/
@[simp] theorem wordToBWord_bwordToWord {n : Nat} (w : BWord n) :
    wordToBWord n (bwordToWord w) = w := by
  funext i
  simp [wordToBWord, bwordToWord, List.getD_eq_getElem?_getD, i.isLt]

/-- Round-trip `bwordToWord (wordToBWord n x) = x` when `x.length = n`. -/
theorem bwordToWord_wordToBWord {n : Nat} (x : PNP.OracleCircuit.Word) (hx : x.length = n) :
    bwordToWord (wordToBWord n x) = x := by
  refine List.ext_getElem (by simp [hx]) fun i hi1 hi2 => ?_
  have hi' : i < x.length := by simpa [hx] using hi2
  simp [bwordToWord, wordToBWord, List.getD_eq_getElem?_getD, hi']

/-- Convert a stretching `MultiOutputCircuit` (`G.inLen < G.outputs.length`) into an
`AvoidInst` instance. -/
def multiOutputToAvoidInst (G : MultiOutputCircuit)
    (hStretch : IsStretchingGenerator G) : AvoidInst where
  inLen := G.inLen
  outLen := G.outputs.length
  stretch := hStretch
  circuit x := wordToBWord G.outputs.length (evalMulti G (bwordToWord x))

/-- Exact equivalence between `AvoidWitness` on `multiOutputToAvoidInst G hStretch` and
`IsAvoidSolution G (bwordToWord y)`. -/
theorem avoidWitness_multiOutput_iff (G : MultiOutputCircuit)
    (hStretch : IsStretchingGenerator G) (y : BWord G.outputs.length) :
    AvoidWitness (multiOutputToAvoidInst G hStretch).circuit y ↔
      IsAvoidSolution G (bwordToWord y) := by
  constructor
  · intro hy
    have hy' := (avoidWitness_iff (multiOutputToAvoidInst G hStretch).circuit y).mp hy
    refine ⟨bwordToWord_length y, fun x hx hev => ?_⟩
    apply hy' (wordToBWord G.inLen x)
    dsimp only [multiOutputToAvoidInst]
    rw [bwordToWord_wordToBWord x hx, hev, wordToBWord_bwordToWord]
  · intro hy
    refine (avoidWitness_iff (multiOutputToAvoidInst G hStretch).circuit y).mpr fun x hx => ?_
    dsimp only [multiOutputToAvoidInst] at hx
    have hlen : (evalMulti G (bwordToWord x)).length = G.outputs.length := evalMulti_length G _
    have heq : evalMulti G (bwordToWord x) = bwordToWord y :=
      (bwordToWord_wordToBWord (evalMulti G (bwordToWord x)) hlen).symm.trans
        (congrArg (bwordToWord (n := G.outputs.length)) hx)
    exact hy.2 (bwordToWord x) (bwordToWord_length x) heq

/-- **Multi-Output Circuit Stretch Amplification Theorem (`multiOutput_stretch_avoid_prob`):**
for any stretching `MultiOutputCircuit` `G` and parameter `k`, a uniformly random `k`-tuple
`ys : Fin k → BWord G.outputs.length` avoids `stretchRangeFinset` with probability
`≥ 1 - (1 / 2 : ℚ) ^ k`, and every avoiding `k`-tuple witnesses `IsAvoidSolution G` on a
valid coordinate whenever outside `stretchRangeFinset`. -/
theorem multiOutput_stretch_avoid_prob (G : MultiOutputCircuit)
    (hStretch : IsStretchingGenerator G) (k : Nat) :
    (1 - (1 / 2 : ℚ) ^ k ≤
        stretchAvoidProb (multiOutputToAvoidInst G hStretch).circuit k) ∧
      (∀ ys : Fin k → BWord G.outputs.length,
        ys ∉ stretchRangeFinset (multiOutputToAvoidInst G hStretch).circuit k →
          ∃ j : Fin k, IsAvoidSolution G (bwordToWord (ys j))) := by
  refine ⟨stretchProd_avoid_prob_ge (multiOutputToAvoidInst G hStretch).circuit hStretch k, ?_⟩
  intro ys hys
  by_contra hnone
  apply hys
  rw [stretchRangeFinset_eq_pi]
  refine Fintype.mem_piFinset.mpr fun j => (mem_rangeFinset_iff _ _).mpr ?_
  by_contra hj
  exact hnone ⟨j, (avoidWitness_multiOutput_iff G hStretch (ys j)).mp (
    (avoidWitness_iff _ _).mpr fun x hx => hj ⟨x, hx⟩)⟩

/-- **Universal Truth-Table Generator `AVOID` Reduction in `AM ∩ coAM`:**
if a decision problem `L` reduces in `1` query to a stretching `MultiOutputCircuit` `G`
(for example `universalTTGen k s`), then `L` lies in `InAM L ∧ InCoAM L` with perfect
completeness `1` and soundness `≤ 2 ^ (-k)`. -/
theorem universalTTGen_am_intersect_coam {α : Type} {L : α → Prop}
    (G : α → MultiOutputCircuit) (hStretch : ∀ x : α, IsStretchingGenerator (G x))
    (dec : (x : α) → PNP.OracleCircuit.Word → Bool)
    (hCorrect : ∀ (x : α) (y : PNP.OracleCircuit.Word),
      IsAvoidSolution (G x) y → (dec x y = true ↔ L x)) :
    (∀ k : Nat, InAMWith 1 ((1 / 2 : ℚ) ^ k) L) ∧ InAM L ∧ InCoAM L := by
  let R : OneQueryAvoidRed L :=
    { inst := fun x => multiOutputToAvoidInst (G x) (hStretch x)
      dec := fun x y => dec x (bwordToWord y)
      correct := fun x y hy =>
        hCorrect x (bwordToWord y) ((avoidWitness_multiOutput_iff (G x) (hStretch x) y).mp hy) }
  exact oneQuery_avoid_in_am_inter_coam R

/-! ### Section 2: Unified `AVOID`, `AM ∩ coAM`, and `DistNP → AvgTFNP` Atlas -/

/-- **Main Synthesis Atlas (`avoid_arthur_merlin_tfnp_atlas`):**
unites Modules 1–3 (`AvoidDualGoldwasserSipserAMCore`, `AvoidInAMIntersectCoAMTheorem`,
`AvgNPToTFNPWitnessingCore`) with all non-collapsing repository anchors inside
`[propext, Classical.choice, Quot.sound]`:
- Dual Goldwasser–Sipser `AM` set upper bound and `k`-fold stretch probability;
- `SearchAMA`, `AVOID`-reducible `⊆ AM ∩ coAM`, self-contained `coNP ⊆ AM ⇒ PH` collapse,
  and conditional `AVOID → TFNP`;
- Constructive pigeonhole totality and conditional HNY '17 `DistNP → AvgTFNP` with honest
  scope guard;
- Explicit hard truth-table reductions (`universalTTGen`), weak pigeonhole `TFNP` subclasses
  (`DWPHP`, `RWPHP`, `SWPHP`), Williams `E/prMA` near-maximum bounds, Merlin–Arthur PH collapse
  and non-collapse barriers, Razborov–Rudich natural proofs barrier, and constructive
  `¬ InPPoly diagonalHardLang` separation. -/
theorem avoid_arthur_merlin_tfnp_atlas :
    -- (1) Dual Goldwasser–Sipser AM set upper bound & k-fold stretch avoidance:
    ((∀ {n m : Nat} (C : BWord n → BWord m), n < m → ∀ (k : Nat),
        1 - (1 / 2 : ℚ) ^ k ≤ stretchAvoidProb C k) ∧
      (∀ {n m : Nat} (C : BWord n → BWord m) (Good : Finset (BWord n)) {L : Nat},
        1 ≤ L → (∀ x ∈ Good, L ≤ (fiber C x).card) →
          (rangeCard C : ℚ) ≤ (Good.card : ℚ) / (L : ℚ) + ((2 ^ n - Good.card : Nat) : ℚ)) ∧
      (avoidCount c4Test = 16) ∧
      (hashLoad (rangeFinset c4Test) c4TestHashB3 (fun _ => false) = 2 ∧
        hashLoad (Finset.univ : Finset (BWord 5)) c4TestHashB3 (fun _ => false) = 4)) ∧
    -- (2) AVOID-reducible ⊆ AM ∩ coAM, self-contained PH collapse, conditional AVOID → TFNP:
    ((∀ {α : Type} {L : α → Prop}, OneQueryAvoidRed L →
        (∀ k : Nat, InAMWith 1 ((1 / 2 : ℚ) ^ k) L) ∧ InAM L ∧ InCoAM L) ∧
      (∀ {α : Type} {L : α → Prop},
        StrongInnerAMA α L → StrongInnerAMA α (fun x => ¬ L x) → InAM L ∧ InCoAM L) ∧
      ((∀ {β : Type} (Q : β → Prop), InCoNPBounded Q → InAM Q) →
        ∀ (k : Nat) {α : Type} (L : α → Prop),
          (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L) ∧
      ((∀ {β : Type} (P : β → Prop), InNPBounded P → Nonempty (OneQueryAvoidRed P)) →
        ∀ (k : Nat) {α : Type} (L : α → Prop),
          (InSigmaPK k L ∨ InPiPK k L) → InSigmaP2Bounded L ∧ InPiP2Bounded L) ∧
      (∀ (k : Nat),
        SearchAMADerandSpec AvoidInst (fun inst => Fin k → BWord inst.outLen)
          (fun inst ys => ys ∉ stretchRangeFinset inst.circuit k) (avoid_stretch_searchAMA k) →
          Nonempty (RandomizedTFNPReduction AvoidInst (fun inst => Fin k → BWord inst.outLen)
            (fun inst ys => ys ∉ stretchRangeFinset inst.circuit k))) ∧
      ((Finset.univ.filter fun y : BWord 5 =>
        y ∈ rangeFinset c4Test ∨ AvoidWitness c4Test y).card = 32)) ∧
    -- (3) Conditional HNY '17 DistNP → AvgTFNP witnessing & honest scope guard:
    ((∀ {m : Nat} (f : BWord (m + 1) → BWord m),
        ∃ a b : BWord (m + 1), a ≠ b ∧ f a = f b) ∧
      (∀ (H : HNYDistNPHypothesis),
        let T := hnyWitnessingSearch H.distNP H.zkp.compLen H.zkp.compress
        (∀ (n : Nat) (x : BWord (T.rel.instLen n)),
          ∃ w : BWord (T.rel.wLen n), T.rel.verif n x w = true) ∧
        AvgHardTFNP T H.zkp.TFNPSolverOK
          (fun n => H.distBound n + H.owf.owfErr n + H.zkp.zkpErr n)) ∧
      (∀ (I : DistNPInstance) (m : Nat → Nat),
        ∃ S : AvgTFNPSolver (hnyWitnessingSearch I m
          (fun _ _ w => fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ _)⟩)),
          ∀ n : Nat, avgTFNPSuccProb (hnyWitnessingSearch I m
            (fun _ _ w => fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ _)⟩)) S n = 1) ∧
      ((Finset.univ.filter fun x : BWord 3 =>
        (hnyWitnessingRel hnyMiniDistNP (fun _ => 3) (fun _ _ => hnyMiniCompress)).verif 0 x
          (packWitnessPair (fun _ => false) (fun _ => false) (fun _ => true)) = true).card = 8)) ∧
    -- (4) Repository Range Avoidance & Weak Pigeonhole TFNP anchors:
    ((∀ (k s : Nat), 1 ≤ s → ∀ y : PNP.OracleCircuit.Word,
        IsAvoidSolution (universalTTGen k s) y ↔
          y.length = 2 ^ k ∧
            ¬ ∃ (C : PNP.OracleCircuit.Circuit),
              IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s ∧
                PNP.ConstructiveKarpLipton.circuitTable k C = y) ∧
      (∀ (s : Nat → Nat), (∀ k : Nat, 1 ≤ s k) →
        ((∃ f : PNP.OracleCircuit.Word → PNP.OracleCircuit.Word,
            PNP.HeytingRefutationLattice.PolyTimeFn f ∧
            ∀ k : Nat, IsAvoidSolution (universalTTGen k (s k)) (f (ttAvoidInput k))) ↔
          (∃ T : PNP.OracleCircuit.Word → PNP.OracleCircuit.Word, ExpTimeFn T ∧
            ∀ k : Nat, (T (List.replicate k true)).length = 2 ^ k ∧
              ¬ ∃ C : PNP.OracleCircuit.Circuit,
                IsPureCircuit C ∧ C.WellFormed ∧ C.varCount = k ∧ C.gates.length ≤ s k ∧
                  PNP.ConstructiveKarpLipton.circuitTable k C = T (List.replicate k true)))) ∧
      (PNP.HeytingRefutationLattice.PolyReduces
        dwphpSearchProblem.toSearchProblem avoidSearchProblem.toSearchProblem) ∧
      (∀ (k s : Nat), genInLen k s < 2 ^ k → ∀ (y : PNP.OracleCircuit.Word),
        y.length = 2 ^ k →
        (∃ yHard : PNP.OracleCircuit.Word,
          IsAvoidSolution (universalTTGen k s) yHard ∧
          ¬ PureHasCircuitOfBitSize (PNP.ConstructiveKarpLipton.evalTable k yHard) k (3 * s)) ∧
        ((IsAvoidSolution (universalTTGen k s) y ∧
            ¬ PureHasCircuitOfBitSize (PNP.ConstructiveKarpLipton.evalTable k y) k (3 * s)) ∨
         (∃ w : PNP.OracleCircuit.Word,
           w.length = genInLen k s ∧ evalMulti (universalTTGen k s) w = y))) ∧
      (∀ {ctx : Nat} (I : PNP.TFNPBoundedArithLattice.PV1RWPHPInstance ctx),
        Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces I.toSearchProblem
          (weakPigeonToSWPHP I.toWeakPigeon).toSearchProblem)) ∧
      (∀ {ctx : Nat} (I : PV1DWPHPInstance ctx) (ρ : Fin ctx → Nat),
        ∃ y : Nat, I.IsAvoided ρ y)) ∧
    -- (5) Interactive Proofs, Near-Maximum Lower Bounds, Natural Proofs, and Constructive Core:
    ((PNP.MerlinArthurProofSystems.InBM_AM PNP.OptimalProofSystems.unSatWord →
        (∀ L : PNP.OracleCircuit.Word → Bool,
          PNP.SecondOrderPHHierarchy.InBM_PH L →
            PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∧
        (∀ L : PNP.OracleCircuit.Word → Bool,
          PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L ↔
            PNP.SecondOrderPHHierarchy.InBM_PiP 2 L) ∧
        PNP.BogdanovTrevisanAMDerandCore.InCoNPPoly PNP.SATCertificate.satWord) ∧
      (((∃ L : PNP.OracleCircuit.Word → Bool,
            PNP.SecondOrderPHHierarchy.InBM_PH L ∧
              ¬PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∨
          (∃ L : PNP.OracleCircuit.Word → Bool,
            ¬(PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L ↔
              PNP.SecondOrderPHHierarchy.InBM_PiP 2 L)) ∨
          (∃ L : PNP.OracleCircuit.Word → Bool,
            PNP.BogdanovTrevisanAMDerandCore.InCoNP L ∧
              ¬PNP.BogdanovTrevisanAMDerandCore.InNPPoly L) ∨
          ¬PNP.BogdanovTrevisanAMDerandCore.InCoNPPoly PNP.SATCertificate.satWord) →
        ¬PNP.MerlinArthurProofSystems.InBM_MA PNP.OptimalProofSystems.unSatWord ∧
        ¬PNP.MerlinArthurProofSystems.InBM_AM PNP.OptimalProofSystems.unSatWord ∧
        ¬(∀ L : PNP.OracleCircuit.Word → Bool,
          PNP.BogdanovTrevisanAMDerandCore.InCoNP L →
            PNP.MerlinArthurProofSystems.InBM_AM L)) ∧
      (KannanShamirBMRealizable → AvoidBootstrapSpec → ∀ (c : Nat), 1 ≤ c →
        ∃ (L : PNP.OracleCircuit.Word → Bool),
          InBM_ExpPrMA_Advice1 L ∧ ∀ n : Nat, 2 ≤ n → NearMaxHardAt L c n) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun C hnm k => stretchProd_avoid_prob_ge C hnm k,
      fun {_ _} C Good {L} hL hgood => dualGS_rangeCard_upper_bound C Good hL hgood,
      c4Test_avoidCount_decide,
      c4Test_hashLoad_sep_decide⟩
  · refine ⟨fun R => oneQuery_avoid_in_am_inter_coam R,
      fun hPos hNeg => avoid_adaptive_reducible_in_am_inter_coam hPos hNeg,
      fun hCoNP k {α} L hL => coNP_in_am_collapses_ph hCoNP k L hL,
      fun hNPHard k {α} L hL => oneQuery_avoid_np_hard_collapses_ph hNPHard k L hL,
      fun k H => ⟨avoid_conditional_to_tfnp k H⟩,
      by convert c4Test_oneQuery_cover_decide⟩
  · refine ⟨fun f => pigeonhole_collision_exists f,
      fun H => hny17_distNP_to_avgTFNP H,
      fun I m => hny17_honest_scope_guard I m,
      by convert hnyMiniCompress_collision_decide⟩
  · refine ⟨fun k s hs y => universalTTGen_avoid_iff_hard_truth_table k s hs y,
      fun s hs => avoid_in_fp_iff_explicit_hard_truth_table s hs,
      dwphp_reduces_to_avoid,
      fun k s hs y hy => avoid_hardness_vs_time_space_plasticity k s hs y hy,
      fun I => ⟨rwphp_reduces_to_swphp I⟩,
      fun I ρ => dwphp_total_exists I ρ⟩
  · refine ⟨fun hun => ?_, fun hNC => ?_, ?_,
      fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩
    · have hc := PNP.MerlinArthurProofSystems.unSatWord_in_AM_implies_ph_collapse_sigma2 hun
      exact ⟨hc.1, hc.2.2.1, hc.2.2.2.2⟩
    · have hno := no_pBounded_maProofSystem_of_ph_uncollapsed hNC
      exact ⟨hno.1, hno.2.1, hno.2.2.2.1⟩
    · intro hBM hBoot c hc
      exact ren_williams_e_prma_advice1_near_max_lower_bound hBM hBoot c hc

/-! ### Section 3: Isolated `[Consistent Peano]` Synthesis Capstone -/

/-- **Isolated Peano Consistency Capstone (`avoid_arthur_merlin_peano_synthesis`):**
combines `avoid_arthur_merlin_tfnp_atlas` with the repository's four-barrier synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`), isolating the
`[Entailment.Consistent Peano]` requirement strictly to this capstone. -/
theorem avoid_arthur_merlin_peano_synthesis [Entailment.Consistent Peano] :
    (∀ {α : Type} {L : α → Prop}, OneQueryAvoidRed L → InAM L ∧ InCoAM L) ∧
      (∀ (H : HNYDistNPHypothesis),
        let T := hnyWitnessingSearch H.distNP H.zkp.compLen H.zkp.compress
        (∀ (n : Nat) (x : BWord (T.rel.instLen n)),
          ∃ w : BWord (T.rel.wLen n), T.rel.verif n x w = true) ∧
        AvgHardTFNP T H.zkp.TFNPSolverOK
          (fun n => H.distBound n + H.owf.owfErr n + H.zkp.zkpErr n)) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) := by
  have hAtlas := avoid_arthur_merlin_tfnp_atlas
  have hFour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun R => (hAtlas.2.1.1 R).2,
    hAtlas.2.2.1.2.1,
    hFour.1.1.2.2.2.2.2.2,
    hFour.2.1.1⟩

end PNP.AvoidArthurMerlinAndTFNPAtlas
