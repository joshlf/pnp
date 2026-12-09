/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GPT22AverageCaseAndRegularResXorCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Linear Branching Programs, Directional Affine Extractors, & Proof-Complexity Atlas

This module is the master synthesis and Peano-free atlas uniting the Gryaznov–Pudlák–Talebanfard
(*CCC 2022*, LIPIcs Vol. 234, Art. 4, pp. 4:1–4:16, `https://doi.org/10.4230/LIPIcs.CCC.2022.4`)
development with the `Res(⊕)` proof-complexity hierarchy and all classical complexity barriers:

1. **Parity Resolution Refinement Hierarchy (`TreeRes(⊕) → RegularRes(⊕) ≤_p DAG-Res(⊕)`):**
   - Compiles every tree-like `TreeResXorProof cnf` (pruning tautology leaves and linearly redundant
     pivots under path-basis tracking) into a weakly read-once `LinearBPSearchSolver cnf` of size
     `≤ π.size`, and composes with `gpt22_thm20_part2_weaklyRO_to_regularResXor` to obtain a
     `RegularResXorProof cnf` of size `≤ 3 * (2 * n + 1) * π.size + 1`
     (`treeResXor_to_regularResXor`, `treeResXor_p_simulates_to_regular_and_dag`).
   - Combines `TreeRes(⊕) ≤_p RegularRes(⊕) ≤_p DAG-Res(⊕)` with `TreeResXorAndAtlas`
     (`treeResXor_strictly_p_dominated_by_dagResXor` and `master_tree_vs_dag_phase_transition_atlas`).
2. **Peano-Free Unconditional & Barrier Atlas (`gpt22_directional_affine_extractors_and_peano_free_atlas`):**
   Unifies without any arithmetic consistency hypothesis:
   - Explicit finite-field trace DAEs (`prop6_linear_forms_via_trace`, `Lemma 13`, `Lemma 14`
     with exact sign repair `quadTraceFn_zero_coeff_sign_witness`, and `Theorem 15`
     `cubicTraceDAE`),
   - Strongly read-once linear BP worst-case and average-case lower bounds (`Lemma 4`, `Lemma 9`,
     `Theorem 11`, repaired `Lemma 16` + `ce11` multipath refutation + `sharedSinkCE` sink-splitting
     repair, `Claim 18`, `Theorem 17` + `s0_and2_counterexample`, and `Corollary 19`),
   - `RegularRes(⊕) ↔ WeaklyReadOnce` equivalence (`Theorem 20` + 3-node projection repair),
   - Relativization, Razborov–Rudich natural proofs, Aaronson–Wigderson algebrization, and `V⁰`/
     `VTC⁰`/`VNC¹` KPT unprovability barriers.
3. **Isolated Peano Grand Capstone (`gpt22_and_four_barriers_grand_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final
   synthesis theorem uniting Section 2 with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LinearBPAndDirectionalAffineExtractorsAtlas

open PNP.FiniteSearch (Assignment Formula)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.XORCommFourierSparsityCore
  (vecZero vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor vecZMod_injective
    vecXor_self f2Dot f2Dot_zero_left f2Dot_xor_right unnormHat boolSign)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace orthComp mem_orthComp orthComp_orthComp)
open PNP.GPT22DirectionalAffineExtractorCore
  (GF2 traceBool vecToGF2 IsAffineExtractor IsAffineDisperser IsDirectionalAffineExtractor
    IsDirectionalAffineDisperser prop6_linear_forms_via_trace
    gpt22_lemma13_bent_is_affine_extractor gpt22_lemma13_bent_is_affine_disperser
    quadTraceFn quadTraceFn_zero_coeff_sign_witness gpt22_lemma14_quad_trace_extractor
    cubicTraceDAE gpt22_thm15_cubic_trace_dae gpt22_thm15_cubic_trace_disperser)
open PNP.GPT22LinearBPAndAffineMixedCore
  (LinearBPNode LinearBP LinearBP.size LinearBP.child LinearBP.child_gt LinearBP.child_lt
    LinearBP.eval LinearBP.ComputesFn BPPath BPPath.queries BPPath.accepts BPPath.querySpan
    CanReach CanReach.refl CanReach.trans CanReach.step CanReach.le_and_lt
    PreSubspace preSubspace_root PostSubspace IsWeaklyReadOnce IsStronglyReadOnce
    gpt22_lemma4_pdt_to_strongly_ro_bp IsDAffineMixed gpt22_thm11_strongly_ro_worst_case_lb)
open PNP.GPT22FullBPAndRefutationCore
  (IsFullBP IsDownstreamOrthogonal IsAntichain mkFullBP gpt22_lemma16_repaired_full_bp
    ce11 ce11_isStronglyReadOnce gpt22_lemma16_strongly_ro_refutation
    ce11_repaired_downstream_orthogonal)
open PNP.GPT22AverageCaseAndRegularResXorCore
  (sharedSinkCE sharedSinkCE_not_full_and_repaired fnDist s0_and2_counterexample
    gpt22_thm17_strongly_ro_average_case_lb gpt22_cor19_cubic_trace_average_case_lb
    LinearBPSearchSolver LinearBPSearchSolver.size IsRegularDAGResXor RegularResXorProof
    RegularResXorProof.size regularResXorSystem gpt22_thm20_part1_resXor_to_linearBP
    thm20_case1_three_node_counterexample gpt22_thm20_part2_weaklyRO_to_regularResXor)
open PNP.ResXorLinearAlgebraCore
  (LinLit LinLit.eval LinLit.neg LinLit.eval_neg LinClause LinClause.eval
    clauseToLinClause eval_clauseToLinClause isLinTautCert_sound isLinWeakenCert_sound
    TreeResXorTree TreeResXorTree.size TreeResXorProof TreeResXorProof.size
    treeResXorSystem DAGResXorProof dagResXorSystem)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem zmod2_eq_one_or_zero (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl

@[simp] private theorem vecZMod_zmodToVec {n : Nat} (v : Fin n → ZMod 2) :
    vecZMod (zmodToVec v) = v :=
  (vecZModEquiv n).right_inv v

private theorem f2Dot_eq_true_iff_dot {n : Nat} (q x : Assignment n) :
    f2Dot q x = true ↔ vecZMod q ⬝ᵥ vecZMod x = 1 := by
  dsimp only [f2Dot]; simp

private theorem f2Dot_eq_false_iff_dot {n : Nat} (q x : Assignment n) :
    f2Dot q x = false ↔ vecZMod q ⬝ᵥ vecZMod x = 0 := by
  rcases zmod2_eq_one_or_zero (vecZMod q ⬝ᵥ vecZMod x) with h0 | h1
  · constructor
    · intro _; exact h0
    · intro _; by_contra hne
      have ht : f2Dot q x = true := by cases h : f2Dot q x <;> simp_all
      rw [f2Dot_eq_true_iff_dot, h0] at ht; cases ht
  · constructor
    · intro hf; exfalso; have ht := (f2Dot_eq_true_iff_dot q x).mpr h1
      rw [ht] at hf; cases hf
    · intro h0; rw [h1] at h0; cases h0

private theorem exists_orthComp_dot_one {n : Nat} {Q : LinearSubspace n}
    {w : Assignment n} (hw : vecZMod w ∉ Q) :
    ∃ δ : Assignment n, vecZMod δ ∈ orthComp Q ∧ f2Dot w δ = true := by
  have hnot_orth : vecZMod w ∉ orthComp (orthComp Q) := by
    rw [orthComp_orthComp]; exact hw
  rw [mem_orthComp] at hnot_orth
  push Not at hnot_orth
  obtain ⟨u, hu, hne⟩ := hnot_orth
  refine ⟨zmodToVec u, ?_, ?_⟩
  · simpa using hu
  · rw [f2Dot_eq_true_iff_dot, vecZMod_zmodToVec]
    rcases zmod2_eq_one_or_zero (vecZMod w ⬝ᵥ u) with h0 | h1
    · exact False.elim (hne h0)
    · exact h1

private theorem orth_f2Dot_eq_false {n : Nat} {V : LinearSubspace n} {δ r : Assignment n}
    (hδ : vecZMod δ ∈ orthComp V) (hr : vecZMod r ∈ V) :
    f2Dot r δ = false :=
  (f2Dot_eq_false_iff_dot r δ).mpr (by
    rw [dotProduct_comm]; exact (mem_orthComp V (vecZMod δ)).mp hδ (vecZMod r) hr)

private theorem linLit_eval_iff_f2Dot {n : Nat} (l : LinLit n) (x : Assignment n) :
    l.eval x = true ↔ f2Dot l.vec x = l.rhs := by
  dsimp only [LinLit.eval]
  rw [PNP.GPT22AverageCaseAndRegularResXorCore.resF2Dot_eq_f2Dot]
  cases f2Dot l.vec x <;> cases l.rhs <;> simp

private theorem linClause_eval_eq_false_iff {n : Nat} (C : LinClause n) (x : Assignment n) :
    C.eval x = false ↔ ∀ l ∈ C, l.eval x = false := by
  dsimp only [LinClause.eval]
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
  push Not
  refine ⟨fun h l hl => Bool.eq_false_iff.mpr (h l hl), fun h l hl => by
    rw [h l hl]; decide⟩

/-! ## Section 1: `TreeRes(⊕) → RegularRes(⊕) ≤_p DAG-Res(⊕)` Simulation Chain -/

private def leafBP (n : Nat) : LinearBP n where
  numInner := 0
  numSinks := 1
  nonempty := Nat.zero_lt_one
  nodes := fun i => Fin.elim0 i
  sinkLabel := fun _ => false
  child0_gt := fun i => Fin.elim0 i
  child0_lt := fun i => Fin.elim0 i
  child1_gt := fun i => Fin.elim0 i
  child1_lt := fun i => Fin.elim0 i

private def liftL {n : Nat} (B0 B1 : LinearBP n) (v : Nat) : Nat :=
  if v < B0.numInner then 1 + v else 1 + B0.numInner + B1.numInner + (v - B0.numInner)

private def liftR {n : Nat} (B0 B1 : LinearBP n) (v : Nat) : Nat :=
  if v < B1.numInner then 1 + B0.numInner + v
  else 1 + B0.numInner + B1.numInner + B0.numSinks + (v - B1.numInner)

private def branchBP {n : Nat} (q : Assignment n) (B0 B1 : LinearBP n) : LinearBP n where
  numInner := 1 + B0.numInner + B1.numInner
  numSinks := B0.numSinks + B1.numSinks
  nonempty := by omega
  nodes := fun i =>
    if h0 : i.val = 0 then
      { query := q, child0 := liftL B0 B1 0, child1 := liftR B0 B1 0 }
    else if hL : i.val < 1 + B0.numInner then
      let u := B0.nodes ⟨i.val - 1, by omega⟩
      { query := u.query, child0 := liftL B0 B1 u.child0, child1 := liftL B0 B1 u.child1 }
    else
      let u := B1.nodes ⟨i.val - (1 + B0.numInner), by omega⟩
      { query := u.query, child0 := liftR B0 B1 u.child0, child1 := liftR B0 B1 u.child1 }
  sinkLabel := fun s =>
    if hs : s.val < B0.numSinks then B0.sinkLabel ⟨s.val, hs⟩
    else B1.sinkLabel ⟨s.val - B0.numSinks, by omega⟩
  child0_gt := fun i => by
    dsimp only
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte, liftL]; split_ifs <;> omega
    · by_cases hL : i.val < 1 + B0.numInner
      · simp only [h0, hL, ↓reduceDIte]
        have hgt := B0.child0_gt ⟨i.val - 1, by omega⟩
        change i.val - 1 < (B0.nodes ⟨i.val - 1, _⟩).child0 at hgt
        dsimp only [liftL]; split_ifs <;> omega
      · simp only [h0, hL, ↓reduceDIte]
        have hgt := B1.child0_gt ⟨i.val - (1 + B0.numInner), by omega⟩
        change i.val - (1 + B0.numInner) < (B1.nodes ⟨i.val - (1 + B0.numInner), _⟩).child0 at hgt
        dsimp only [liftR]; split_ifs <;> omega
  child0_lt := fun i => by
    dsimp only
    by_cases h0 : i.val = 0
    · have hlt := B0.nonempty
      simp only [h0, ↓reduceDIte, liftL]; split_ifs <;> omega
    · by_cases hL : i.val < 1 + B0.numInner
      · simp only [h0, hL, ↓reduceDIte]
        have hlt := B0.child0_lt ⟨i.val - 1, by omega⟩
        change (B0.nodes ⟨i.val - 1, _⟩).child0 < B0.numInner + B0.numSinks at hlt
        dsimp only [liftL]; split_ifs <;> omega
      · simp only [h0, hL, ↓reduceDIte]
        have hlt := B1.child0_lt ⟨i.val - (1 + B0.numInner), by omega⟩
        change (B1.nodes ⟨i.val - (1 + B0.numInner), _⟩).child0 < B1.numInner + B1.numSinks at hlt
        dsimp only [liftR]; split_ifs <;> omega
  child1_gt := fun i => by
    dsimp only
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte, liftR]; split_ifs <;> omega
    · by_cases hL : i.val < 1 + B0.numInner
      · simp only [h0, hL, ↓reduceDIte]
        have hgt := B0.child1_gt ⟨i.val - 1, by omega⟩
        change i.val - 1 < (B0.nodes ⟨i.val - 1, _⟩).child1 at hgt
        dsimp only [liftL]; split_ifs <;> omega
      · simp only [h0, hL, ↓reduceDIte]
        have hgt := B1.child1_gt ⟨i.val - (1 + B0.numInner), by omega⟩
        change i.val - (1 + B0.numInner) < (B1.nodes ⟨i.val - (1 + B0.numInner), _⟩).child1 at hgt
        dsimp only [liftR]; split_ifs <;> omega
  child1_lt := fun i => by
    dsimp only
    by_cases h0 : i.val = 0
    · have hlt := B1.nonempty
      simp only [h0, ↓reduceDIte, liftR]; split_ifs <;> omega
    · by_cases hL : i.val < 1 + B0.numInner
      · simp only [h0, hL, ↓reduceDIte]
        have hlt := B0.child1_lt ⟨i.val - 1, by omega⟩
        change (B0.nodes ⟨i.val - 1, _⟩).child1 < B0.numInner + B0.numSinks at hlt
        dsimp only [liftL]; split_ifs <;> omega
      · simp only [h0, hL, ↓reduceDIte]
        have hlt := B1.child1_lt ⟨i.val - (1 + B0.numInner), by omega⟩
        change (B1.nodes ⟨i.val - (1 + B0.numInner), _⟩).child1 < B1.numInner + B1.numSinks at hlt
        dsimp only [liftR]; split_ifs <;> omega

private def inL {n : Nat} (B0 B1 : LinearBP n) (v : Nat) : Prop :=
  (1 ≤ v ∧ v < 1 + B0.numInner) ∨
  (1 + B0.numInner + B1.numInner ≤ v ∧ v < 1 + B0.numInner + B1.numInner + B0.numSinks)

private def inR {n : Nat} (B0 B1 : LinearBP n) (v : Nat) : Prop :=
  (1 + B0.numInner ≤ v ∧ v < 1 + B0.numInner + B1.numInner) ∨
  (1 + B0.numInner + B1.numInner + B0.numSinks ≤ v ∧
    v < 1 + B0.numInner + B1.numInner + B0.numSinks + B1.numSinks)

private theorem inL_not_inR {n : Nat} {B0 B1 : LinearBP n} {v : Nat}
    (hL : inL B0 B1 v) (hR : inR B0 B1 v) : False := by
  dsimp only [inL, inR] at hL hR; omega

private theorem inL_liftL {n : Nat} {B0 B1 : LinearBP n} {x : Nat} (hx : x < B0.size) :
    inL B0 B1 (liftL B0 B1 x) := by
  dsimp only [inL, liftL, LinearBP.size] at *; split_ifs <;> omega

private theorem inR_liftR {n : Nat} {B0 B1 : LinearBP n} {x : Nat} (hx : x < B1.size) :
    inR B0 B1 (liftR B0 B1 x) := by
  dsimp only [inR, liftR, LinearBP.size] at *; split_ifs <;> omega

private theorem liftL_inj {n : Nat} {B0 B1 : LinearBP n} {x y : Nat}
    (h : liftL B0 B1 x = liftL B0 B1 y) : x = y := by
  dsimp only [liftL] at h; split_ifs at h <;> omega

private theorem liftR_inj {n : Nat} {B0 B1 : LinearBP n} {x y : Nat}
    (h : liftR B0 B1 x = liftR B0 B1 y) : x = y := by
  dsimp only [liftR] at h; split_ifs at h <;> omega

private theorem liftL_lt_size {n : Nat} (B0 B1 : LinearBP n) {x : Nat} (hx : x < B0.size) :
    liftL B0 B1 x < 1 + B0.numInner + B1.numInner + (B0.numSinks + B1.numSinks) := by
  dsimp only [liftL, LinearBP.size] at *; split_ifs <;> omega

private theorem liftR_lt_size {n : Nat} (B0 B1 : LinearBP n) {x : Nat} (hx : x < B1.size) :
    liftR B0 B1 x < 1 + B0.numInner + B1.numInner + (B0.numSinks + B1.numSinks) := by
  dsimp only [liftR, LinearBP.size] at *; split_ifs <;> omega

private theorem branchBP_node_0 {n : Nat} (q : Assignment n) (B0 B1 : LinearBP n) :
    (branchBP q B0 B1).nodes ⟨0, by dsimp only [branchBP]; omega⟩ =
      { query := q, child0 := liftL B0 B1 0, child1 := liftR B0 B1 0 } := by
  dsimp only [branchBP]; simp

private theorem branchBP_child_0_false {n : Nat} (q : Assignment n) (B0 B1 : LinearBP n)
    (h0 : 0 < (branchBP q B0 B1).numInner) :
    (branchBP q B0 B1).child ⟨0, h0⟩ false = liftL B0 B1 0 := by
  have h0_eq : (⟨0, h0⟩ : Fin (branchBP q B0 B1).numInner) =
      ⟨0, by dsimp only [branchBP]; omega⟩ := rfl
  rw [h0_eq]; dsimp only [LinearBP.child]; rw [branchBP_node_0]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem branchBP_child_0_true {n : Nat} (q : Assignment n) (B0 B1 : LinearBP n)
    (h0 : 0 < (branchBP q B0 B1).numInner) :
    (branchBP q B0 B1).child ⟨0, h0⟩ true = liftR B0 B1 0 := by
  have h0_eq : (⟨0, h0⟩ : Fin (branchBP q B0 B1).numInner) =
      ⟨0, by dsimp only [branchBP]; omega⟩ := rfl
  rw [h0_eq]; dsimp only [LinearBP.child]; rw [branchBP_node_0]
  simp only [↓reduceIte]

private theorem branchBP_node_L {n : Nat} (q : Assignment n) (B0 B1 : LinearBP n)
    {x : Nat} (hx : x < B0.numInner) :
    (branchBP q B0 B1).nodes ⟨1 + x, by dsimp only [branchBP]; omega⟩ =
      { query := (B0.nodes ⟨x, hx⟩).query
        child0 := liftL B0 B1 (B0.nodes ⟨x, hx⟩).child0
        child1 := liftL B0 B1 (B0.nodes ⟨x, hx⟩).child1 } := by
  dsimp only [branchBP]
  have h0 : ¬ (1 + x = 0) := by omega
  have hL : 1 + x < 1 + B0.numInner := by omega
  simp only [h0, hL, ↓reduceDIte]
  have hsub : (⟨1 + x - 1, by omega⟩ : Fin B0.numInner) = ⟨x, hx⟩ := by ext; simp
  rw [hsub]

private theorem branchBP_node_R {n : Nat} (q : Assignment n) (B0 B1 : LinearBP n)
    {x : Nat} (hx : x < B1.numInner) :
    (branchBP q B0 B1).nodes ⟨1 + B0.numInner + x, by dsimp only [branchBP]; omega⟩ =
      { query := (B1.nodes ⟨x, hx⟩).query
        child0 := liftR B0 B1 (B1.nodes ⟨x, hx⟩).child0
        child1 := liftR B0 B1 (B1.nodes ⟨x, hx⟩).child1 } := by
  dsimp only [branchBP]
  have h0 : ¬ (1 + B0.numInner + x = 0) := by omega
  have hL : ¬ (1 + B0.numInner + x < 1 + B0.numInner) := by omega
  simp only [h0, hL, ↓reduceDIte]
  have hsub : (⟨1 + B0.numInner + x - (1 + B0.numInner), by omega⟩ : Fin B1.numInner) =
      ⟨x, hx⟩ := by ext; dsimp only; omega
  rw [hsub]

private theorem branchBP_child_L {n : Nat} (q : Assignment n) (B0 B1 : LinearBP n)
    {x : Nat} (hx : x < B0.numInner) (br : Bool) :
    (branchBP q B0 B1).child ⟨1 + x, by dsimp only [branchBP]; omega⟩ br =
      liftL B0 B1 (B0.child ⟨x, hx⟩ br) := by
  cases br <;> simp [LinearBP.child, branchBP_node_L q B0 B1 hx]

private theorem branchBP_child_R {n : Nat} (q : Assignment n) (B0 B1 : LinearBP n)
    {x : Nat} (hx : x < B1.numInner) (br : Bool) :
    (branchBP q B0 B1).child ⟨1 + B0.numInner + x, by dsimp only [branchBP]; omega⟩ br =
      liftR B0 B1 (B1.child ⟨x, hx⟩ br) := by
  cases br <;> simp [LinearBP.child, branchBP_node_R q B0 B1 hx]

private theorem bpPath_cons_of_ne {n : Nat} {P : LinearBP n} {v : Nat}
    (p : BPPath P 0 v) (hne : 0 ≠ v) :
    ∃ (w : Nat) (h0 : 0 < P.numInner) (b : Bool) (hc : P.child ⟨0, h0⟩ b = w)
      (rest : BPPath P w v), p = .cons h0 b hc rest := by
  cases p with
  | nil _ => exact False.elim (hne rfl)
  | cons h0 b hc rest => exact ⟨_, h0, b, hc, rest, rfl⟩

private theorem path_stays_inL {n : Nat} {q : Assignment n} {B0 B1 : LinearBP n}
    {u v : Nat} (p : BPPath (branchBP q B0 B1) u v) (hu : inL B0 B1 u) : inL B0 B1 v := by
  induction p with
  | nil _ _ => exact hu
  | @cons u' w' _ hu' br hc rest ih =>
      have hu_lt : u' < 1 + B0.numInner + B1.numInner := hu'
      have hx_in : u' - 1 < B0.numInner := by dsimp only [inL] at hu; omega
      have hu_val : u' = 1 + (u' - 1) := by dsimp only [inL] at hu; omega
      have hu_eq : (⟨u', hu'⟩ : Fin (branchBP q B0 B1).numInner) =
          ⟨1 + (u' - 1), by dsimp only [branchBP]; omega⟩ := Fin.ext hu_val
      rw [hu_eq, branchBP_child_L q B0 B1 hx_in] at hc
      have hwL : inL B0 B1 w' := hc ▸ inL_liftL (B0.child_lt ⟨u' - 1, hx_in⟩ br)
      exact ih hwL

private theorem path_stays_inR {n : Nat} {q : Assignment n} {B0 B1 : LinearBP n}
    {u v : Nat} (p : BPPath (branchBP q B0 B1) u v) (hu : inR B0 B1 u) : inR B0 B1 v := by
  induction p with
  | nil _ _ => exact hu
  | @cons u' w' _ hu' br hc rest ih =>
      have hu_lt : u' < 1 + B0.numInner + B1.numInner := hu'
      have hx_in : u' - (1 + B0.numInner) < B1.numInner := by dsimp only [inR] at hu; omega
      have hu_val : u' = 1 + B0.numInner + (u' - (1 + B0.numInner)) := by
        dsimp only [inR] at hu; omega
      have hu_eq : (⟨u', hu'⟩ : Fin (branchBP q B0 B1).numInner) =
          ⟨1 + B0.numInner + (u' - (1 + B0.numInner)), by dsimp only [branchBP]; omega⟩ :=
        Fin.ext hu_val
      rw [hu_eq, branchBP_child_R q B0 B1 hx_in] at hc
      have hwR : inR B0 B1 w' := hc ▸ inR_liftR (B1.child_lt ⟨u' - (1 + B0.numInner), hx_in⟩ br)
      exact ih hwR

private theorem canReach_inL_implies_inL {n : Nat} {q : Assignment n} {B0 B1 : LinearBP n}
    {u v : Nat} (hr : CanReach (branchBP q B0 B1) u v) (hu : inL B0 B1 u) : inL B0 B1 v :=
  let ⟨p⟩ := hr; path_stays_inL p hu

private theorem canReach_inR_implies_inR {n : Nat} {q : Assignment n} {B0 B1 : LinearBP n}
    {u v : Nat} (hr : CanReach (branchBP q B0 B1) u v) (hu : inR B0 B1 u) : inR B0 B1 v :=
  let ⟨p⟩ := hr; path_stays_inR p hu

private theorem path_pullback_L {n : Nat} {q : Assignment n} {B0 B1 : LinearBP n}
    {u v : Nat} (p : BPPath (branchBP q B0 B1) u v) :
    ∀ {x0 x1 : Nat}, x0 < B0.size → x1 < B0.size →
      u = liftL B0 B1 x0 → v = liftL B0 B1 x1 →
      ∃ p0 : BPPath B0 x0 x1, p0.queries = p.queries ∧ ∀ a, p0.accepts a = p.accepts a := by
  induction p with
  | nil w _ =>
      intro x0 x1 hx0 hx1 hu hv
      have heq : x0 = x1 := liftL_inj (hu.symm.trans hv)
      subst heq
      exact ⟨.nil x0 hx0, rfl, fun _ => rfl⟩
  | @cons u' w' v' hu' br hc rest ih =>
      intro x0 x1 hx0 hx1 hu hv
      have hu_lt : u' < 1 + B0.numInner + B1.numInner := hu'
      have hx0_in : x0 < B0.numInner := by
        dsimp only [liftL] at hu; split_ifs at hu with h <;> [exact h; omega]
      have hu_eq : (⟨u', hu'⟩ : Fin (branchBP q B0 B1).numInner) =
          ⟨1 + x0, by dsimp only [branchBP]; omega⟩ := by
        ext; dsimp only [liftL] at hu; simp only [hx0_in, ↓reduceIte] at hu; exact hu
      have hc' := hc; rw [hu_eq, branchBP_child_L q B0 B1 hx0_in] at hc'
      obtain ⟨p0_rest, hq, ha⟩ :=
        ih (B0.child_lt ⟨x0, hx0_in⟩ br) hx1 hc'.symm hv
      have hnode := branchBP_node_L q B0 B1 hx0_in
      have hq_eq : ((branchBP q B0 B1).nodes ⟨u', hu'⟩).query = (B0.nodes ⟨x0, hx0_in⟩).query := by
        rw [hu_eq, hnode]
      refine ⟨.cons hx0_in br rfl p0_rest, ?_, fun a => ?_⟩
      · simp only [BPPath.queries, hq, hq_eq]
      · simp only [BPPath.accepts, ha, hq_eq]

private theorem path_pullback_R {n : Nat} {q : Assignment n} {B0 B1 : LinearBP n}
    {u v : Nat} (p : BPPath (branchBP q B0 B1) u v) :
    ∀ {x0 x1 : Nat}, x0 < B1.size → x1 < B1.size →
      u = liftR B0 B1 x0 → v = liftR B0 B1 x1 →
      ∃ p1 : BPPath B1 x0 x1, p1.queries = p.queries ∧ ∀ a, p1.accepts a = p.accepts a := by
  induction p with
  | nil w _ =>
      intro x0 x1 hx0 hx1 hu hv
      have heq : x0 = x1 := liftR_inj (hu.symm.trans hv)
      subst heq
      exact ⟨.nil x0 hx0, rfl, fun _ => rfl⟩
  | @cons u' w' v' hu' br hc rest ih =>
      intro x0 x1 hx0 hx1 hu hv
      have hu_lt : u' < 1 + B0.numInner + B1.numInner := hu'
      have hx0_in : x0 < B1.numInner := by
        dsimp only [liftR] at hu; split_ifs at hu with h <;> [exact h; omega]
      have hu_eq : (⟨u', hu'⟩ : Fin (branchBP q B0 B1).numInner) =
          ⟨1 + B0.numInner + x0, by dsimp only [branchBP]; omega⟩ := by
        ext; dsimp only [liftR] at hu; simp only [hx0_in, ↓reduceIte] at hu; exact hu
      have hc' := hc; rw [hu_eq, branchBP_child_R q B0 B1 hx0_in] at hc'
      obtain ⟨p1_rest, hq, ha⟩ :=
        ih (B1.child_lt ⟨x0, hx0_in⟩ br) hx1 hc'.symm hv
      have hnode := branchBP_node_R q B0 B1 hx0_in
      have hq_eq : ((branchBP q B0 B1).nodes ⟨u', hu'⟩).query = (B1.nodes ⟨x0, hx0_in⟩).query := by
        rw [hu_eq, hnode]
      refine ⟨.cons hx0_in br rfl p1_rest, ?_, fun a => ?_⟩
      · simp only [BPPath.queries, hq, hq_eq]
      · simp only [BPPath.accepts, ha, hq_eq]

private theorem branchBP_preSubspace_L {n : Nat} (q : Assignment n) (B0 B1 : LinearBP n)
    {x0 : Nat} (hx0 : x0 < B0.numInner) :
    PreSubspace (branchBP q B0 B1) (liftL B0 B1 x0) ≤
      Submodule.span (ZMod 2) {vecZMod q} ⊔ PreSubspace B0 x0 := by
  let P := branchBP q B0 B1
  have hx0_sz : x0 < B0.size := Nat.lt_of_lt_of_le hx0 (Nat.le_add_right _ _)
  have hx0_inL : inL B0 B1 (liftL B0 B1 x0) := inL_liftL hx0_sz
  refine Submodule.span_le.mpr ?_
  rintro z ⟨u, b, ⟨p0u⟩, ⟨pu_x⟩, rfl⟩
  by_cases hu0 : u.val = 0
  · have hu_fin : u = ⟨0, by dsimp only [branchBP]; omega⟩ := Fin.ext hu0
    have hq_eq : (P.nodes u).query = q := by rw [hu_fin, branchBP_node_0]
    rw [hq_eq]
    exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
  · have hu_in : u.val < 1 + B0.numInner := by
      by_contra hge
      let ur := u.val - (1 + B0.numInner)
      have hur_lt : ur < B1.numInner := by
        have hlt := u.isLt; dsimp only [branchBP] at hlt; dsimp only [ur]; omega
      have hu_fin : u = ⟨1 + B0.numInner + ur, by dsimp only [branchBP]; omega⟩ :=
        Fin.ext (by dsimp only [ur]; omega)
      have hchR : P.child u b = liftR B0 B1 (B1.child ⟨ur, hur_lt⟩ b) := by
        rw [hu_fin]; exact branchBP_child_R q B0 B1 hur_lt b
      have hwR : inR B0 B1 (P.child u b) := hchR ▸ inR_liftR (B1.child_lt ⟨ur, hur_lt⟩ b)
      exact inL_not_inR hx0_inL (canReach_inR_implies_inR ⟨pu_x⟩ hwR)
    let u0 := u.val - 1
    have hu0_lt : u0 < B0.numInner := by dsimp only [u0]; omega
    have hu_lift : u.val = liftL B0 B1 u0 := by
      dsimp only [liftL, u0]; split_ifs <;> omega
    have huL : inL B0 B1 u.val := hu_lift ▸ inL_liftL (Nat.lt_of_lt_of_le hu0_lt (Nat.le_add_right _ _))
    obtain ⟨w, h0, br, hc0, rest, _⟩ := bpPath_cons_of_ne p0u (Ne.symm hu0)
    have hbr : br = false := by
      cases br
      · rfl
      · have hwR : inR B0 B1 w :=
          hc0 ▸ branchBP_child_0_true q B0 B1 h0 ▸ inR_liftR B1.nonempty
        exact False.elim (inL_not_inR huL (path_stays_inR rest hwR))
    subst hbr
    have hw_eq : w = liftL B0 B1 0 := hc0.symm.trans (branchBP_child_0_false q B0 B1 h0)
    obtain ⟨p0, _, _⟩ := path_pullback_L rest B0.nonempty
      (Nat.lt_of_lt_of_le hu0_lt (Nat.le_add_right _ _)) hw_eq hu_lift
    have hu_fin : u = ⟨1 + u0, by dsimp only [branchBP]; omega⟩ := Fin.ext (by dsimp only [u0]; omega)
    have hch : P.child u b = liftL B0 B1 (B0.child ⟨u0, hu0_lt⟩ b) := by
      rw [hu_fin]; exact branchBP_child_L q B0 B1 hu0_lt b
    obtain ⟨pu', _, _⟩ := path_pullback_L pu_x (B0.child_lt ⟨u0, hu0_lt⟩ b) hx0_sz hch rfl
    have hq_eq : (P.nodes u).query = (B0.nodes ⟨u0, hu0_lt⟩).query := by
      rw [hu_fin, branchBP_node_L]
    rw [hq_eq]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨u0, hu0_lt⟩, b, ⟨p0⟩, ⟨pu'⟩, rfl⟩)

private theorem branchBP_preSubspace_R {n : Nat} (q : Assignment n) (B0 B1 : LinearBP n)
    {x0 : Nat} (hx0 : x0 < B1.numInner) :
    PreSubspace (branchBP q B0 B1) (liftR B0 B1 x0) ≤
      Submodule.span (ZMod 2) {vecZMod q} ⊔ PreSubspace B1 x0 := by
  let P := branchBP q B0 B1
  have hx0_sz : x0 < B1.size := Nat.lt_of_lt_of_le hx0 (Nat.le_add_right _ _)
  have hx0_inR : inR B0 B1 (liftR B0 B1 x0) := inR_liftR hx0_sz
  refine Submodule.span_le.mpr ?_
  rintro z ⟨u, b, ⟨p0u⟩, ⟨pu_x⟩, rfl⟩
  by_cases hu0 : u.val = 0
  · have hu_fin : u = ⟨0, by dsimp only [branchBP]; omega⟩ := Fin.ext hu0
    have hq_eq : (P.nodes u).query = q := by rw [hu_fin, branchBP_node_0]
    rw [hq_eq]
    exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
  · have hu_ge : 1 + B0.numInner ≤ u.val := by
      by_contra hlt
      let ul := u.val - 1
      have hul_lt : ul < B0.numInner := by dsimp only [ul]; omega
      have hu_fin : u = ⟨1 + ul, by dsimp only [branchBP]; omega⟩ :=
        Fin.ext (by dsimp only [ul]; omega)
      have hchL : P.child u b = liftL B0 B1 (B0.child ⟨ul, hul_lt⟩ b) := by
        rw [hu_fin]; exact branchBP_child_L q B0 B1 hul_lt b
      have hwL : inL B0 B1 (P.child u b) := hchL ▸ inL_liftL (B0.child_lt ⟨ul, hul_lt⟩ b)
      exact inL_not_inR (canReach_inL_implies_inL ⟨pu_x⟩ hwL) hx0_inR
    let u0 := u.val - (1 + B0.numInner)
    have hu0_lt : u0 < B1.numInner := by
      have hlt := u.isLt; dsimp only [branchBP] at hlt; dsimp only [u0]; omega
    have hu_lift : u.val = liftR B0 B1 u0 := by
      dsimp only [liftR, u0]; split_ifs <;> omega
    have huR : inR B0 B1 u.val := hu_lift ▸ inR_liftR (Nat.lt_of_lt_of_le hu0_lt (Nat.le_add_right _ _))
    obtain ⟨w, h0, br, hc0, rest, _⟩ := bpPath_cons_of_ne p0u (Ne.symm hu0)
    have hbr : br = true := by
      cases br
      · have hwL : inL B0 B1 w :=
          hc0 ▸ branchBP_child_0_false q B0 B1 h0 ▸ inL_liftL B0.nonempty
        exact False.elim (inL_not_inR (path_stays_inL rest hwL) huR)
      · rfl
    subst hbr
    have hw_eq : w = liftR B0 B1 0 := hc0.symm.trans (branchBP_child_0_true q B0 B1 h0)
    obtain ⟨p0, _, _⟩ := path_pullback_R rest B1.nonempty
      (Nat.lt_of_lt_of_le hu0_lt (Nat.le_add_right _ _)) hw_eq hu_lift
    have hu_fin : u = ⟨1 + B0.numInner + u0, by dsimp only [branchBP]; omega⟩ :=
      Fin.ext (by dsimp only [u0]; omega)
    have hch : P.child u b = liftR B0 B1 (B1.child ⟨u0, hu0_lt⟩ b) := by
      rw [hu_fin]; exact branchBP_child_R q B0 B1 hu0_lt b
    obtain ⟨pu', _, _⟩ := path_pullback_R pu_x (B1.child_lt ⟨u0, hu0_lt⟩ b) hx0_sz hch rfl
    have hq_eq : (P.nodes u).query = (B1.nodes ⟨u0, hu0_lt⟩).query := by
      rw [hu_fin, branchBP_node_R]
    rw [hq_eq]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨u0, hu0_lt⟩, b, ⟨p0⟩, ⟨pu'⟩, rfl⟩)

private theorem lit_eval_eq_of_mem_span {n : Nat} {Q_lits : List (LinLit n)}
    {x₀ x : Assignment n} (hx₀ : ∀ l ∈ Q_lits, l.eval x₀ = true)
    (hx : ∀ l ∈ Q_lits, l.eval x = true) (l : LinLit n)
    (hmem : vecZMod l.vec ∈ Submodule.span (ZMod 2) { w | ∃ q ∈ Q_lits, w = vecZMod q.vec }) :
    l.eval x = l.eval x₀ := by
  have horth : vecZMod (vecXor x x₀) ∈
      orthComp (Submodule.span (ZMod 2) { w | ∃ q ∈ Q_lits, w = vecZMod q.vec }) := by
    rw [mem_orthComp]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
        rcases hy with ⟨q, hq, rfl⟩
        have hq1 := (linLit_eval_iff_f2Dot q x).mp (hx q hq)
        have hq0 := (linLit_eval_iff_f2Dot q x₀).mp (hx₀ q hq)
        have hfxor : f2Dot q.vec (vecXor x x₀) = false := by
          rw [f2Dot_xor_right, hq1, hq0, Bool.xor_self]
        rw [dotProduct_comm]
        exact (f2Dot_eq_false_iff_dot q.vec (vecXor x x₀)).mp hfxor
    | zero => simp
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [dotProduct_smul, smul_eq_mul, ha, mul_zero]
  have hdot : f2Dot l.vec (vecXor x x₀) = false := orth_f2Dot_eq_false horth hmem
  rw [f2Dot_xor_right] at hdot
  have hfeq : f2Dot l.vec x = f2Dot l.vec x₀ := by
    cases h1 : f2Dot l.vec x <;> cases h2 : f2Dot l.vec x₀ <;> simp_all
  rw [Bool.eq_iff_iff, linLit_eval_iff_f2Dot, linLit_eval_iff_f2Dot, hfeq]

private theorem clause_eval_false_of_resolveL {n : Nat} {l : LinLit n} {C₁ C : LinClause n}
    (hs1 : ∀ e ∈ C₁, e = l ∨ e ∈ C) {x : Assignment n}
    (hl : l.eval x = false) (hC : C.eval x = false) : C₁.eval x = false := by
  rw [linClause_eval_eq_false_iff] at hC ⊢
  intro e he
  rcases hs1 e he with rfl | heC
  · exact hl
  · exact hC e heC

private theorem clause_eval_false_of_resolveR {n : Nat} {l : LinLit n} {C₂ C : LinClause n}
    (hs2 : ∀ e ∈ C₂, e = l.neg ∨ e ∈ C) {x : Assignment n}
    (hl : l.eval x = true) (hC : C.eval x = false) : C₂.eval x = false := by
  rw [linClause_eval_eq_false_iff] at hC ⊢
  intro e he
  rcases hs2 e he with rfl | heC
  · rw [LinLit.eval_neg, hl]; rfl
  · exact hC e heC

private structure CompiledSubBP {n : Nat} (cnf : CNF n) (Q_lits : List (LinLit n)) where
  bp : LinearBP n
  sinkClause : Fin bp.numSinks → Clause n
  mem_cnf : ∀ s : Fin bp.numSinks, sinkClause s ∈ cnf
  weaklyRO_beyond : ∀ v : Fin bp.numInner, CanReach bp 0 v.val →
    vecZMod (bp.nodes v).query ∉
      Submodule.span (ZMod 2) { w | ∃ q ∈ Q_lits, w = vecZMod q.vec } ⊔ PreSubspace bp v.val
  falsifies : ∀ (s : Nat) (hs : s < bp.numSinks)
    (p : BPPath bp 0 (bp.numInner + s)) (x : Assignment n),
    (∀ q ∈ Q_lits, q.eval x = true) → p.accepts x = true → (sinkClause ⟨s, hs⟩).eval x = false

private noncomputable def compileTreeSub {n : Nat} {cnf : CNF n} :
    {C : LinClause n} → (t : TreeResXorTree cnf C) →
    (Q_lits : List (LinLit n)) → (x₀ : Assignment n) →
    (hx₀ : ∀ q ∈ Q_lits, q.eval x₀ = true) →
    (hC : ∀ x : Assignment n, (∀ q ∈ Q_lits, q.eval x = true) → C.eval x = false) →
    { r : CompiledSubBP cnf Q_lits // r.bp.size ≤ t.size }
  | _, .axiomClause C_raw hmem, _, _, _, hC =>
      ⟨{ bp := leafBP n
         sinkClause := fun _ => C_raw
         mem_cnf := fun _ => hmem
         weaklyRO_beyond := fun i => Fin.elim0 i
         falsifies := fun _ _ _ x hQx _ => by
           have hf := hC x hQx
           rwa [eval_clauseToLinClause] at hf }, le_rfl⟩
  | _, .taut _ S ht, _, x₀, hx₀, hC => by
      exfalso
      have hf := hC x₀ hx₀
      rw [isLinTautCert_sound ht x₀] at hf
      cases hf
  | _, @TreeResXorTree.weaken _ _ C₀ C W hw t₀, Q_lits, x₀, hx₀, hC => by
      have hC₀ : ∀ x : Assignment n, (∀ q ∈ Q_lits, q.eval x = true) → C₀.eval x = false := by
        intro x hQx
        by_contra hne
        have hpos : C₀.eval x = true := by cases h : C₀.eval x <;> simp_all
        have hct := isLinWeakenCert_sound hw hpos
        rw [hC x hQx] at hct
        cases hct
      obtain ⟨res, hsz⟩ := compileTreeSub t₀ Q_lits x₀ hx₀ hC₀
      exact ⟨res, le_trans hsz (by simp [TreeResXorTree.size])⟩
  | _, @TreeResXorTree.resolve _ _ l C₁ C₂ C _ _ hs1 hs2 t₁ t₂, Q_lits, x₀, hx₀, hC => by
      classical
      let Q : LinearSubspace n :=
        Submodule.span (ZMod 2) { w | ∃ q ∈ Q_lits, w = vecZMod q.vec }
      by_cases hmem : vecZMod l.vec ∈ Q
      · cases hl₀ : l.eval x₀
        · have hC₁ : ∀ x, (∀ q ∈ Q_lits, q.eval x = true) → C₁.eval x = false := fun x hQx => by
            have hlx : l.eval x = false := (lit_eval_eq_of_mem_span hx₀ hQx l hmem).trans hl₀
            exact clause_eval_false_of_resolveL hs1 hlx (hC x hQx)
          obtain ⟨res, hsz⟩ := compileTreeSub t₁ Q_lits x₀ hx₀ hC₁
          exact ⟨res, le_trans hsz (by simp [TreeResXorTree.size]; omega)⟩
        · have hC₂ : ∀ x, (∀ q ∈ Q_lits, q.eval x = true) → C₂.eval x = false := fun x hQx => by
            have hlx : l.eval x = true := (lit_eval_eq_of_mem_span hx₀ hQx l hmem).trans hl₀
            exact clause_eval_false_of_resolveR hs2 hlx (hC x hQx)
          obtain ⟨res, hsz⟩ := compileTreeSub t₂ Q_lits x₀ hx₀ hC₂
          exact ⟨res, le_trans hsz (by simp [TreeResXorTree.size]; omega)⟩
      · have hnot : vecZMod l.vec ∉ Q := hmem
        let δ := (exists_orthComp_dot_one hnot).choose
        have hδ := (exists_orthComp_dot_one hnot).choose_spec
        let x₁ := vecXor x₀ δ
        have hx₁ : ∀ q ∈ Q_lits, q.eval x₁ = true := fun q hq => by
          have hq_mem : vecZMod q.vec ∈ Q := Submodule.subset_span ⟨q, hq, rfl⟩
          have hf0 := orth_f2Dot_eq_false hδ.1 hq_mem
          rw [linLit_eval_iff_f2Dot, f2Dot_xor_right, hf0, Bool.xor_false]
          exact (linLit_eval_iff_f2Dot q x₀).mp (hx₀ q hq)
        have hfx₁ : f2Dot l.vec x₁ = !(f2Dot l.vec x₀) := by
          dsimp only [x₁]; rw [f2Dot_xor_right, hδ.2]; cases f2Dot l.vec x₀ <;> rfl
        let xF := if f2Dot l.vec x₀ then x₁ else x₀
        let xT := if f2Dot l.vec x₀ then x₀ else x₁
        have hxF_dot : f2Dot l.vec xF = false := by
          dsimp only [xF]; cases hf : f2Dot l.vec x₀ <;> simp [hf, hfx₁]
        have hxT_dot : f2Dot l.vec xT = true := by
          dsimp only [xT]; cases hf : f2Dot l.vec x₀ <;> simp [hf, hfx₁]
        have hxF_Q : ∀ q ∈ (⟨l.vec, false⟩ :: Q_lits), q.eval xF = true := fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hmem'
          · exact (linLit_eval_iff_f2Dot _ _).mpr hxF_dot
          · dsimp only [xF]; split_ifs <;> [exact hx₁ q hmem'; exact hx₀ q hmem']
        have hxT_Q : ∀ q ∈ (⟨l.vec, true⟩ :: Q_lits), q.eval xT = true := fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hmem'
          · exact (linLit_eval_iff_f2Dot _ _).mpr hxT_dot
          · dsimp only [xT]; split_ifs <;> [exact hx₀ q hmem'; exact hx₁ q hmem']
        have hQ_cons : ∀ b : Bool,
            Submodule.span (ZMod 2) { w | ∃ q ∈ (⟨l.vec, b⟩ :: Q_lits), w = vecZMod q.vec } =
              Q ⊔ Submodule.span (ZMod 2) {vecZMod l.vec} := fun b => by
          have hset : { w | ∃ q ∈ (⟨l.vec, b⟩ :: Q_lits), w = vecZMod q.vec } =
              { w | ∃ q ∈ Q_lits, w = vecZMod q.vec } ∪ {vecZMod l.vec} := by
            ext w; simp [List.mem_cons, or_comm, eq_comm]
          rw [hset, Submodule.span_union]
        have hsplit_L : (l.rhs = true →
              ∃ (resL : CompiledSubBP cnf (⟨l.vec, false⟩ :: Q_lits)), resL.bp.size ≤ t₁.size) ∧
            (l.rhs = false →
              ∃ (resL : CompiledSubBP cnf (⟨l.vec, false⟩ :: Q_lits)), resL.bp.size ≤ t₂.size) := by
          constructor
          · intro hrhs
            have hC_L : ∀ x, (∀ q ∈ (⟨l.vec, false⟩ :: Q_lits), q.eval x = true) →
                C₁.eval x = false := fun x hQx => by
              have hdot := (linLit_eval_iff_f2Dot _ _).mp (hQx _ List.mem_cons_self)
              have hlx : l.eval x = false := by
                cases h : l.eval x
                · rfl
                · rw [linLit_eval_iff_f2Dot, hdot, hrhs] at h; cases h
              exact clause_eval_false_of_resolveL hs1 hlx
                (hC x fun q hq => hQx q (List.mem_cons_of_mem _ hq))
            let sub := compileTreeSub t₁ (⟨l.vec, false⟩ :: Q_lits) xF hxF_Q hC_L
            exact ⟨sub.1, sub.2⟩
          · intro hrhs
            have hC_L : ∀ x, (∀ q ∈ (⟨l.vec, false⟩ :: Q_lits), q.eval x = true) →
                C₂.eval x = false := fun x hQx => by
              have hdot := (linLit_eval_iff_f2Dot _ _).mp (hQx _ List.mem_cons_self)
              have hlx : l.eval x = true := (linLit_eval_iff_f2Dot l x).mpr (hdot.trans hrhs.symm)
              exact clause_eval_false_of_resolveR hs2 hlx
                (hC x fun q hq => hQx q (List.mem_cons_of_mem _ hq))
            let sub := compileTreeSub t₂ (⟨l.vec, false⟩ :: Q_lits) xF hxF_Q hC_L
            exact ⟨sub.1, sub.2⟩
        have hsplit_R : (l.rhs = true →
              ∃ (resR : CompiledSubBP cnf (⟨l.vec, true⟩ :: Q_lits)), resR.bp.size ≤ t₂.size) ∧
            (l.rhs = false →
              ∃ (resR : CompiledSubBP cnf (⟨l.vec, true⟩ :: Q_lits)), resR.bp.size ≤ t₁.size) := by
          constructor
          · intro hrhs
            have hC_R : ∀ x, (∀ q ∈ (⟨l.vec, true⟩ :: Q_lits), q.eval x = true) →
                C₂.eval x = false := fun x hQx => by
              have hdot := (linLit_eval_iff_f2Dot _ _).mp (hQx _ List.mem_cons_self)
              have hlx : l.eval x = true := (linLit_eval_iff_f2Dot l x).mpr (hdot.trans hrhs.symm)
              exact clause_eval_false_of_resolveR hs2 hlx
                (hC x fun q hq => hQx q (List.mem_cons_of_mem _ hq))
            let sub := compileTreeSub t₂ (⟨l.vec, true⟩ :: Q_lits) xT hxT_Q hC_R
            exact ⟨sub.1, sub.2⟩
          · intro hrhs
            have hC_R : ∀ x, (∀ q ∈ (⟨l.vec, true⟩ :: Q_lits), q.eval x = true) →
                C₁.eval x = false := fun x hQx => by
              have hdot := (linLit_eval_iff_f2Dot _ _).mp (hQx _ List.mem_cons_self)
              have hlx : l.eval x = false := by
                cases h : l.eval x
                · rfl
                · rw [linLit_eval_iff_f2Dot, hdot, hrhs] at h; cases h
              exact clause_eval_false_of_resolveL hs1 hlx
                (hC x fun q hq => hQx q (List.mem_cons_of_mem _ hq))
            let sub := compileTreeSub t₁ (⟨l.vec, true⟩ :: Q_lits) xT hxT_Q hC_R
            exact ⟨sub.1, sub.2⟩
        let resL : CompiledSubBP cnf (⟨l.vec, false⟩ :: Q_lits) :=
          if hrhs : l.rhs = true then (hsplit_L.1 hrhs).choose
          else (hsplit_L.2 (Bool.eq_false_iff.mpr hrhs)).choose
        let resR : CompiledSubBP cnf (⟨l.vec, true⟩ :: Q_lits) :=
          if hrhs : l.rhs = true then (hsplit_R.1 hrhs).choose
          else (hsplit_R.2 (Bool.eq_false_iff.mpr hrhs)).choose
        have hszLR : 1 + resL.bp.size + resR.bp.size ≤ t₁.size + t₂.size + 1 := by
          dsimp only [resL, resR]
          split_ifs with hrhs
          · have h1 := (hsplit_L.1 hrhs).choose_spec
            have h2 := (hsplit_R.1 hrhs).choose_spec
            omega
          · have h1 := (hsplit_L.2 (Bool.eq_false_iff.mpr hrhs)).choose_spec
            have h2 := (hsplit_R.2 (Bool.eq_false_iff.mpr hrhs)).choose_spec
            omega
        let bp' := branchBP l.vec resL.bp resR.bp
        refine ⟨{
          bp := bp'
          sinkClause := fun s =>
            if hs : s.val < resL.bp.numSinks then resL.sinkClause ⟨s.val, hs⟩
            else resR.sinkClause ⟨s.val - resL.bp.numSinks, by
              have hs_lt := s.isLt; dsimp only [bp', branchBP] at hs_lt; omega⟩
          mem_cnf := fun s => by
            split_ifs with hs
            · exact resL.mem_cnf _
            · exact resR.mem_cnf _
          weaklyRO_beyond := fun v hv => by
            by_cases hv0 : v.val = 0
            · have hv_fin : v = ⟨0, by dsimp only [bp', branchBP]; omega⟩ := Fin.ext hv0
              have hq_eq : (bp'.nodes v).query = l.vec := by
                rw [hv_fin]; exact congrArg LinearBPNode.query (branchBP_node_0 l.vec resL.bp resR.bp)
              rw [hq_eq, hv0, preSubspace_root, sup_bot_eq]
              exact hnot
            · by_cases hvL : v.val < 1 + resL.bp.numInner
              · let v0 := v.val - 1
                have hv0_lt : v0 < resL.bp.numInner := by dsimp only [v0]; omega
                have hv_lift : v.val = liftL resL.bp resR.bp v0 := by
                  dsimp only [liftL, v0]; split_ifs <;> omega
                have hv_fin : v = ⟨1 + v0, by dsimp only [bp', branchBP]; omega⟩ :=
                  Fin.ext (by dsimp only [v0]; omega)
                obtain ⟨p0v⟩ := hv
                obtain ⟨w, h0, br, hc0, rest, _⟩ := bpPath_cons_of_ne p0v (Ne.symm hv0)
                have hbr : br = false := by
                  cases br
                  · rfl
                  · have hwR : inR resL.bp resR.bp w :=
                      hc0 ▸ branchBP_child_0_true l.vec resL.bp resR.bp h0 ▸
                        inR_liftR resR.bp.nonempty
                    exact False.elim (inL_not_inR
                      (hv_lift ▸ inL_liftL (Nat.lt_of_lt_of_le hv0_lt (Nat.le_add_right _ _)))
                      (path_stays_inR rest hwR))
                subst hbr
                have hw_eq : w = liftL resL.bp resR.bp 0 :=
                  hc0.symm.trans (branchBP_child_0_false l.vec resL.bp resR.bp h0)
                obtain ⟨pv0, _, _⟩ := path_pullback_L rest resL.bp.nonempty
                  (Nat.lt_of_lt_of_le hv0_lt (Nat.le_add_right _ _)) hw_eq hv_lift
                have hno := resL.weaklyRO_beyond ⟨v0, hv0_lt⟩ ⟨pv0⟩
                rw [hQ_cons false] at hno
                have hpre : PreSubspace bp' v.val ≤
                    Submodule.span (ZMod 2) {vecZMod l.vec} ⊔ PreSubspace resL.bp v0 := by
                  rw [hv_lift]; exact branchBP_preSubspace_L l.vec resL.bp resR.bp hv0_lt
                have hq_eq : (bp'.nodes v).query = (resL.bp.nodes ⟨v0, hv0_lt⟩).query := by
                  rw [hv_fin, branchBP_node_L]
                rw [hq_eq]
                intro hmem_bad
                apply hno
                have hsub : Q ⊔ PreSubspace bp' v.val ≤
                    Q ⊔ Submodule.span (ZMod 2) {vecZMod l.vec} ⊔ PreSubspace resL.bp v0 := by
                  rw [sup_assoc]
                  exact sup_le_sup_left hpre Q
                exact hsub hmem_bad
              · let v0 := v.val - (1 + resL.bp.numInner)
                have hv0_lt : v0 < resR.bp.numInner := by
                  have hlt := v.isLt; dsimp only [bp', branchBP] at hlt; dsimp only [v0]; omega
                have hv_lift : v.val = liftR resL.bp resR.bp v0 := by
                  dsimp only [liftR, v0]; split_ifs <;> omega
                have hv_fin : v = ⟨1 + resL.bp.numInner + v0, by dsimp only [bp', branchBP]; omega⟩ :=
                  Fin.ext (by dsimp only [v0]; omega)
                obtain ⟨p0v⟩ := hv
                obtain ⟨w, h0, br, hc0, rest, _⟩ := bpPath_cons_of_ne p0v (Ne.symm hv0)
                have hbr : br = true := by
                  cases br
                  · have hwL : inL resL.bp resR.bp w :=
                      hc0 ▸ branchBP_child_0_false l.vec resL.bp resR.bp h0 ▸
                        inL_liftL resL.bp.nonempty
                    exact False.elim (inL_not_inR (path_stays_inL rest hwL)
                      (hv_lift ▸ inR_liftR (Nat.lt_of_lt_of_le hv0_lt (Nat.le_add_right _ _))))
                  · rfl
                subst hbr
                have hw_eq : w = liftR resL.bp resR.bp 0 :=
                  hc0.symm.trans (branchBP_child_0_true l.vec resL.bp resR.bp h0)
                obtain ⟨pv0, _, _⟩ := path_pullback_R rest resR.bp.nonempty
                  (Nat.lt_of_lt_of_le hv0_lt (Nat.le_add_right _ _)) hw_eq hv_lift
                have hno := resR.weaklyRO_beyond ⟨v0, hv0_lt⟩ ⟨pv0⟩
                rw [hQ_cons true] at hno
                have hpre : PreSubspace bp' v.val ≤
                    Submodule.span (ZMod 2) {vecZMod l.vec} ⊔ PreSubspace resR.bp v0 := by
                  rw [hv_lift]; exact branchBP_preSubspace_R l.vec resL.bp resR.bp hv0_lt
                have hq_eq : (bp'.nodes v).query = (resR.bp.nodes ⟨v0, hv0_lt⟩).query := by
                  rw [hv_fin, branchBP_node_R]
                rw [hq_eq]
                intro hmem_bad
                apply hno
                have hsub : Q ⊔ PreSubspace bp' v.val ≤
                    Q ⊔ Submodule.span (ZMod 2) {vecZMod l.vec} ⊔ PreSubspace resR.bp v0 := by
                  rw [sup_assoc]
                  exact sup_le_sup_left hpre Q
                exact hsub hmem_bad
          falsifies := fun s hs p x hQx hp => by
            have hs_br : s < resL.bp.numSinks + resR.bp.numSinks := hs
            have hne0 : 0 ≠ bp'.numInner + s := by dsimp only [bp', branchBP]; omega
            obtain ⟨w, h0, br, hc0, rest, rfl⟩ := bpPath_cons_of_ne p hne0
            have h0_eq : (⟨0, h0⟩ : Fin bp'.numInner) =
                ⟨0, by dsimp only [bp', branchBP]; omega⟩ := rfl
            have hq0 : (bp'.nodes ⟨0, h0⟩).query = l.vec := by
              rw [h0_eq]; exact congrArg LinearBPNode.query (branchBP_node_0 l.vec resL.bp resR.bp)
            dsimp only [BPPath.accepts] at hp
            rw [hq0] at hp
            obtain ⟨hbr_eq, hrest⟩ := Bool.and_eq_true_iff.mp hp
            have hfdot := of_decide_eq_true hbr_eq
            cases br
            · have hw_eq : w = liftL resL.bp resR.bp 0 :=
                hc0.symm.trans (branchBP_child_0_false l.vec resL.bp resR.bp h0)
              have hvL := path_stays_inL rest (hw_eq ▸ inL_liftL resL.bp.nonempty)
              have hsL : s < resL.bp.numSinks := by dsimp only [inL, bp', branchBP] at hvL; omega
              have hv_eq : bp'.numInner + s = liftL resL.bp resR.bp (resL.bp.numInner + s) := by
                dsimp only [liftL, bp', branchBP]
                simp only [show ¬ (resL.bp.numInner + s < resL.bp.numInner) by omega, ↓reduceIte]
                omega
              obtain ⟨pL, _, hpL⟩ := path_pullback_L rest resL.bp.nonempty
                (by dsimp only [LinearBP.size]; omega) hw_eq hv_eq
              have hQL : ∀ q ∈ (⟨l.vec, false⟩ :: Q_lits), q.eval x = true := fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hmem'
                · exact (linLit_eval_iff_f2Dot _ _).mpr hfdot
                · exact hQx q hmem'
              have hfal := resL.falsifies s hsL pL x hQL ((hpL x).trans hrest)
              simpa [hsL] using hfal
            · have hw_eq : w = liftR resL.bp resR.bp 0 :=
                hc0.symm.trans (branchBP_child_0_true l.vec resL.bp resR.bp h0)
              have hvR := path_stays_inR rest (hw_eq ▸ inR_liftR resR.bp.nonempty)
              have hs_ge : resL.bp.numSinks ≤ s := by dsimp only [inR, bp', branchBP] at hvR; omega
              let sR := s - resL.bp.numSinks
              have hsR : sR < resR.bp.numSinks := by dsimp only [sR]; omega
              have hv_eq : bp'.numInner + s = liftR resL.bp resR.bp (resR.bp.numInner + sR) := by
                dsimp only [liftR, bp', branchBP, sR]
                simp only [show ¬ (resR.bp.numInner + (s - resL.bp.numSinks) < resR.bp.numInner) by
                  omega, ↓reduceIte]
                omega
              obtain ⟨pR, _, hpR⟩ := path_pullback_R rest resR.bp.nonempty
                (by dsimp only [LinearBP.size]; omega) hw_eq hv_eq
              have hQR : ∀ q ∈ (⟨l.vec, true⟩ :: Q_lits), q.eval x = true := fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hmem'
                · exact (linLit_eval_iff_f2Dot _ _).mpr hfdot
                · exact hQx q hmem'
              have hfal := resR.falsifies sR hsR pR x hQR ((hpR x).trans hrest)
              have hs_not : ¬ s < resL.bp.numSinks := by omega
              simpa [hs_not, sR] using hfal },
          by dsimp only [bp', branchBP, LinearBP.size, TreeResXorTree.size] at hszLR ⊢; omega⟩
termination_by _ t => t.size
decreasing_by
  all_goals (simp [TreeResXorTree.size]; try omega)

/-- **Tree-like `Res(⊕)` to Regular `Res(⊕)` Compilation:**
Every tree-like parity-resolution refutation `π : TreeResXorProof cnf` compiles via weakly
read-once path pruning and `gpt22_thm20_part2_weaklyRO_to_regularResXor` into a regular
parity-resolution refutation `ρ : RegularResXorProof cnf` of size at most
`3 * (2 * n + 1) * π.size + 1`. -/
theorem treeResXor_to_regularResXor {n : Nat} {cnf : CNF n} (π : TreeResXorProof cnf) :
    ∃ ρ : RegularResXorProof cnf, ρ.size ≤ 3 * (2 * n + 1) * π.size + 1 := by
  obtain ⟨res, hsz⟩ := compileTreeSub π.tree [] (fun _ => false)
    (fun _ h => by cases h) (fun _ _ => rfl)
  let S : LinearBPSearchSolver cnf :=
    { bp := res.bp
      sinkClause := res.sinkClause
      mem_cnf := res.mem_cnf
      falsifies := fun s hs p x hp => res.falsifies s hs p x (fun _ h => by cases h) hp }
  have hw : IsWeaklyReadOnce S.bp := by
    intro v hv hmem
    have hno := res.weaklyRO_beyond v hv
    have hemp : { w : Fin n → ZMod 2 | ∃ q ∈ ([] : List (LinLit n)), w = vecZMod q.vec } = ∅ := by
      ext; simp
    rw [hemp, Submodule.span_empty, bot_sup_eq] at hno
    exact hno hmem
  obtain ⟨ρ, hρ⟩ := gpt22_thm20_part2_weaklyRO_to_regularResXor S hw
  change ρ.size ≤ 3 * (2 * n + 1) * res.bp.size + 1 at hρ
  have hmul := Nat.mul_le_mul_left (3 * (2 * n + 1)) hsz
  exact ⟨ρ, le_trans hρ (by change _ ≤ 3 * (2 * n + 1) * π.tree.size + 1; omega)⟩

/-- **Complete `Res(⊕)` Polynomial-Simulation Chain (`TreeRes(⊕) ≤_p RegularRes(⊕) ≤_p DAG-Res(⊕)`):**
`RegularRes(⊕)` polynomially simulates `TreeRes(⊕)`, and `DAG-Res(⊕)` polynomially simulates
`RegularRes(⊕)`. -/
theorem treeResXor_p_simulates_to_regular_and_dag :
    PSimulates regularResXorSystem treeResXorSystem ∧
    PSimulates dagResXorSystem regularResXorSystem := by
  constructor
  · refine ⟨7, 2, fun {n cnf} π => ?_⟩
    obtain ⟨ρ, hsz⟩ := treeResXor_to_regularResXor π
    refine ⟨ρ, ?_⟩
    show ρ.size ≤ 7 * (π.size + cnfSize cnf + n + 2) ^ 2
    let M := π.size + cnfSize cnf + n + 2
    have hM1 : 1 ≤ M := by omega
    have hsz_M : π.size ≤ M := by omega
    have hn_M : 2 * n + 1 ≤ 2 * M := by omega
    have hmul : (2 * n + 1) * π.size ≤ 2 * M * M := Nat.mul_le_mul hn_M hsz_M
    rw [Nat.mul_assoc] at hmul
    have h3 : 3 * ((2 * n + 1) * π.size) ≤ 6 * (M * M) := by
      have h3' := Nat.mul_le_mul_left 3 hmul
      rw [← Nat.mul_assoc] at h3'
      omega
    have h1 : 1 ≤ M * M := Nat.mul_pos hM1 hM1
    have hpow : M ^ 2 = M * M := Nat.pow_two M
    change ρ.size ≤ 7 * M ^ 2
    rw [hpow]
    rw [Nat.mul_assoc] at hsz
    omega
  · refine ⟨1, 1, fun {n cnf} ρ => ?_⟩
    refine ⟨ρ.proof, ?_⟩
    show ρ.proof.size ≤ 1 * (ρ.size + cnfSize cnf + n + 2) ^ 1
    rw [Nat.pow_one, Nat.one_mul]
    change ρ.proof.size ≤ ρ.proof.size + cnfSize cnf + n + 2
    omega

/-- **Complete Parity-Resolution Hierarchy (`TreeRes(⊕) ≤_p RegularRes(⊕) ≤_p DAG-Res(⊕)` &
`TreeRes(⊕) ⊊_p DAG-Res(⊕)`):** Joins `treeResXor_p_simulates_to_regular_and_dag` with
`TreeResXorAndAtlas.treeResXor_strictly_p_dominated_by_dagResXor`. -/
theorem regularResXor_and_treeResXor_chain :
    PSimulates regularResXorSystem treeResXorSystem ∧
    PSimulates dagResXorSystem regularResXorSystem ∧
    PSimulates dagResXorSystem treeResXorSystem ∧
    ¬ PSimulates treeResXorSystem dagResXorSystem ∧
    ¬ PSimulates treeResXorSystem dagResSystem :=
  let hSim := treeResXor_p_simulates_to_regular_and_dag
  let hXor := PNP.TreeResXorAndAtlas.treeResXor_strictly_p_dominated_by_dagResXor
  ⟨hSim.1, hSim.2, hXor.1, hXor.2.1, hXor.2.2.1⟩

/-! ## Section 2: Peano-Free Gryaznov–Pudlák–Talebanfard & Barriers Atlas -/

section PeanoFreeAtlas

open PNP.OrderingPrincipleSeparation (gtCNF gtFormula)
open PNP.RegularVsDAGResolution (ajpuGtCNF ajpuGtFormula)
open PNP.PigeonholeTreeResolution (TreeResProof)
open PNP.TreeCPCommunicationCore (treeCPSystem)
open PNP.BoundedDepthFregeAndInterpolation (cuttingPlanesSystem)
open PNP.TreeCPDensityCore (tri)
open PNP.TreeResXorAndAtlas (pebMaj3CNF)
open PNP.FregeTreeAndLogDepth (treeFregeCNFSystem dagFregeCNFSystem)
open PNP.OracleComplexityClasses (InPA InNPA)
open PNP.CircuitClosureOracle (bstar)
open PNP.SelfReduciblePSPACE (bstarQBF)
open PNP.OracleTapeMachine (evalCode)
open PNP.NaturalProofsBarrier
  (TruthTableProperty UsefulAgainstBitSize uniformHits LargeDensity
    ConstructiveProperty PRFEnsemble PRFSecure isFirstHardProp)
open PNP.AlgebrizationBarrier
  (IsPrimeModulus AlgQueryTree mleExt pairOracle disjPred PolyTower boolVec
    boolToZMod andBool orBool algExtOracle algFixOracle sepOracle sumcheckVerify
    honestSumcheckProver boolSupportCount allFieldPoints arithQBFRound arithFormula)
open PNP.PichVTC0AndVNC1Unprovability
  (witnessedCircuitLBMatrix v0_vtc0_vnc1_unconditional_witnessing_contrast)
open PNP.SecondOrderBoundedArith
  (V0CalcProof VTC0Proof VNC1Proof V1Proof circuitEncLen phpSigmaB0Form)
open PNP.ParisWilkieAC0FregeIndependence
  (singleLen isParityPrefixForm)
open PNP.SATCertificate (encodeFormula satWord InNP)
open PNP.OptimalProofSystems (unSatWord)

/-- **Master Peano-Free Gryaznov–Pudlák–Talebanfard & Proof/Circuit Barrier Atlas
(`gpt22_directional_affine_extractors_and_peano_free_atlas`):**
Unifies all five core achievements of Gryaznov–Pudlák–Talebanfard (2022) and the Peano-free
proof/circuit complexity barrier landscape:
1. **Explicit Directional Affine Extractors (`Prop 6`, `Lemma 13–14`, `Theorem 15`)** including
   the repaired `quadTraceFn` Fourier sign counterexample;
2. **Worst-Case Strongly Read-Once Linear BP Lower Bounds & PDT Simulation (`Lemma 4`, `Lemma 9`,
   `Theorem 11`)** giving `2^{n - d} - 1` size lower bounds;
3. **Fullness & Downstream-Orthogonal Repairs + Average-Case Lower Bounds (`Lemma 16`,
   `sharedSinkCE`, `ce11`, `s0_and2_counterexample`, `Theorem 17`, `Corollary 19`)** establishing
   `2^{\Omega(n)}` average-case hardness of `cubicTraceDAE`;
4. **Regular `Res(⊕)` ↔ Weakly Read-Once Linear BPs, `TreeRes(⊕) ≤_p RegularRes(⊕) ≤_p
   DAG-Res(⊕)`, and the Five-Regime Tree-vs-DAG Phase-Transition Atlas (`Theorem 20` &
   `TreeResXorAndAtlas`)**;
5. **Peano-Free Barriers:** Baker–Gill–Solovay relativization, Razborov–Rudich natural proofs,
   Aaronson–Wigderson algebrization, and Krajíček–Pich `V⁰` / `VTC⁰` / `VNC¹` unprovability
   barriers. -/
theorem gpt22_directional_affine_extractors_and_peano_free_atlas :
    -- (1) Finite-field trace duality, bent/quadratic sign repair, and cubic trace DAE:
    ((∀ (k : Nat) (hk : 1 ≤ k) (α : Assignment k),
        ∃! μ : GF2 k, ∀ x : Assignment k, f2Dot α x = traceBool k (μ * vecToGF2 k hk x)) ∧
      (∀ (k : Nat) (hk : 1 ≤ k) {a₀ a₃ : GF2 k}, a₀ ≠ 0 → traceBool k a₃ = true →
        unnormHat ℚ (boolSign ℚ (quadTraceFn k hk a₀ 0 0 a₃)) (vecZero (2 * k)) =
          -(2 ^ k : ℚ) ∧ (-(2 ^ k : ℚ) ≠ (2 ^ k : ℚ))) ∧
      (∀ (k : Nat) (hk : 1 ≤ k) (c : Nat) {a₀ : GF2 k}, a₀ ≠ 0 → ∀ a₁ a₂ a₃ : GF2 k,
        IsAffineExtractor (2 * k) (k + c) ((2 ^ c : ℚ)⁻¹) (quadTraceFn k hk a₀ a₁ a₂ a₃)) ∧
      (∀ (k : Nat) (hk : 1 ≤ k) (c : Nat),
        IsDirectionalAffineExtractor (3 * k) (2 * k + c) ((2 ^ c : ℚ)⁻¹) (cubicTraceDAE k hk)) ∧
      (∀ (k : Nat) (hk : 1 ≤ k),
        IsDirectionalAffineDisperser (3 * k) (2 * k + 1) (cubicTraceDAE k hk))) ∧
    -- (2) Parity-DT embedding & worst-case 2^{n - d} - 1 strongly RO linear BP lower bound:
    ((∀ {n : Nat} (T : PNP.XORCommFourierSparsityCore.ParityDT n Bool),
        ∃ P : LinearBP n, P.ComputesFn T.eval ∧ IsStronglyReadOnce P ∧
          P.numInner ≤ T.leaves - 1 ∧ P.size ≤ 2 * T.leaves - 1) ∧
      (∀ {n d : Nat} {f : Assignment n → Bool} {P : LinearBP n},
        P.ComputesFn f → IsStronglyReadOnce P → IsDAffineMixed n d f →
        2 ^ (n - d) - 1 ≤ P.numInner ∧ 2 ^ (n - d) - 1 ≤ P.size)) ∧
    -- (3) Repaired Lemma 16, counterexamples, & 2^{\Omega(n)} average-case linear BP lower bound:
    ((¬ IsFullBP sharedSinkCE ∧ IsFullBP (mkFullBP sharedSinkCE) ∧
        IsDownstreamOrthogonal (mkFullBP sharedSinkCE)) ∧
      (IsStronglyReadOnce ce11 ∧
        (∀ Q_ms : LinearSubspace 7, Q_ms ≤ PreSubspace ce11 8 →
          PreSubspace ce11 8 ≤
            PreSubspace ce11 6 ⊔ Submodule.span (ZMod 2)
              {vecZMod (ce11.nodes ⟨6, by decide⟩).query} ⊔ Q_ms →
          ¬ (PreSubspace ce11 2 ⊓ (PostSubspace ce11 2 ⊔ Q_ms) = ⊥ ∧
             PreSubspace ce11 3 ⊓ (PostSubspace ce11 3 ⊔ Q_ms) = ⊥)) ∧
        (let P' := mkFullBP ce11
         P'.ComputesFn ce11.eval ∧ IsFullBP P' ∧ IsDownstreamOrthogonal P')) ∧
      (∀ {n : Nat} {P : LinearBP n}, IsWeaklyReadOnce P ∨ IsStronglyReadOnce P →
        let P' := mkFullBP P
        P'.ComputesFn P.eval ∧ IsFullBP P' ∧
        P'.size ≤ (2 * n + 1) * P.size ∧ (1 ≤ n → P'.size ≤ 3 * n * P.size) ∧
        (∀ A : Finset Nat, IsAntichain P' A →
          A.card ≤ max 1 (2 * P.numInner) ∧ A.card ≤ 2 * P.size) ∧
        (IsWeaklyReadOnce P → IsWeaklyReadOnce P') ∧
        (IsStronglyReadOnce P → IsDownstreamOrthogonal P')) ∧
      (let f2 : Assignment 2 → Bool := fun x => x ⟨0, by decide⟩ && x ⟨1, by decide⟩
       let P2 : LinearBP 2 :=
         { numInner := 0, numSinks := 1, nonempty := by decide
           nodes := fun i => Fin.elim0 i, sinkLabel := fun _ => false
           child0_gt := fun i => Fin.elim0 i, child0_lt := fun i => Fin.elim0 i
           child1_gt := fun i => Fin.elim0 i, child1_lt := fun i => Fin.elim0 i }
       IsDirectionalAffineExtractor 2 2 0 f2 ∧ IsStronglyReadOnce P2 ∧
       (2 * P2.numInner : ℚ) ≤ 0 * (2 ^ (2 - 2) : ℚ) ∧
       fnDist f2 P2.eval = 1 / 4 ∧ fnDist f2 P2.eval < (1 : ℚ) / 2) ∧
      (∀ {n d : Nat} {ε : ℚ} {f : Assignment n → Bool} {P : LinearBP n},
        d ≤ n → IsDirectionalAffineExtractor n d ε f → IsStronglyReadOnce P →
        (max 1 (2 * P.numInner) : ℚ) ≤ ε * (2 ^ (n - d) : ℚ) →
        (max 0 (1 - 2 * fnDist f P.eval) ^ 2 ≤ 2 * ε) ∧
        ((1 - Real.sqrt (2 * (ε : ℝ))) / 2 ≤ (fnDist f P.eval : ℝ))) ∧
      (∀ (k : Nat) (hk : 1 ≤ k) (c : Nat), c ≤ k → ∀ {P : LinearBP (3 * k)},
        IsStronglyReadOnce P →
        (max 1 (2 * P.numInner) : ℚ) ≤ (2 ^ c : ℚ)⁻¹ * (2 ^ (k - c) : ℚ) →
        (max 0 (1 - 2 * fnDist (cubicTraceDAE k hk) P.eval) ^ 2 ≤ 2 * (2 ^ c : ℚ)⁻¹) ∧
        ((1 - Real.sqrt (2 * ((2 ^ c : ℚ)⁻¹ : ℝ))) / 2 ≤
          (fnDist (cubicTraceDAE k hk) P.eval : ℝ)))) ∧
    -- (4) Regular Res(⊕) ↔ Weakly RO Linear BPs & Full Tree-vs-DAG Proof-Complexity Hierarchy:
    ((∀ {n : Nat} {cnf : CNF n} (δ : DAGResXorProof cnf),
        ∃ S : LinearBPSearchSolver cnf, S.size ≤ δ.size ∧
          (IsRegularDAGResXor δ → IsWeaklyReadOnce S.bp)) ∧
      (∀ {n : Nat} {cnf : CNF n} (S : LinearBPSearchSolver cnf),
        IsWeaklyReadOnce S.bp →
        ∃ π : RegularResXorProof cnf, π.size ≤ 3 * (2 * n + 1) * S.size + 1) ∧
      (PSimulates regularResXorSystem treeResXorSystem ∧
        PSimulates dagResXorSystem regularResXorSystem ∧
        PSimulates dagResXorSystem treeResXorSystem ∧
        ¬ PSimulates treeResXorSystem dagResXorSystem ∧
        ¬ PSimulates treeResXorSystem dagResSystem) ∧
      (∀ (h : Nat) (hh : 2 ≤ h),
        (∃ δ : DAGResXorProof (pebMaj3CNF h (by omega)), δ.size ≤ 234 * tri h + 20) ∧
        (∀ τ : TreeResXorProof (pebMaj3CNF h (by omega)),
          2 ^ (h - 2) ≤ τ.leaves ∧ 2 ^ (h - 2) ≤ τ.size)) ∧
      ((PSimulates cuttingPlanesSystem treeCPSystem ∧
          ¬ PSimulates treeCPSystem cuttingPlanesSystem) ∧
        (¬ PSimulates treeCPSystem dagResSystem ∧
          ¬ PSimulates dagResSystem treeCPSystem) ∧
        (PSimulates dagFregeCNFSystem treeFregeCNFSystem ∧
          PSimulates treeFregeCNFSystem dagFregeCNFSystem))) ∧
    -- (5) Peano-free Relativization, Natural Proofs, Algebrization, & VTC⁰/VNC¹ Barriers:
    (((∀ L : List Bool → Bool, InNPA bstar L → InPA bstar L) ∧
        (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
          ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
        (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
          (∀ L : List Bool → Bool, InNPA A L → InPA A L) →
          ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
            evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
            (b = true ↔ PNP.OracleCircuit.Sat A x))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
          PRFSecure F invDenom → ∀ P : TruthTableProperty,
            ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
        (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          UsefulAgainstBitSize (isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : List Bool) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {p : Nat}, IsPrimeModulus p → ∀ {n : Nat} (A : (Fin n → Bool) → Bool),
          (∀ r, sumcheckVerify p 1 (mleExt p A) ((boolSupportCount n A : Nat) : ZMod p)
            (honestSumcheckProver p (mleExt p A)) r = true) ∧
          (∀ claim P, claim ≠ ((boolSupportCount n A : Nat) : ZMod p) →
            ((allFieldPoints p n).filter fun r =>
              sumcheckVerify p 1 (mleExt p A) claim P r).length ≤ n * p ^ (n - 1))) ∧
        (∀ (p : Nat) (qs : List Bool) (f : Formula qs.length),
          arithQBFRound p qs (arithFormula p f).eval = boolToZMod p (PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
        (∀ L : List Bool → Bool,
          InNPA (algExtOracle algFixOracle) L → InPA (algExtOracle algFixOracle) L) ∧
        (InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
          ¬ InPA (algExtOracle sepOracle) (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
        (InNPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
          ¬ InPA sepOracle (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle))) ∧
        (∀ {p n d : Nat}, 1 ≤ p → ∀ (T : AlgQueryTree (n + 1) p), T.depth ≤ d →
          (∀ X Y, T.eval (mleExt p (pairOracle X Y)) = disjPred X Y) →
          2 ^ (2 ^ n) ≤ p ^ (2 * d)) ∧
        (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PolyTower p n),
          ((∀ b, P.eval (boolVec p b) = boolToZMod p (andBool b)) ∨
           (∀ b, P.eval (boolVec p b) = boolToZMod p (orBool b))) → n ≤ P.totalDeg)) ∧
      ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
        (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
        Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
        Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
        IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
      (∀ lenTerm fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
        IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]))) := by
  have h1 : ∀ k (hk : 1 ≤ k) α,
      ∃! μ : GF2 k, ∀ x : Assignment k, f2Dot α x = traceBool k (μ * vecToGF2 k hk x) :=
    prop6_linear_forms_via_trace
  have h3a := sharedSinkCE_not_full_and_repaired
  have h4 := regularResXor_and_treeResXor_chain
  have hXor := PNP.TreeResXorAndAtlas.treeResXor_strictly_p_dominated_by_dagResXor
  have hAtlas := PNP.TreeResXorAndAtlas.master_tree_vs_dag_phase_transition_atlas
  have h3Bar := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hAlg := PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  have hPich := v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨⟨h1, quadTraceFn_zero_coeff_sign_witness,
      gpt22_lemma14_quad_trace_extractor,
      gpt22_thm15_cubic_trace_dae, gpt22_thm15_cubic_trace_disperser⟩,
    ⟨gpt22_lemma4_pdt_to_strongly_ro_bp, gpt22_thm11_strongly_ro_worst_case_lb⟩,
    ⟨h3a, ⟨ce11_isStronglyReadOnce, gpt22_lemma16_strongly_ro_refutation,
        ce11_repaired_downstream_orthogonal⟩,
      gpt22_lemma16_repaired_full_bp,
      s0_and2_counterexample,
      gpt22_thm17_strongly_ro_average_case_lb,
      gpt22_cor19_cubic_trace_average_case_lb⟩,
    ⟨gpt22_thm20_part1_resXor_to_linearBP,
      gpt22_thm20_part2_weaklyRO_to_regularResXor,
      h4, hXor.2.2.2, hAtlas.2.2.1, hAtlas.2.2.2.1, hAtlas.2.2.2.2.2.1⟩,
    ⟨h3Bar.1, h3Bar.2.1,
      ⟨h3Bar.2.2.1, h3Bar.2.2.2.1, h3Bar.2.2.2.2.1, h3Bar.2.2.2.2.2,
        hAlg.2.1.2, hAlg.2.2.1, hAlg.2.2.2⟩,
      hPich.1, hPich.2.1⟩⟩

end PeanoFreeAtlas

/-! ## Section 3: Strictly Isolated Peano Grand Capstone -/

section PeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Master Grand Capstone (`gpt22_and_four_barriers_grand_capstone`, Peano-Isolated):**
Conjoins the complete Peano-free Gryaznov–Pudlák–Talebanfard (2022) and proof-complexity barrier
atlas (`gpt22_directional_affine_extractors_and_peano_free_atlas`) with the repository's unified
four-barrier and escape-route synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`),
strictly isolating `[Entailment.Consistent Peano]` to this single final grand-capstone theorem. -/
theorem gpt22_and_four_barriers_grand_capstone [Entailment.Consistent Peano] :
    ((∀ (k : Nat) (hk : 1 ≤ k) (c : Nat),
        IsDirectionalAffineExtractor (3 * k) (2 * k + c) ((2 ^ c : ℚ)⁻¹) (cubicTraceDAE k hk)) ∧
      (∀ (k : Nat) (hk : 1 ≤ k) (c : Nat), c ≤ k → ∀ {P : LinearBP (3 * k)},
        IsStronglyReadOnce P →
        (max 1 (2 * P.numInner) : ℚ) ≤ (2 ^ c : ℚ)⁻¹ * (2 ^ (k - c) : ℚ) →
        (max 0 (1 - 2 * fnDist (cubicTraceDAE k hk) P.eval) ^ 2 ≤ 2 * (2 ^ c : ℚ)⁻¹) ∧
        ((1 - Real.sqrt (2 * ((2 ^ c : ℚ)⁻¹ : ℝ))) / 2 ≤
          (fnDist (cubicTraceDAE k hk) P.eval : ℝ))) ∧
      (PSimulates regularResXorSystem treeResXorSystem ∧
        PSimulates dagResXorSystem regularResXorSystem ∧
        PSimulates dagResXorSystem treeResXorSystem ∧
        ¬ PSimulates treeResXorSystem dagResXorSystem ∧
        ¬ PSimulates treeResXorSystem dagResSystem)) ∧
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : List Bool,
          PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : List Bool) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : List Bool) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
        (∀ {M : Nat} (f : Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) :=
  let hAtlas := gpt22_directional_affine_extractors_and_peano_free_atlas
  let hFour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hAtlas.1.2.2.2.1, hAtlas.2.2.1.2.2.2.2.2, hAtlas.2.2.2.1.2.2.1⟩, hFour⟩

end PeanoCapstone

end PNP.LinearBPAndDirectionalAffineExtractorsAtlas
