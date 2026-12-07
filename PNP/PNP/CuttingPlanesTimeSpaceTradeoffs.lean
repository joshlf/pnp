/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RealCommunicationAndDAGProtocolCore
import PNP.DRNVRealCommRoundLifting
import PNP.GalesiPudlakThapenCPSpace
import PNP.PebblingDAGAndBWCore
import PNP.PebblingSubstitutionTimeSpace
import PNP.AlgebraicProofSpaceTradeoffAtlas
import PNP.TreeCPDensityCore
import PNP.TreeCPVsDAGCP

/-!
# Unconditional Cutting Planes Size–Space Trade-Offs (dRNV 2016)

This module proves unconditional simultaneous size–space trade-offs for blackboard Cutting Planes
(`CPSpaceProof`) following de Rezende, Nordström, and Vinyals (*FOCS 2016*, pp. 295–304; expanded
ECCC TR21-006), and contrasts them directly against Resolution and algebraic proof systems (`PCR_F`,
`NS_F`):

1. **General Index-Lifted Pebbling Formulas (`pebDAGIndCNF`):**
   - Composes any fan-in-2 pebbling DAG `G : PebDAG` (including `pyrPebDAG`, `treePebDAG`, and
     `csTradeoffDAG`) with the `m`-ary indexing gadget `Ind_m`.
   - Proves unsatisfiability (`pebDAGIndCNF_unsat`), universal constant `≤ 5` line-space Cutting
     Planes refutability (`pebDAGIndCNF_const_space_ub`), falsified-clause projection to the base
     pebbling search relation `pebDAGSearchRel G` (`projectDAGIndVertex_spec`), and the general
     query-to-CP-space-time lifting lower bound (`pebDAGIndCNF_cpSpace_dt_lb`).
2. **Short Polynomial-Size & Constant-Space Cutting Planes Upper Bounds on `pebIndCNF`:**
   - Combines `TreeCPDensityCore.pebIndCNF_dagRes_poly`, `pebIndCNF_cp_poly`, and
     `cpProof_to_cpSpaceProof` to exhibit polynomial-size `DAGResProof`, `CPProof`, and
     `CPSpaceProof` refutations (`cp_pebInd_poly_size_ub`), alongside `GalesiPudlakThapenCPSpace`'s
     constant `≤ 5` line-space `CPSpaceProof` refutation (`cp_pebInd_const_space_ub`).
3. **Unconditional Cutting Planes Simultaneous Size–Space Trade-Offs
   (`drnv_cp_size_space_tradeoff`, `drnv_cp_superpoly_tradeoff`):**
   - Combines `cpSpace_to_realComm_game` (`RealCommunicationAndDAGProtocolCore`) with
     `pebIndCNF_roundRealProto_lb` (`DRNVRealCommRoundLifting`) on `pebIndCNF h ((256 * tri h)^5)`
     to prove `(h - 1) * Nat.log 2 (256 * tri h) ≤ 2 * (cpLineSpace π * Nat.clog 2 π.steps.length)`
     and `(h - 1) * Nat.log 2 ((256 * tri h)^5) ≤ 12 * (cpLineSpace π * Nat.clog 2 π.steps.length)`.
   - Derives the exponential bounded-space lower bound
     `2 ^ (((h - 1) * Nat.log 2 (256 * tri h)) / (2 * s) - 1) ≤ π.steps.length` whenever
     `cpLineSpace π ≤ s` (`1 ≤ s`), and the unconditional super-polynomial trade-off
     `drnv_cp_superpoly_tradeoff`: even at linear-in-`h` space `cpLineSpace π ≤ h / (200 * (k + 1))`,
     every `CPSpaceProof` requires strictly more than `c * (cnfSize F + 2 * tri h * m + 2) ^ k`
     steps, even though polynomial-length and `≤ 5` line-space proofs both exist separately.
4. **Cross-System Space–Size Contrast (`cp_vs_res_and_pcr_space_tradeoff_contrast`):**
   - Directly contrasts Cutting Planes (`O(1)` universal space yet `s · log L ≥ Ω(h · log h)`
     trade-off) against Resolution (`PebblingSubstitutionTimeSpace`) and `PCR_F` / `NS_F`
     (`AlgebraicProofSpaceTradeoffAtlas`).

## References

- Susanna F. de Rezende, Jakob Nordström, and Marc Vinyals (2016), *How limited interaction
  hinders real communication (and what it means for proof and circuit complexity)*, 57th IEEE
  FOCS, pp. 295–304, `doi:10.1109/FOCS.2016.40` (expanded ECCC TR21-006).
- Nicola Galesi, Pavel Pudlák, and Neil Thapen (2017), *The space complexity of cutting planes
  refutations*, Theory of Computing 13(19):1–27.
- Chris Beck, Jakob Nordström, and Bangsheng Tang (2013), *Some trade-off results for polynomial
  calculus*, 45th ACM STOC, pp. 813–822.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CuttingPlanesTimeSpaceTradeoffs

open PNP
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BussFregePHP (cnfSize)
open PNP.DAGResolutionWidthSize (DAGResProof dagRes_sound)
open PNP.BoundedDepthFregeAndInterpolation (CPProof)
open PNP.BlackboardProofSpaceCore (CPSpaceProof cpLineSpace cpSpace_sound)
open PNP.GalesiPudlakThapenCPSpace (cp_constant_five_line_space_completeness)
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP (indEncA indEncB indCombXY pebIndCNF_realProtocol_depth_lb)
open PNP.GGKSResolutionLifting (indAssign)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtSolvesRel liftedRel)
open PNP.RealCommunicationAndDAGProtocolCore (RealCommProto RoundRealProto
  cpProof_to_cpSpaceProof cpSpaceProof_length_pos cpLineSpace_pos cpSpace_to_realComm_game)
open PNP.DRNVRealCommRoundLifting (realComm_query_to_comm_lifting drnv_realComm_lifting_lb
  pebIndCNF_realCommProto_depth_lb pebIndCNF_roundRealProto_lb)
open PNP.AlgebraicProofSpaceTradeoffAtlas (xor_pebbling_projection_degree_space_pillar
  unconditional_pcr_ns_size_space_tradeoff_pillar)

/-! ## Section 1: General Index-Lifted Pebbling Formulas (`pebDAGIndCNF`) -/

/-- Source clause for vertex `v` and pointer `a` in `pebDAGIndCNF G m`:
`¬x_{v,a} ∨ y_{v,a}` (enforcing `z_v = true`). -/
def pebDAGSourceClause (G : PebDAG) (m : Nat) (v : Fin G.numVerts) (a : Fin m) :
    Clause (2 * G.numVerts * m) :=
  [⟨indXVar G.numVerts m v a, false⟩, ⟨indYVar G.numVerts m v a, true⟩]

/-- Sink clause for pointer `a` in `pebDAGIndCNF G m`:
`¬x_{sink,a} ∨ ¬y_{sink,a}` (enforcing `z_{sink} = false`). -/
def pebDAGSinkClause (G : PebDAG) (m : Nat) (a : Fin m) :
    Clause (2 * G.numVerts * m) :=
  [⟨indXVar G.numVerts m G.sink a, false⟩, ⟨indYVar G.numVerts m G.sink a, false⟩]

/-- Propagation clause for an internal vertex `v` with predecessors `(u, w)` and pointers `(a, b, e)`
in `pebDAGIndCNF G m`: `(x_{u,a} ∧ x_{w,b} ∧ x_{v,e} ∧ y_{u,a} ∧ y_{w,b}) → y_{v,e}`. -/
def pebDAGPropClause (G : PebDAG) (m : Nat) (u w v : Fin G.numVerts) (a b e : Fin m) :
    Clause (2 * G.numVerts * m) :=
  [⟨indXVar G.numVerts m u a, false⟩, ⟨indYVar G.numVerts m u a, false⟩,
   ⟨indXVar G.numVerts m w b, false⟩, ⟨indYVar G.numVerts m w b, false⟩,
   ⟨indXVar G.numVerts m v e, false⟩, ⟨indYVar G.numVerts m v e, true⟩]

/-- General index-lifted pebbling CNF `pebDAGIndCNF G m` over `2 * G.numVerts * m` variables,
instantiating `Peb_G ∘ Ind_m` for any fan-in-2 pebbling DAG `G : PebDAG` (including pyramids,
complete binary trees, and Cook–Sethi trade-off DAGs `csTradeoffDAG`). -/
def pebDAGIndCNF (G : PebDAG) (m : Nat) : CNF (2 * G.numVerts * m) :=
  ((List.finRange G.numVerts).map (indPtrClause G.numVerts m)) ++
  ((List.finRange m).map (pebDAGSinkClause G m)) ++
  ((List.finRange G.numVerts).flatMap fun v =>
    match G.parents v with
    | none => (List.finRange m).map (pebDAGSourceClause G m v)
    | some (u, w) =>
        (List.finRange m).flatMap fun a =>
          (List.finRange m).flatMap fun b =>
            (List.finRange m).map fun e => pebDAGPropClause G m u w v a b e)

/-- Base vertex-pebbling search relation `pebDAGSearchRel G`: vertex `v` witnesses a falsified
pebbling constraint of `G` under `z : Assignment G.numVerts`. -/
def pebDAGSearchRel (G : PebDAG) (z : Assignment G.numVerts) (v : Fin G.numVerts) : Prop :=
  (G.parents v = none ∧ z v = false) ∨
  (v = G.sink ∧ z v = true) ∨
  (∃ u w : Fin G.numVerts, G.parents v = some (u, w) ∧ z u = true ∧ z w = true ∧ z v = false)

/-- Unsatisfiability of `pebDAGIndCNF G m` for every `G : PebDAG` and `1 ≤ m`. -/
theorem pebDAGIndCNF_unsat (G : PebDAG) (m : Nat) (_hm : 1 ≤ m) :
    (pebDAGIndCNF G m).Unsatisfiable := by
  intro σ
  cases hsat : (pebDAGIndCNF G m).eval σ with
  | false => rfl
  | true =>
      exfalso
      have hall := (CNF.eval_eq_true_iff _ _).mp hsat
      have hptr : ∀ v : Fin G.numVerts, ∃ a : Fin m, σ (indXVar G.numVerts m v a) = true := by
        intro v
        have hmem : indPtrClause G.numVerts m v ∈ pebDAGIndCNF G m := by
          dsimp only [pebDAGIndCNF]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))
        obtain ⟨l, hl, hlt⟩ := List.any_eq_true.mp (hall _ hmem)
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
        exact ⟨a, by simpa [Lit.eval] using hlt⟩
      have htrue_all : ∀ (k : Nat) (v : Fin G.numVerts), v.val < k →
          ∀ a : Fin m, σ (indXVar G.numVerts m v a) = true →
            σ (indYVar G.numVerts m v a) = true := by
        intro k
        induction k with
        | zero => intro v hv; omega
        | succ k ih =>
            intro v hvk a hxa
            cases hp : G.parents v with
            | none =>
                have hmem : pebDAGSourceClause G m v a ∈ pebDAGIndCNF G m := by
                  dsimp only [pebDAGIndCNF]
                  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩)
                  rw [hp]
                  exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
                have hce := hall _ hmem
                simp only [pebDAGSourceClause, Clause.eval, List.any_cons, List.any_nil,
                  Bool.or_false, Lit.eval, hxa] at hce
                simpa using hce
            | some uw =>
                rcases uw with ⟨u, w⟩
                have hac := G.acyclic v u w hp
                obtain ⟨au, hau⟩ := hptr u
                obtain ⟨aw, haw⟩ := hptr w
                have hyu := ih u (by omega) au hau
                have hyw := ih w (by omega) aw haw
                have hmem : pebDAGPropClause G m u w v au aw a ∈ pebDAGIndCNF G m := by
                  dsimp only [pebDAGIndCNF]
                  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩)
                  rw [hp]
                  exact List.mem_flatMap.mpr ⟨au, List.mem_finRange au,
                    List.mem_flatMap.mpr ⟨aw, List.mem_finRange aw,
                      List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩⟩
                have hce := hall _ hmem
                simp only [pebDAGPropClause, Clause.eval, List.any_cons, List.any_nil,
                  Bool.or_false, Lit.eval, hau, hyu, haw, hyw, hxa] at hce
                simpa using hce
      obtain ⟨asink, hasink⟩ := hptr G.sink
      have hysink := htrue_all G.numVerts G.sink G.sink.isLt asink hasink
      have hmem : pebDAGSinkClause G m asink ∈ pebDAGIndCNF G m := by
        dsimp only [pebDAGIndCNF]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨asink, List.mem_finRange asink, rfl⟩))
      have hce := hall _ hmem
      simp only [pebDAGSinkClause, Clause.eval, List.any_cons, List.any_nil,
        Bool.or_false, Lit.eval, hasink, hysink] at hce
      cases hce

/-- Every index-lifted pebbling formula `pebDAGIndCNF G m` (`1 ≤ m`) admits a constant `≤ 5`
line-space Cutting Planes blackboard refutation via `cp_constant_five_line_space_completeness`. -/
theorem pebDAGIndCNF_const_space_ub (G : PebDAG) (m : Nat) (hm : 1 ≤ m) :
    ∃ π : CPSpaceProof (pebDAGIndCNF G m), cpLineSpace π ≤ 5 := by
  let cw := cp_constant_five_line_space_completeness (pebDAGIndCNF_unsat G m hm)
  exact ⟨cw.1, cw.2⟩

/-- Decode a witnessing vertex `Fin G.numVerts` from any clause of `pebDAGIndCNF G m` by selecting
its first positive Bob literal (`l.var.val ≥ G.numVerts * m` and `l.sign = true`), defaulting to
`G.sink` when no positive Bob literal appears (the sink clause case). -/
def projectDAGIndVertex (G : PebDAG) (m : Nat) (hm : 1 ≤ m)
    (C : Clause (2 * G.numVerts * m)) : Fin G.numVerts :=
  let posBob := C.filterMap fun l =>
    if hu : G.numVerts * m ≤ l.var.val then
      if l.sign then
        let off := l.var.val - G.numVerts * m
        have hoff : off < G.numVerts * m := by
          have h2 : 2 * G.numVerts * m = G.numVerts * m + G.numVerts * m := by
            calc 2 * G.numVerts * m = (G.numVerts + G.numVerts) * m := by congr 1; omega
              _ = G.numVerts * m + G.numVerts * m := Nat.add_mul _ _ _
          have := l.var.isLt; omega
        some ⟨off / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr hoff⟩
      else none
    else none
  posBob.headD G.sink

private theorem indCombXY_xVar_dag {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin N) (a : Fin m) :
    indCombXY N m hm x y (indXVar N m v a) = decide (x v = a) := by
  have hlt : (indXVar N m v a).val < N * m := by
    dsimp only [indXVar]
    have h1 : v.val * m + a.val < (v.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right m v.isLt)
  have hA : indIsAlice N m (indXVar N m v a) = true := decide_eq_true hlt
  dsimp only [indCombXY]; rw [hA]; simp only [↓reduceIte, indEncA, hlt, ↓reduceDIte]
  have hdiv : (v.val * m + a.val) / m = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : (v.val * m + a.val) % m = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hvEq : (⟨(indXVar N m v a).val / m,
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩ : Fin N) = v := Fin.ext hdiv
  have haEq : (⟨(indXVar N m v a).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a := Fin.ext hmod
  rw [hvEq, haEq]

private theorem indCombXY_yVar_dag {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin N) (a : Fin m) :
    indCombXY N m hm x y (indYVar N m v a) = y v a := by
  have hge : N * m ≤ (indYVar N m v a).val := by dsimp only [indYVar]; omega
  have hA : indIsAlice N m (indYVar N m v a) = false := decide_eq_false (by omega)
  dsimp only [indCombXY]; rw [hA]; simp only [Bool.false_eq_true, ↓reduceIte, indEncB, hge, ↓reduceDIte]
  have hoff : (indYVar N m v a).val - N * m = v.val * m + a.val := by dsimp only [indYVar]; omega
  have hdiv : ((indYVar N m v a).val - N * m) / m = v.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : ((indYVar N m v a).val - N * m) % m = a.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hvEq : ∀ hlt', (⟨((indYVar N m v a).val - N * m) / m, hlt'⟩ : Fin N) = v :=
    fun _ => Fin.ext hdiv
  have haEq : ∀ hlt', (⟨((indYVar N m v a).val - N * m) % m, hlt'⟩ : Fin m) = a :=
    fun _ => Fin.ext hmod
  rw [hvEq, haEq]

private theorem indXVar_lt_mul {N m : Nat} (v : Fin N) (a : Fin m) :
    (indXVar N m v a).val < N * m := by
  dsimp only [indXVar]
  have h1 : v.val * m + a.val < (v.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right m v.isLt)

private theorem indYVar_div {N m : Nat} (hm : 1 ≤ m) (v : Fin N) (a : Fin m) :
    ((indYVar N m v a).val - N * m) / m = v.val := by
  have hoff : (indYVar N m v a).val - N * m = v.val * m + a.val := by dsimp only [indYVar]; omega
  rw [hoff, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]

/-- Exact vertex-projection lemma for `pebDAGIndCNF G m`: every clause `C ∈ pebDAGIndCNF G m`
falsified by `indCombXY G.numVerts m hm x y` decodes via `projectDAGIndVertex` to a vertex
satisfying `pebDAGSearchRel G (indAssign x y)`. -/
theorem projectDAGIndVertex_spec (G : PebDAG) {m : Nat} (hm : 1 ≤ m)
    (x : XDom G.numVerts m) (y : YDom G.numVerts m) (C : Clause (2 * G.numVerts * m))
    (hC : C ∈ pebDAGIndCNF G m) (hfalse : C.eval (indCombXY G.numVerts m hm x y) = false) :
    pebDAGSearchRel G (indAssign x y) (projectDAGIndVertex G m hm C) := by
  have hlitF : ∀ l ∈ C, l.eval (indCombXY G.numVerts m hm x y) = false := by
    intro l hl
    cases hev : l.eval (indCombXY G.numVerts m hm x y) with
    | false => rfl
    | true =>
        have ht : C.eval (indCombXY G.numVerts m hm x y) = true := List.any_eq_true.mpr ⟨l, hl, hev⟩
        rw [ht] at hfalse; cases hfalse
  have hpairF : ∀ (v : Fin G.numVerts) (a : Fin m) (s : Bool),
      ⟨indXVar G.numVerts m v a, false⟩ ∈ C →
      ⟨indYVar G.numVerts m v a, s⟩ ∈ C →
      indAssign x y v = !s := by
    intro v a s hxIn hyIn
    have hxf := hlitF _ hxIn
    have hyf := hlitF _ hyIn
    dsimp only [Lit.eval] at hxf hyf
    rw [indCombXY_xVar_dag] at hxf
    rw [indCombXY_yVar_dag] at hyf
    have hxEq : x v = a := by
      cases hdec : decide (x v = a) with
      | true => exact of_decide_eq_true hdec
      | false => rw [hdec] at hxf; cases hxf
    dsimp only [indAssign, PNP.GGKSResolutionLifting.indexGadget]
    rw [hxEq]
    cases hs : s <;> cases hyv : y v a <;> simp_all
  dsimp only [pebDAGIndCNF] at hC
  rcases List.mem_append.mp hC with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
      have hmem : ⟨indXVar G.numVerts m v (x v), true⟩ ∈ indPtrClause G.numVerts m v :=
        List.mem_map.mpr ⟨x v, List.mem_finRange _, rfl⟩
      have hlf := hlitF _ hmem
      dsimp only [Lit.eval] at hlf
      rw [indCombXY_xVar_dag] at hlf
      simp at hlf
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2
      have hnotX : ¬(G.numVerts * m ≤ (indXVar G.numVerts m G.sink a).val) :=
        Nat.not_le.mpr (indXVar_lt_mul G.sink a)
      have hgeY : G.numVerts * m ≤ (indYVar G.numVerts m G.sink a).val := by
        dsimp only [indYVar]; omega
      have hproj : projectDAGIndVertex G m hm (pebDAGSinkClause G m a) = G.sink := by
        simp [projectDAGIndVertex, pebDAGSinkClause, hnotX, hgeY]
      rw [hproj]
      have hz := hpairF G.sink a false List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
      exact Or.inr (Or.inl ⟨rfl, by simpa using hz⟩)
  · obtain ⟨v, _, hv3⟩ := List.mem_flatMap.mp h3
    cases hp : G.parents v with
    | none =>
        rw [hp] at hv3
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv3
        have hnotX : ¬(G.numVerts * m ≤ (indXVar G.numVerts m v a).val) :=
          Nat.not_le.mpr (indXVar_lt_mul v a)
        have hgeY : G.numVerts * m ≤ (indYVar G.numVerts m v a).val := by
          dsimp only [indYVar]; omega
        have hproj : projectDAGIndVertex G m hm (pebDAGSourceClause G m v a) = v := by
          simp only [projectDAGIndVertex, pebDAGSourceClause, List.filterMap_cons,
            List.filterMap_nil, hnotX, ↓reduceDIte, hgeY, ↓reduceIte, List.headD_cons]
          exact Fin.ext (indYVar_div hm v a)
        rw [hproj]
        have hz := hpairF v a true List.mem_cons_self
          (List.mem_cons_of_mem _ List.mem_cons_self)
        exact Or.inl ⟨hp, by simpa using hz⟩
    | some uw =>
        rcases uw with ⟨u, w⟩
        rw [hp] at hv3
        obtain ⟨a, _, ha3⟩ := List.mem_flatMap.mp hv3
        obtain ⟨b, _, hb3⟩ := List.mem_flatMap.mp ha3
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb3
        have hnotXu : ¬(G.numVerts * m ≤ (indXVar G.numVerts m u a).val) :=
          Nat.not_le.mpr (indXVar_lt_mul u a)
        have hnotXw : ¬(G.numVerts * m ≤ (indXVar G.numVerts m w b).val) :=
          Nat.not_le.mpr (indXVar_lt_mul w b)
        have hnotXv : ¬(G.numVerts * m ≤ (indXVar G.numVerts m v e).val) :=
          Nat.not_le.mpr (indXVar_lt_mul v e)
        have hgeYu : G.numVerts * m ≤ (indYVar G.numVerts m u a).val := by
          dsimp only [indYVar]; omega
        have hgeYw : G.numVerts * m ≤ (indYVar G.numVerts m w b).val := by
          dsimp only [indYVar]; omega
        have hgeYv : G.numVerts * m ≤ (indYVar G.numVerts m v e).val := by
          dsimp only [indYVar]; omega
        have hproj : projectDAGIndVertex G m hm (pebDAGPropClause G m u w v a b e) = v := by
          simp only [projectDAGIndVertex, pebDAGPropClause, List.filterMap_cons,
            List.filterMap_nil, hnotXu, hnotXw, hnotXv, hgeYu, hgeYw, hgeYv, ↓reduceDIte,
            Bool.false_eq_true, ↓reduceIte, List.headD_cons]
          exact Fin.ext (indYVar_div hm v e)
        rw [hproj]
        have hzu := hpairF u a false (by simp [pebDAGPropClause]) (by simp [pebDAGPropClause])
        have hzw := hpairF w b false (by simp [pebDAGPropClause]) (by simp [pebDAGPropClause])
        have hzv := hpairF v e true (by simp [pebDAGPropClause]) (by simp [pebDAGPropClause])
        exact Or.inr (Or.inr ⟨u, w, hp, by simpa using hzu, by simpa using hzw, by simpa using hzv⟩)

/-- **General Query-to-CP-Space–Time Lifting Theorem (`pebDAGIndCNF_cpSpace_dt_lb`):**
For ANY fan-in-2 pebbling DAG `G : PebDAG` (`M := 256 * G.numVerts`, `m := M ^ 5`), if every
deterministic decision tree solving `pebDAGSearchRel G` has depth at least `D`, then every
blackboard Cutting Planes refutation `π : CPSpaceProof (pebDAGIndCNF G m)` satisfies
`D * Nat.log 2 M ≤ 2 * (cpLineSpace π * Nat.clog 2 π.steps.length)` and
`D * Nat.log 2 m ≤ 12 * (cpLineSpace π * Nat.clog 2 π.steps.length)`. -/
theorem pebDAGIndCNF_cpSpace_dt_lb (G : PebDAG) (D : Nat)
    (hD : ∀ T : QueryDT G.numVerts (Fin G.numVerts),
      dtSolvesRel T (pebDAGSearchRel G) → D ≤ dtDepth T) :
    let M := 256 * G.numVerts
    let m := M ^ 5
    ∀ π : CPSpaceProof (pebDAGIndCNF G m),
      D * Nat.log 2 M ≤ 2 * (cpLineSpace π * Nat.clog 2 π.steps.length) ∧
      D * Nat.log 2 m ≤ 12 * (cpLineSpace π * Nat.clog 2 π.steps.length) := by
  intro M m π
  have hG1 : 1 ≤ G.numVerts := G.hasVert
  have hm : 1 ≤ m := Nat.pow_pos (by omega)
  obtain ⟨⟨P, hPr, hPw, hPsol⟩, _, _⟩ := cpSpace_to_realComm_game
    (indIsAlice G.numVerts m) (indEncA G.numVerts m hm) (indEncB G.numVerts m hm) π
  let Q : RealCommProto (XDom G.numVerts m) (YDom G.numVerts m) (Fin G.numVerts) :=
    P.toRealCommProto.mapAns (projectDAGIndVertex G m hm)
  have hQsol : Q.SolvesRel (liftedRel (pebDAGSearchRel G) (M ^ 5)) := fun x y => by
    dsimp only [Q, liftedRel]
    rw [RealCommProto.mapAns_eval, RoundRealProto.toRealCommProto_eval]
    have hps := hPsol x y
    exact projectDAGIndVertex_spec G hm x y _ hps.1 hps.2
  have hQdep : Q.depth ≤ cpLineSpace π * Nat.clog 2 π.steps.length := by
    dsimp only [Q]
    rw [RealCommProto.mapAns_depth]
    calc P.toRealCommProto.depth
        ≤ P.rounds * P.maxRoundWidth := P.toRealCommProto_depth_le
      _ ≤ Nat.clog 2 π.steps.length * cpLineSpace π := Nat.mul_le_mul hPr hPw
      _ = cpLineSpace π * Nat.clog 2 π.steps.length := Nat.mul_comm _ _
  obtain ⟨T, hTsol, hmul, hmul5⟩ := realComm_query_to_comm_lifting hG1 (Nat.le_refl M) Q hQsol
  have hDT := hD T hTsol
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hDT)
      (Nat.le_trans hmul (Nat.mul_le_mul_left 2 hQdep)),
    Nat.le_trans (Nat.mul_le_mul_right _ hDT)
      (Nat.le_trans hmul5 (Nat.mul_le_mul_left 12 hQdep))⟩

/-! ## Section 2: Short Polynomial-Size & Constant-Space `CP` Upper Bounds on `pebIndCNF` -/

private theorem flatMap_length_le_mul_bound {α β : Type} (L : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ L, (f x).length ≤ B) :
    (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hB x List.mem_cons_self
      have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
      omega

/-- Explicit polynomial upper bound on the formula size `cnfSize (pebIndCNF h m hh)`. -/
theorem cnfSize_pebIndCNF_bound (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    cnfSize (pebIndCNF h m hh) ≤ 4 * (tri h + 1) * m ^ 3 * (m + 7) := by
  have hcl_len : ∀ C ∈ pebIndCNF h m hh, C.length + 1 ≤ m + 7 := by
    intro C hC
    dsimp only [pebIndCNF] at hC
    rcases List.mem_append.mp hC with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
          simp [indPtrClause]
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2
          simp [indSinkClause]
      · obtain ⟨c, _, hc2⟩ := List.mem_flatMap.mp h3
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc2
        simp [indSourceClause, indTargetClause]
    · obtain ⟨r, _, hr2⟩ := List.mem_flatMap.mp h4
      obtain ⟨c, _, hc2⟩ := List.mem_flatMap.mp hr2
      obtain ⟨a, _, ha2⟩ := List.mem_flatMap.mp hc2
      obtain ⟨b, _, hb2⟩ := List.mem_flatMap.mp ha2
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb2
      simp [indPropClause]
  have hlen : (pebIndCNF h m hh).length ≤ 4 * (tri h + 1) * m ^ 3 := by
    dsimp only [pebIndCNF]
    simp only [List.length_append, List.length_map, List.length_finRange]
    have hsrc : ((List.finRange h).flatMap fun c =>
        (List.finRange m).map fun a => indSourceClause h m hh c a).length ≤ h * m := by
      have := flatMap_length_le_mul_bound (List.finRange h)
        (fun c => (List.finRange m).map fun a => indSourceClause h m hh c a) m
        (fun _ _ => by simp)
      rwa [List.length_finRange] at this
    have hprop_inner : ∀ (r : Fin (h - 1)) (c : Fin (r.val + 1)),
        (indPropVertexClauses h m r.val c.val (by omega) (by omega)).length ≤ m ^ 3 := by
      intro r c
      dsimp only [indPropVertexClauses]
      have h1 := flatMap_length_le_mul_bound (List.finRange m)
        (fun a => (List.finRange m).flatMap fun b =>
          (List.finRange m).map fun e => indPropClause h m r.val c.val (by omega) (by omega) a b e)
        (m * m) (fun a _ => by
          have h2 := flatMap_length_le_mul_bound (List.finRange m)
            (fun b => (List.finRange m).map fun e =>
              indPropClause h m r.val c.val (by omega) (by omega) a b e)
            m (fun _ _ => by simp)
          rwa [List.length_finRange] at h2)
      rw [List.length_finRange] at h1
      have hm3 : m * (m * m) = m ^ 3 := by ring
      rwa [hm3] at h1
    have hprop_row : ∀ r : Fin (h - 1),
        ((List.finRange (r.val + 1)).flatMap fun c =>
          indPropVertexClauses h m r.val c.val (by omega) (by omega)).length ≤ (r.val + 1) * m ^ 3 := by
      intro r
      have := flatMap_length_le_mul_bound (List.finRange (r.val + 1))
        (fun c => indPropVertexClauses h m r.val c.val (by omega) (by omega)) (m ^ 3)
        (fun c _ => hprop_inner r c)
      rwa [List.length_finRange] at this
    have hprop : ((List.finRange (h - 1)).flatMap fun r =>
        (List.finRange (r.val + 1)).flatMap fun c =>
          indPropVertexClauses h m r.val c.val (by omega) (by omega)).length ≤ tri h * m ^ 3 := by
      have hle_sum : ∀ (k : Nat) (_hk : k ≤ h - 1),
          ((List.finRange k).flatMap fun r =>
            (List.finRange (r.val + 1)).flatMap fun c =>
              indPropVertexClauses h m r.val c.val (by omega) (by omega)).length ≤
            tri k * m ^ 3 := by
        intro k
        induction k with
        | zero => intro _; simp [tri]
        | succ k ih =>
            intro hk
            rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.length_append]
            have hih := ih (by omega)
            have hmap_len : (((List.finRange k).map Fin.castSucc).flatMap fun r =>
                (List.finRange (r.val + 1)).flatMap fun c =>
                  indPropVertexClauses h m r.val c.val (by omega) (by omega)).length ≤
                tri k * m ^ 3 := by
              rw [List.flatMap_map]
              exact hih
            have hlast := hprop_row ⟨k, by omega⟩
            have htri_step : tri (k + 1) = tri k + (k + 1) := by
              dsimp only [tri]
              have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
              rw [h1]
              omega
            rw [htri_step, Nat.add_mul]
            exact Nat.add_le_add hmap_len hlast
      have h1 := hle_sum (h - 1) (Nat.le_refl _)
      have htri_le : tri (h - 1) ≤ tri h := by
        dsimp only [tri]
        have : (h - 1) * ((h - 1) + 1) ≤ h * (h + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        exact Nat.div_le_div_right this
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ htri_le)
    have htri_ge_h : h ≤ tri h := by
      dsimp only [tri]
      have : 2 * h ≤ h * (h + 1) := by
        calc 2 * h = h * 2 := Nat.mul_comm 2 h
          _ ≤ h * (h + 1) := Nat.mul_le_mul_left h (by omega)
      omega
    have hm_le_m3 : m ≤ m ^ 3 := by
      have : m ^ 1 ≤ m ^ 3 := Nat.pow_le_pow_right hm (by decide)
      simpa using this
    have h1_le_m3 : 1 ≤ m ^ 3 := Nat.pow_pos hm
    have htri1 : tri h ≤ (tri h + 1) * m ^ 3 :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h1_le_m3)
    have hm1 : m ≤ (tri h + 1) * m ^ 3 :=
      Nat.le_trans hm_le_m3 (Nat.le_mul_of_pos_left _ (by omega))
    have hhm : h * m ≤ (tri h + 1) * m ^ 3 :=
      Nat.mul_le_mul (Nat.le_trans htri_ge_h (Nat.le_succ _)) hm_le_m3
    have htm3 : tri h * m ^ 3 ≤ (tri h + 1) * m ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h4mul : 4 * (tri h + 1) * m ^ 3 =
        (tri h + 1) * m ^ 3 + (tri h + 1) * m ^ 3 +
        (tri h + 1) * m ^ 3 + (tri h + 1) * m ^ 3 := by ring
    omega
  exact Nat.le_trans (PNP.BussFregePHP.cnfSize_le (m + 7) (pebIndCNF h m hh) hcl_len)
    (Nat.mul_le_mul_right (m + 7) hlen)

/-- **Short Polynomial-Size `DAGRes`, `CP`, and `CPSpaceProof` Upper Bounds on `pebIndCNF`
(`cp_pebInd_poly_size_ub`):**
For every `1 ≤ h` and `1 ≤ m`, `pebIndCNF h m hh` admits:
1. a polynomial-size `DAGResProof` of size `≤ 10 * (tri h + 1) * m ^ 3`;
2. a polynomial-size `CPProof` of size `≤ (12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3`;
3. a polynomial-size blackboard `CPSpaceProof` of exact step count
   `≤ (12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3`. -/
theorem cp_pebInd_poly_size_ub (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    (∃ π_res : DAGResProof (pebIndCNF h m hh),
      π_res.size ≤ 10 * (tri h + 1) * m ^ 3) ∧
    (∃ π_cp : CPProof (pebIndCNF h m hh),
      π_cp.size ≤ (12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) ∧
    (∃ π_sp : CPSpaceProof (pebIndCNF h m hh),
      π_sp.steps.length ≤ (12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) := by
  obtain ⟨π_res, hres⟩ := pebIndCNF_dagRes_poly h m hh hm
  obtain ⟨π_cp, hcp⟩ := pebIndCNF_cp_poly h m hh hm
  let sp := cpProof_to_cpSpaceProof π_cp
  exact ⟨⟨π_res, hres⟩, ⟨π_cp, hcp⟩, ⟨sp.val, by rw [sp.property]; exact hcp⟩⟩

/-- **Constant-Space Cutting Planes Upper Bound on `pebIndCNF` (`cp_pebInd_const_space_ub`):**
For every `1 ≤ h` and `1 ≤ m`, `pebIndCNF h m hh` admits a blackboard `CPSpaceProof` of constant
line space `cpLineSpace π ≤ 5`. -/
theorem cp_pebInd_const_space_ub (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    ∃ π : CPSpaceProof (pebIndCNF h m hh), cpLineSpace π ≤ 5 := by
  obtain ⟨π_res, _⟩ := pebIndCNF_dagRes_poly h m hh hm
  have hunsat : (pebIndCNF h m hh).Unsatisfiable := dagRes_sound π_res
  let cw := cp_constant_five_line_space_completeness hunsat
  exact ⟨cw.1, cw.2⟩

/-! ## Section 3: Unconditional Cutting Planes Simultaneous Size–Space Trade-Offs (dRNV 2016) -/

private theorem two_pow_pred_le_of_le_clog {c L : Nat} (hL : 1 ≤ L) (hc : c ≤ Nat.clog 2 L) :
    2 ^ (c - 1) ≤ L := by
  cases c with
  | zero => simpa using hL
  | succ c' =>
      by_contra hgt
      simp only [Nat.add_sub_cancel] at hgt
      have hle : L ≤ 2 ^ c' := by omega
      have hcl : Nat.clog 2 L ≤ c' := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega

/-- **Quantitative Cutting Planes Space–Length Lower Bound (`cp_pebInd_space_log_size_lb`):**
For every `h ≥ 2` with `N := tri h`, `M := 256 * N`, and `m := M ^ 5`, every blackboard
Cutting Planes refutation `π : CPSpaceProof (pebIndCNF h m _)` satisfies:
1. `(h - 1) * Nat.log 2 M ≤ 2 * (cpLineSpace π * Nat.clog 2 π.steps.length)`;
2. `(h - 1) * Nat.log 2 m ≤ 12 * (cpLineSpace π * Nat.clog 2 π.steps.length)`;
3. For every `1 ≤ s`, if `cpLineSpace π ≤ s`, then
   `2 ^ (((h - 1) * Nat.log 2 M) / (2 * s) - 1) ≤ π.steps.length`. -/
theorem cp_pebInd_space_log_size_lb (h : Nat) (hh : 2 ≤ h) :
    let N := tri h
    let M := 256 * N
    let m := M ^ 5
    ∀ π : CPSpaceProof (pebIndCNF h m (by omega)),
      (h - 1) * Nat.log 2 M ≤ 2 * (cpLineSpace π * Nat.clog 2 π.steps.length) ∧
      (h - 1) * Nat.log 2 m ≤ 12 * (cpLineSpace π * Nat.clog 2 π.steps.length) ∧
      (∀ s : Nat, 1 ≤ s → cpLineSpace π ≤ s →
        2 ^ (((h - 1) * Nat.log 2 M) / (2 * s) - 1) ≤ π.steps.length) := by
  intro N M m π
  have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  obtain ⟨⟨P, hPr, hPw, hPsol⟩, _, _⟩ := cpSpace_to_realComm_game
    (indIsAlice N m) (indEncA N m hm) (indEncB N m hm) π
  have hlb := pebIndCNF_roundRealProto_lb h hh P hPsol
  have hprod : P.rounds * P.maxRoundWidth ≤ cpLineSpace π * Nat.clog 2 π.steps.length := by
    calc P.rounds * P.maxRoundWidth
        ≤ Nat.clog 2 π.steps.length * cpLineSpace π := Nat.mul_le_mul hPr hPw
      _ = cpLineSpace π * Nat.clog 2 π.steps.length := Nat.mul_comm _ _
  have h1 : (h - 1) * Nat.log 2 M ≤ 2 * (cpLineSpace π * Nat.clog 2 π.steps.length) :=
    Nat.le_trans hlb.1 (Nat.mul_le_mul_left 2 hprod)
  have h2 : (h - 1) * Nat.log 2 m ≤ 12 * (cpLineSpace π * Nat.clog 2 π.steps.length) :=
    Nat.le_trans hlb.2 (Nat.mul_le_mul_left 12 hprod)
  refine ⟨h1, h2, fun s hs hsp => ?_⟩
  have h3 : (h - 1) * Nat.log 2 M ≤ (2 * s) * Nat.clog 2 π.steps.length := by
    calc (h - 1) * Nat.log 2 M
        ≤ 2 * (cpLineSpace π * Nat.clog 2 π.steps.length) := h1
      _ = (2 * cpLineSpace π) * Nat.clog 2 π.steps.length := (Nat.mul_assoc _ _ _).symm
      _ ≤ (2 * s) * Nat.clog 2 π.steps.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsp)
  have hdiv : ((h - 1) * Nat.log 2 M) / (2 * s) ≤ Nat.clog 2 π.steps.length :=
    (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
      have hcomm : Nat.clog 2 π.steps.length * (2 * s) = (2 * s) * Nat.clog 2 π.steps.length :=
        Nat.mul_comm _ _
      omega)
  exact two_pow_pred_le_of_le_clog (cpSpaceProof_length_pos π) hdiv

/-- Companion `M = 128 * tri h` trade-off directly via `TreeCPVsDAGCP.pebIndCNF_realProtocol_depth_lb`:
for all `h ≥ 4`, every `CPSpaceProof` of `pebIndCNF h ((128 * tri h)^5)` satisfies
`h - 1 ≤ cpLineSpace π * Nat.clog 2 π.steps.length`. -/
theorem cp_pebInd_128_space_log_size_lb (h : Nat) (hh : 4 ≤ h)
    (π : CPSpaceProof (pebIndCNF h ((128 * tri h) ^ 5) (by omega))) :
    h - 1 ≤ cpLineSpace π * Nat.clog 2 π.steps.length := by
  let N := tri h
  let m := (128 * N) ^ 5
  have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  obtain ⟨_, _, ⟨T, hTdep, hTsol⟩⟩ := cpSpace_to_realComm_game
    (indIsAlice N m) (indEncA N m hm) (indEncB N m hm) π
  have hlb := pebIndCNF_realProtocol_depth_lb h hh T hTsol
  exact Nat.le_trans hlb hTdep

/-- **dRNV (2016) Unconditional Cutting Planes Simultaneous Size–Space Trade-Off
(`drnv_cp_size_space_tradeoff`):**
For every `h ≥ 2`, setting `N := tri h`, `M := 256 * N`, `m := M ^ 5`, and
`F := pebIndCNF h m (by omega)`:
1. **Short Polynomial-Size Refutation:** `F` admits a `DAGResProof` (`≤ 10 * (N + 1) * m^3`), a
   `CPProof`, and a `CPSpaceProof` of length `≤ (12 * N * m + 2) * (10 * (N + 1) * m^3) + 3`;
2. **Constant-Space Refutation:** `F` ALSO admits a `CPSpaceProof` of line space `≤ 5`;
3. **Simultaneous Size–Space Barrier:** Yet EVERY `CPSpaceProof π` of `F` obeys
   `(h - 1) * Nat.log 2 M ≤ 2 * (cpLineSpace π * Nat.clog 2 π.steps.length)` and
   `(h - 1) * Nat.log 2 m ≤ 12 * (cpLineSpace π * Nat.clog 2 π.steps.length)`, forcing exponential
   step count `2 ^ (((h - 1) * Nat.log 2 M) / (2 * s) - 1) ≤ π.steps.length` whenever
   `1 ≤ s` and `cpLineSpace π ≤ s`. -/
theorem drnv_cp_size_space_tradeoff (h : Nat) (hh : 2 ≤ h) :
    let N := tri h
    let M := 256 * N
    let m := M ^ 5
    let F := pebIndCNF h m (by omega)
    (∃ π_res : DAGResProof F, π_res.size ≤ 10 * (N + 1) * m ^ 3) ∧
    (∃ π_cp : CPProof F, π_cp.size ≤ (12 * N * m + 2) * (10 * (N + 1) * m ^ 3) + 3) ∧
    (∃ π_short : CPSpaceProof F,
      π_short.steps.length ≤ (12 * N * m + 2) * (10 * (N + 1) * m ^ 3) + 3) ∧
    (∃ π_small : CPSpaceProof F, cpLineSpace π_small ≤ 5) ∧
    (∀ π : CPSpaceProof F,
      (h - 1) * Nat.log 2 M ≤ 2 * (cpLineSpace π * Nat.clog 2 π.steps.length) ∧
      (h - 1) * Nat.log 2 m ≤ 12 * (cpLineSpace π * Nat.clog 2 π.steps.length) ∧
      (∀ s : Nat, 1 ≤ s → cpLineSpace π ≤ s →
        2 ^ (((h - 1) * Nat.log 2 M) / (2 * s) - 1) ≤ π.steps.length)) := by
  intro N M m F
  have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  obtain ⟨hres, hcp, hsp⟩ := cp_pebInd_poly_size_ub h m (by omega) hm
  exact ⟨hres, hcp, hsp, cp_pebInd_const_space_ub h m (by omega) hm,
    cp_pebInd_space_log_size_lb h hh⟩

private theorem pebInd256_poly_envelope (h : Nat) (hh : 2 ≤ h) :
    let N := tri h
    let M := 256 * N
    let m := M ^ 5
    ((12 * N * m + 2) * (10 * (N + 1) * m ^ 3) + 3) ≤ 2 ^ 170 * h ^ 44 ∧
    cnfSize (pebIndCNF h m (by omega)) + 2 * N * m + 2 ≤ 2 ^ 170 * h ^ 44 := by
  intro N M m
  have hm1 : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  have htri_le : N ≤ h * h := by
    dsimp only [N, tri]
    have : h * (h + 1) ≤ 2 * (h * h) := by
      have : h + 1 ≤ 2 * h := by omega
      calc h * (h + 1) ≤ h * (2 * h) := Nat.mul_le_mul_left h this
        _ = 2 * (h * h) := by ac_rfl
    omega
  have htri1_le : N + 1 ≤ 2 * (h * h) := by
    have : 1 ≤ h * h := Nat.mul_pos (by omega) (by omega)
    omega
  have hM_le : M ≤ 2 ^ 8 * h ^ 2 := by
    dsimp only [M]
    calc 256 * N ≤ 256 * (h * h) := Nat.mul_le_mul_left 256 htri_le
      _ = 2 ^ 8 * h ^ 2 := by ring
  have hm_le : m ≤ 2 ^ 40 * h ^ 10 := by
    dsimp only [m]
    calc M ^ 5 ≤ (2 ^ 8 * h ^ 2) ^ 5 := Nat.pow_le_pow_left hM_le 5
      _ = (2 ^ 8) ^ 5 * (h ^ 2) ^ 5 := Nat.mul_pow _ _ 5
      _ = 2 ^ 40 * h ^ 10 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
  have hm3_le : m ^ 3 ≤ 2 ^ 120 * h ^ 30 := by
    calc m ^ 3 ≤ (2 ^ 40 * h ^ 10) ^ 3 := Nat.pow_le_pow_left hm_le 3
      _ = (2 ^ 40) ^ 3 * (h ^ 10) ^ 3 := Nat.mul_pow _ _ 3
      _ = 2 ^ 120 * h ^ 30 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
  have hhh : 1 ≤ h := by omega
  have hf1 : 12 * N * m + 2 ≤ 2 ^ 44 * h ^ 12 := by
    have h1 : 12 * N * m ≤ 12 * (h * h) * (2 ^ 40 * h ^ 10) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 12 htri_le) hm_le
    have h2 : 12 * (h * h) * (2 ^ 40 * h ^ 10) = (12 * 2 ^ 40) * h ^ 12 := by ring
    have h3 : 2 ≤ 2 ^ 40 * h ^ 12 := by
      have : 1 ≤ h ^ 12 := Nat.pow_pos hhh
      calc 2 ≤ 2 ^ 40 * 1 := by decide
        _ ≤ 2 ^ 40 * h ^ 12 := Nat.mul_le_mul_left _ this
    have h4 : 12 * 2 ^ 40 + 2 ^ 40 ≤ 2 ^ 44 := by decide
    calc 12 * N * m + 2
        ≤ (12 * 2 ^ 40) * h ^ 12 + 2 ^ 40 * h ^ 12 := Nat.add_le_add (h2 ▸ h1) h3
      _ = (12 * 2 ^ 40 + 2 ^ 40) * h ^ 12 := (Nat.add_mul _ _ _).symm
      _ ≤ 2 ^ 44 * h ^ 12 := Nat.mul_le_mul_right _ h4
  have hf2 : 10 * (N + 1) * m ^ 3 ≤ 2 ^ 125 * h ^ 32 := by
    have h1 : 10 * (N + 1) * m ^ 3 ≤ 10 * (2 * (h * h)) * (2 ^ 120 * h ^ 30) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 10 htri1_le) hm3_le
    have h2 : 10 * (2 * (h * h)) * (2 ^ 120 * h ^ 30) = (20 * 2 ^ 120) * h ^ 32 := by ring
    have h3 : 20 * 2 ^ 120 ≤ 2 ^ 125 := by
      have : 20 ≤ 2 ^ 5 := by decide
      calc 20 * 2 ^ 120 ≤ 2 ^ 5 * 2 ^ 120 := Nat.mul_le_mul_right _ this
        _ = 2 ^ 125 := (Nat.pow_add 2 5 120).symm
    exact Nat.le_trans h1 (h2 ▸ Nat.mul_le_mul_right _ h3)
  have hprod : (12 * N * m + 2) * (10 * (N + 1) * m ^ 3) ≤ 2 ^ 169 * h ^ 44 := by
    calc (12 * N * m + 2) * (10 * (N + 1) * m ^ 3)
        ≤ (2 ^ 44 * h ^ 12) * (2 ^ 125 * h ^ 32) := Nat.mul_le_mul hf1 hf2
      _ = (2 ^ 44 * 2 ^ 125) * (h ^ 12 * h ^ 32) := by ac_rfl
      _ = 2 ^ 169 * h ^ 44 := by rw [← Nat.pow_add, ← Nat.pow_add]
  have h3_le : 3 ≤ 2 ^ 169 * h ^ 44 := by
    have : 1 ≤ h ^ 44 := Nat.pow_pos hhh
    have : 3 ≤ 2 ^ 169 := Nat.le_trans (by decide : 3 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (by decide) (by omega))
    calc 3 ≤ 2 ^ 169 * 1 := by omega
      _ ≤ 2 ^ 169 * h ^ 44 := Nat.mul_le_mul_left _ ‹1 ≤ h ^ 44›
  have h2_170 : 2 ^ 169 * h ^ 44 + 2 ^ 169 * h ^ 44 = 2 ^ 170 * h ^ 44 := by
    have : 2 ^ 169 + 2 ^ 169 = 2 ^ 170 := by rw [← Nat.mul_two, ← Nat.pow_succ]
    calc 2 ^ 169 * h ^ 44 + 2 ^ 169 * h ^ 44
        = (2 ^ 169 + 2 ^ 169) * h ^ 44 := (Nat.add_mul _ _ _).symm
      _ = 2 ^ 170 * h ^ 44 := by rw [this]
  constructor
  · omega
  · have hcnf := cnfSize_pebIndCNF_bound h m (by omega) hm1
    have hcnf_le : 4 * (N + 1) * m ^ 3 * (m + 7) ≤ 2 ^ 169 * h ^ 44 := by
      have hN1 : 1 ≤ N := tri_pos (by omega)
      have ha : 4 * (N + 1) * m ^ 3 ≤ 10 * (N + 1) * m ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have hb : m + 7 ≤ 12 * N * m + 2 := by
        have h12 : 12 * m ≤ 12 * N * m := by
          calc 12 * m = 12 * 1 * m := by rw [Nat.mul_one]
            _ ≤ 12 * N * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 12 hN1)
        have h8 : 8 ≤ 11 * m := by omega
        omega
      exact Nat.le_trans (Nat.mul_le_mul ha hb) (by rw [Nat.mul_comm]; exact hprod)
    have hvar_le : 2 * N * m + 2 ≤ 2 ^ 169 * h ^ 44 := by
      have h1 : 2 * N * m + 2 ≤ 12 * N * m + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right m (Nat.mul_le_mul_right N (by decide))) 2
      have h2 : 1 ≤ 10 * (N + 1) * m ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos hm1)
      exact Nat.le_trans h1 (Nat.le_trans (Nat.le_mul_of_pos_right _ h2) hprod)
    have hcnf_N : cnfSize (pebIndCNF h m (by omega)) ≤ 4 * (N + 1) * m ^ 3 * (m + 7) := hcnf
    omega

private theorem lt_two_pow_succ_nat (c : Nat) : c < 2 ^ (c + 1) := by
  induction c with
  | zero => decide
  | succ c ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      have : 1 ≤ 2 ^ (c + 1) := Nat.pow_pos (by decide)
      omega

/-- **Unconditional Super-Polynomial Cutting Planes Size–Space Trade-Off
(`drnv_cp_superpoly_tradeoff`):**
1. For EVERY polynomial bound `(c, k : Nat)`, there exists `H₀ ≥ 2` such that for EVERY `h ≥ H₀`,
   setting `N := tri h`, `M := 256 * N`, `m := M ^ 5`, `F := pebIndCNF h m _`:
   - `F` admits a polynomial-size `CPSpaceProof` of length `≤ 2 ^ 170 * h ^ 44`;
   - `F` admits a constant `≤ 5` line-space `CPSpaceProof`;
   - YET EVERY `CPSpaceProof π` of `F` with `cpLineSpace π ≤ h / (200 * (k + 1))` requires strictly
     super-polynomial length `c * (cnfSize F + 2 * N * m + 2) ^ k < π.steps.length`!
2. Moreover, for every fixed constant space bound `S₀ ≥ 1` and all `h ≥ 2`, every `CPSpaceProof` of
   `pebIndCNF h ((256 * tri h) ^ 5)` of line space `≤ S₀` requires exponential length
   `2 ^ (((h - 1) * Nat.log 2 (256 * tri h)) / (2 * S₀) - 1) ≤ π.steps.length`. -/
theorem drnv_cp_superpoly_tradeoff :
    (∀ c k : Nat, ∃ (H₀ : Nat) (_hH0 : 2 ≤ H₀), ∀ (h : Nat) (_hh : H₀ ≤ h),
      let N := tri h
      let M := 256 * N
      let m := M ^ 5
      let F := pebIndCNF h m (by omega)
      (∃ π_short : CPSpaceProof F, π_short.steps.length ≤ 2 ^ 170 * h ^ 44) ∧
      (∃ π_small : CPSpaceProof F, cpLineSpace π_small ≤ 5) ∧
      (∀ π : CPSpaceProof F, cpLineSpace π ≤ h / (200 * (k + 1)) →
        c * (cnfSize F + 2 * N * m + 2) ^ k < π.steps.length)) ∧
    (∀ (S₀ h : Nat) (_hS0 : 1 ≤ S₀) (_hh2 : 2 ≤ h),
      ∀ π : CPSpaceProof (pebIndCNF h ((256 * tri h) ^ 5) (by omega)),
        cpLineSpace π ≤ S₀ →
        2 ^ (((h - 1) * Nat.log 2 (256 * tri h)) / (2 * S₀) - 1) ≤ π.steps.length) := by
  constructor
  · intro c k
    let H₀ := max (400 * (k + 1)) (2 ^ (c + 214 * k + 10))
    have hH0 : 2 ≤ H₀ := Nat.le_trans (by omega) (Nat.le_max_left _ _)
    refine ⟨H₀, hH0, fun h hh => ?_⟩
    have hh400 : 400 * (k + 1) ≤ h := Nat.le_trans (Nat.le_max_left _ _) hh
    have hhpow : 2 ^ (c + 214 * k + 10) ≤ h := Nat.le_trans (Nat.le_max_right _ _) hh
    have hh2 : 2 ≤ h := by omega
    intro N M m F
    have htr := drnv_cp_size_space_tradeoff h hh2
    have henv := pebInd256_poly_envelope h hh2
    refine ⟨?_, htr.2.2.2.1, fun π hsp => ?_⟩
    · obtain ⟨π_s, hπs⟩ := htr.2.2.1
      exact ⟨π_s, Nat.le_trans hπs henv.1⟩
    · have hs1 : 1 ≤ cpLineSpace π := cpLineSpace_pos π
      have hexp := (htr.2.2.2.2 π).2.2 (cpLineSpace π) hs1 (Nat.le_refl _)
      have hlogh : c + 214 * k + 10 ≤ Nat.log 2 h :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hhpow
      have hM_ge : h ^ 2 ≤ M := by
        dsimp only [M, N, tri]
        have h1 : h * h ≤ h * (h + 1) := Nat.mul_le_mul_left h (by omega)
        have hdiv : h * h / 2 ≤ h * (h + 1) / 2 := Nat.div_le_div_right h1
        have h2 : 2 ≤ h * h := by nlinarith
        have h3 : h * h ≤ 256 * (h * (h + 1) / 2) := by omega
        simpa [Nat.pow_two] using h3
      have hlogM_ge : 2 * Nat.log 2 h ≤ Nat.log 2 M := by
        have hMpos : 0 < M := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hM_ge
        have h1 : 2 ^ (2 * Nat.log 2 h) ≤ M := by
          rw [Nat.mul_comm, Nat.pow_mul]
          exact Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2) hM_ge
        exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.ne_of_gt hMpos)).mpr h1
      have hquot : 100 * (k + 1) * Nat.log 2 h ≤
          ((h - 1) * Nat.log 2 M) / (2 * cpLineSpace π) := by
        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have h2s : 2 * cpLineSpace π * (50 * (k + 1)) ≤ h - 1 := by
          have hdiv_mul : h / (200 * (k + 1)) * (200 * (k + 1)) ≤ h :=
            Nat.div_mul_le_self h (200 * (k + 1))
          have hstep : 2 * cpLineSpace π * (50 * (k + 1)) ≤
              2 * (h / (200 * (k + 1))) * (50 * (k + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsp)
          have hhalf : 2 * (2 * (h / (200 * (k + 1))) * (50 * (k + 1))) =
              h / (200 * (k + 1)) * (200 * (k + 1)) := by ring
          omega
        calc 100 * (k + 1) * Nat.log 2 h * (2 * cpLineSpace π)
            = (2 * cpLineSpace π * (50 * (k + 1))) * (2 * Nat.log 2 h) := by ring
          _ ≤ (h - 1) * Nat.log 2 M := Nat.mul_le_mul h2s hlogM_ge
      let q := 2 ^ Nat.log 2 h
      have hq_pos : 1 ≤ q := Nat.pow_pos (by decide)
      have hh_lt_2q : h < 2 * q := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
        rw [Nat.pow_succ, Nat.mul_comm] at this
        exact this
      have hc_le : c < 2 ^ (c + 1) := lt_two_pow_succ_nat c
      have hlhs : c * (cnfSize F + 2 * N * m + 2) ^ k < q ^ (44 * k + 1) := by
        have hFpow : (cnfSize F + 2 * N * m + 2) ^ k ≤ 2 ^ (214 * k) * q ^ (44 * k) := by
          calc (cnfSize F + 2 * N * m + 2) ^ k
              ≤ (2 ^ 170 * h ^ 44) ^ k := Nat.pow_le_pow_left henv.2 k
            _ = (2 ^ 170) ^ k * (h ^ 44) ^ k := Nat.mul_pow _ _ k
            _ = 2 ^ (170 * k) * h ^ (44 * k) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
            _ ≤ 2 ^ (170 * k) * (2 * q) ^ (44 * k) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hh_lt_2q) _)
            _ = 2 ^ (170 * k) * (2 ^ (44 * k) * q ^ (44 * k)) := by rw [Nat.mul_pow]
            _ = (2 ^ (170 * k) * 2 ^ (44 * k)) * q ^ (44 * k) := (Nat.mul_assoc _ _ _).symm
            _ = 2 ^ (214 * k) * q ^ (44 * k) := by
                rw [← Nat.pow_add]; congr 2; omega
        have hcq : c * 2 ^ (214 * k) < q := by
          have h1 : c * 2 ^ (214 * k) < 2 ^ (c + 1) * 2 ^ (214 * k) :=
            Nat.mul_lt_mul_of_pos_right hc_le (Nat.pow_pos (by decide))
          have h2 : 2 ^ (c + 1) * 2 ^ (214 * k) = 2 ^ (c + 214 * k + 1) := by
            rw [← Nat.pow_add]; congr 1; omega
          have h3 : 2 ^ (c + 214 * k + 1) ≤ q :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        calc c * (cnfSize F + 2 * N * m + 2) ^ k
            ≤ c * (2 ^ (214 * k) * q ^ (44 * k)) := Nat.mul_le_mul_left c hFpow
          _ = (c * 2 ^ (214 * k)) * q ^ (44 * k) := (Nat.mul_assoc _ _ _).symm
          _ < q * q ^ (44 * k) :=
              Nat.mul_lt_mul_of_pos_right hcq (Nat.pow_pos hq_pos)
          _ = q ^ (44 * k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hrhs : q ^ (44 * k + 1) ≤ 2 ^ (((h - 1) * Nat.log 2 M) / (2 * cpLineSpace π) - 1) := by
        have hqpow : q ^ (44 * k + 1) = 2 ^ ((44 * k + 1) * Nat.log 2 h) := by
          dsimp only [q]
          rw [← Nat.pow_mul, Nat.mul_comm]
        rw [hqpow]
        have hExp : (44 * k + 1) * Nat.log 2 h ≤
            ((h - 1) * Nat.log 2 M) / (2 * cpLineSpace π) - 1 := by
          have hlog1 : 1 ≤ Nat.log 2 h := by omega
          have hstep : (44 * k + 1) * Nat.log 2 h + 1 ≤ 100 * (k + 1) * Nat.log 2 h := by
            have h1 : 44 * k + 2 ≤ 100 * (k + 1) := by omega
            have h2 : (44 * k + 1) * Nat.log 2 h + 1 ≤ (44 * k + 2) * Nat.log 2 h := by
              calc (44 * k + 1) * Nat.log 2 h + 1
                  ≤ (44 * k + 1) * Nat.log 2 h + Nat.log 2 h := Nat.add_le_add_left hlog1 _
                _ = (44 * k + 2) * Nat.log 2 h := by ring
            exact Nat.le_trans h2 (Nat.mul_le_mul_right _ h1)
          omega
        exact Nat.pow_le_pow_right (by decide) hExp
      exact Nat.lt_of_lt_of_le hlhs (Nat.le_trans hrhs hexp)
  · intro S₀ h hS0 hh2 π hsp
    exact ((cp_pebInd_space_log_size_lb h hh2 π).2.2 S₀ hS0 hsp)

/-! ## Section 4: Cross-System Space–Size Contrast (`CP` vs. `Res` vs. `PCR_F` / `NS_F`) -/

/-- **Cross-System Space–Size Trade-Off Contrast (`cp_vs_res_and_pcr_space_tradeoff_contrast`):**
Unites and contrasts the space and size–space complexity landscape across Cutting Planes (`CP`),
Resolution (`Res`), Polynomial Calculus with Resolution (`PCR_F`), and Nullstellensatz (`NS_F`):
1. **Cutting Planes (`drnv_cp_size_space_tradeoff`, `drnv_cp_superpoly_tradeoff`):** Universal
   `≤ 5` line space (`cp_constant_five_line_space_completeness`), yet on `pebIndCNF h ((256*tri h)^5)`
   no `CPSpaceProof` simultaneously achieves small space and small length (`s · log L ≥ Ω(h · log h)`,
   super-polynomial length even at `s ≤ h / (200 * (k + 1))` and exponential length at constant space);
2. **Resolution (`PebblingSubstitutionTimeSpace`):** Unbounded clause space vs. width `≤ 6` on
   `pebXorCNF (treePebDAG h)` (`clauseSpace_strictly_exceeds_width`), and simultaneous time–space
   trade-offs on `pebXorCNF (csTradeoffDAG k L m)` alongside linear-length (`≤ 26 * V + 5`) and
   constant-space (`≤ 34`) proofs separately;
3. **Algebraic Systems `PCR_F` / `NS_F` (`AlgebraicProofSpaceTradeoffAtlas`):** Over every
   `[Field F]`, unbounded `Ω(h)` monomial space at constant degree `≤ 6` on `pebXorCNF (treePebDAG h)`
   and unconditional all-field size–space trade-offs on `pebXorCNF (csTradeoffDAG k L m)` alongside
   linear-size and constant-space (`≤ 22`) degree-`≤ 6` proofs separately. -/
theorem cp_vs_res_and_pcr_space_tradeoff_contrast :
    -- (1) Cutting Planes: universal ≤ 5 space yet unconditional simultaneous size-space trade-off
    ((∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
        ∃ π : CPSpaceProof cnf, cpLineSpace π ≤ 5) ∧
      (∀ c k : Nat, ∃ (H₀ : Nat) (_hH0 : 2 ≤ H₀), ∀ (h : Nat) (_hh : H₀ ≤ h),
        let N := tri h
        let M := 256 * N
        let m := M ^ 5
        let F := pebIndCNF h m (by omega)
        (∃ π_short : CPSpaceProof F, π_short.steps.length ≤ 2 ^ 170 * h ^ 44) ∧
        (∃ π_small : CPSpaceProof F, cpLineSpace π_small ≤ 5) ∧
        (∀ π : CPSpaceProof F, cpLineSpace π ≤ h / (200 * (k + 1)) →
          c * (cnfSize F + 2 * N * m + 2) ^ k < π.steps.length))) ∧
    -- (2) Resolution: unbounded clause space at width ≤ 6 + simultaneous time-space trade-off
    ((∀ W : Nat, ∃ (n : Nat) (cnf : CNF n),
        PNP.DAGResolutionWidthSize.cnfWidth cnf ≤ 6 ∧
        CNF.Unsatisfiable cnf ∧
        ∀ π : PNP.ResolutionBlackboardSpaceCore.ResConfigProof cnf, W < π.clauseSpace) ∧
      (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
        let G := csTradeoffDAG k L m hk hL hm
        PNP.DAGResolutionWidthSize.cnfWidth (pebXorCNF G) ≤ 6 ∧
        (∃ p1 : PNP.ResolutionBlackboardSpaceCore.ResConfigProof (pebXorCNF G),
          p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
        (∃ p2 : PNP.ResolutionBlackboardSpaceCore.ResConfigProof (pebXorCNF G),
          p2.clauseSpace ≤ 34 ∧ p2.maxWidth ≤ 6) ∧
        (∀ (π : PNP.ResolutionBlackboardSpaceCore.ResConfigProof (pebXorCNF G)) (q : Nat),
          q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length))) ∧
    -- (3) PCR_F & NS_F: unbounded Ω(h) monomial space at deg ≤ 6 + all-field size-space trade-off
    ((∀ (F : Type) [Field F] (h : Nat) (hh : 1 ≤ h) (_hh2 : 2 ≤ h),
        let G := treePebDAG h hh
        PNP.DAGResolutionWidthSize.cnfWidth (pebXorCNF G) ≤ 6 ∧
        (∃ p_res : DAGResProof (pebXorCNF G), p_res.width ≤ 6) ∧
        (∃ p1 : PNP.BlackboardProofSpaceCore.PCRSpaceProof F (pebXorCNF G),
          p1.steps.length ≤ 1000 * G.numVerts + 200 ∧
          PNP.AlgebraicVsSemiAlgebraicSpaceAtlas.pcrSpaceMaxDegree p1 ≤ 6) ∧
        (∀ π : PNP.BlackboardProofSpaceCore.PCRSpaceProof F (pebXorCNF G),
          h / 2 ≤ 4 * PNP.BlackboardProofSpaceCore.pcrMonomialSpace π + 4) ∧
        (∀ π : PNP.AlgebraicPebblingSpaceCore.NSSpaceProof F (pebXorCNF G),
          h / 2 ≤ 4 * PNP.AlgebraicPebblingSpaceCore.nsMonomialSpace π + 28)) ∧
      (∀ (F : Type) [Field F] (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
        let G := csTradeoffDAG k L m hk hL hm
        PNP.DAGResolutionWidthSize.cnfWidth (pebXorCNF G) ≤ 6 ∧
        CNF.Unsatisfiable (pebXorCNF G) ∧
        (∃ p1 : PNP.BlackboardProofSpaceCore.PCRSpaceProof F (pebXorCNF G),
          p1.steps.length ≤ 1000 * G.numVerts + 200 ∧
          PNP.AlgebraicVsSemiAlgebraicSpaceAtlas.pcrSpaceMaxDegree p1 ≤ 6) ∧
        (∃ p2 : PNP.BlackboardProofSpaceCore.PCRSpaceProof F (pebXorCNF G),
          PNP.BlackboardProofSpaceCore.pcrMonomialSpace p2 ≤ 22 ∧
          PNP.AlgebraicVsSemiAlgebraicSpaceAtlas.pcrSpaceMaxDegree p2 ≤ 6) ∧
        (∀ (π : PNP.BlackboardProofSpaceCore.PCRSpaceProof F (pebXorCNF G)) (q : Nat),
          q * (8 * PNP.BlackboardProofSpaceCore.pcrMonomialSpace π + 6) < m →
          q * ((k - (8 * PNP.BlackboardProofSpaceCore.pcrMonomialSpace π + 6)) * L - 1) <
            2 * π.steps.length) ∧
        (∀ (π : PNP.AlgebraicPebblingSpaceCore.NSSpaceProof F (pebXorCNF G)) (q : Nat),
          q * (8 * PNP.AlgebraicPebblingSpaceCore.nsMonomialSpace π + 6) < m →
          q * ((k - (8 * PNP.AlgebraicPebblingSpaceCore.nsMonomialSpace π + 6)) * L - 1) <
            2 * π.steps.length) ∧
        (∀ π : PNP.BlackboardProofSpaceCore.PCRSpaceProof F (pebXorCNF G),
          ((m - 1) / (8 * PNP.BlackboardProofSpaceCore.pcrMonomialSpace π + 6)) *
              ((k - (8 * PNP.BlackboardProofSpaceCore.pcrMonomialSpace π + 6)) * L - 1) <
            2 * π.steps.length) ∧
        (∀ π : PNP.AlgebraicPebblingSpaceCore.NSSpaceProof F (pebXorCNF G),
          ((m - 1) / (8 * PNP.AlgebraicPebblingSpaceCore.nsMonomialSpace π + 6)) *
              ((k - (8 * PNP.AlgebraicPebblingSpaceCore.nsMonomialSpace π + 6)) * L - 1) <
            2 * π.steps.length))) := by
  refine ⟨⟨fun hunsat => ?_, drnv_cp_superpoly_tradeoff.1⟩,
    ⟨clauseSpace_strictly_exceeds_width, fun k L m hk hL hm => ?_⟩,
    ⟨xor_pebbling_projection_degree_space_pillar.2.2,
     unconditional_pcr_ns_size_space_tradeoff_pillar.2.2.1⟩⟩
  · let cw := cp_constant_five_line_space_completeness hunsat
    exact ⟨cw.1, cw.2⟩
  · exact PNP.ResolutionSpaceTimeGrandAtlas.resolution_space_time_width_grand_atlas.2.2.2.2.1
      k L m hk hL hm

end PNP.CuttingPlanesTimeSpaceTradeoffs
