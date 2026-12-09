/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GPT22FullBPAndRefutationCore
import PNP.TreeResXorAndAtlas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# Average-Case Read-Once Linear BP Lower Bounds & Regular `Res(⊕)` Equivalence (Gryaznov–Pudlák–Talebanfard 2022)

This module completes the formalization of Gryaznov, Pudlák, and Talebanfard (*Linear Branching
Programs and Directional Affine Extractors*, *CCC 2022*, LIPIcs Vol. 234, Art. 4, pp. 4:1–4:16,
`https://doi.org/10.4230/LIPIcs.CCC.2022.4`, Sections 5 and 6) together with our full set of
precision repairs and explicit counterexamples:

1. **Shared-Sink Fullness Counterexample & Sink-Splitting Repair:**
   - Constructs an explicit 5-vertex `𝔽₂³` strongly read-once linear branching program `sharedSinkCE`
     that is NOT full at its shared sink (`sink 3`), refuting any sink-exempted fullness condition
     on `Theorem 17` / `Claim 18`, while `mkFullBP sharedSinkCE` restores fullness across every
     reachable inner node and sink.
2. **Average-Case Lower Bound for Strongly Read-Once Linear BPs (`Claim 18`, `Theorem 17`,
   `Corollary 19`):**
   - Proves `gpt22_claim18_coset_bundle` (both exact rational squared form and `Real.sqrt` form)
     via `𝔽₂` directional-derivative correlation and finite-sum Cauchy–Schwarz
     (`Finset.sum_mul_sq_le_sq_mul_sq`).
   - Refutes the naive `s = 0` formulation on `f(x₀, x₁) = x₀ && x₁` (`[F-GPT22-3]` counterexample
     `s0_and2_counterexample`) and proves the repaired **Theorem 17**
     (`gpt22_thm17_strongly_ro_average_case_lb`) via Cauchy–Schwarz on `ℝ` without Jensen's
     inequality (`(max 1 (2 * P.numInner) : ℚ) ≤ ε * (2 ^ (n - d) : ℚ)` implies
     `(1 - 2 * dist)^2 ≤ 2 * ε` and `(1 - √(2ε))/2 ≤ dist`).
   - Instantiates `cubicTraceDAE` (`Theorem 15`) to obtain explicit **Corollary 19**
     (`gpt22_cor19_cubic_trace_average_case_lb`) for `Tr(ϕ(x) · ϕ(y) · ϕ(z))`.
3. **Regular `Res(⊕)` ↔ Weakly Read-Once Linear BP Equivalence (`Theorem 20`) & Proof-Complexity
   Hierarchy:**
   - Proves exact agreement between `ResXorLinearAlgebraCore.f2Dot` and
     `XORCommFourierSparsityCore.f2Dot` (`resF2Dot_eq_f2Dot`).
   - Formalizes `LinearBPSearchSolver cnf`, `IsRegularDAGResXor` (Definition 2: no resolution
     pivot `q` lies in the span of pivots resolved on clauses derived from it), `RegularResXorProof`,
     and `regularResXorSystem`.
   - Proves **Theorem 20 Part 1** (`gpt22_thm20_part1_resXor_to_linearBP`): every `DAGResXorProof`
     compiles without size increase to a `LinearBPSearchSolver`, which is weakly read-once whenever
     the proof is regular.
   - Formalizes the 3-node counterexample (`thm20_case1_three_node_counterexample`) refuting naive
     Case 1 clause reuse and proves repaired **Theorem 20 Part 2**
     (`gpt22_thm20_part2_weaklyRO_to_regularResXor`): every weakly read-once `LinearBPSearchSolver`
     of size `s` in `n` variables compiles via `mkFullBP` and `q`-projection Gaussian weakening to
     a `RegularResXorProof` of size `≤ 3 * (2 * n + 1) * s + 1` (preparing the simulation chain
     in `LinearBPAndDirectionalAffineExtractorsAtlas`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GPT22AverageCaseAndRegularResXorCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor
    vecZMod_injective vecXor_comm vecXor_assoc vecXor_self vecXor_zero_left vecXor_zero_right
    vecXor_eq_zero_iff f2Dot f2Dot_comm f2Dot_zero_left f2Dot_zero_right f2Dot_xor_left
    f2Dot_xor_right f2Dot_unit_left f2Dot_unit_right walshSignF boolSign card_assignment)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim orthComp mem_orthComp subspaceDim_orthComp
    subspaceDim_add_orthComp orthComp_orthComp subspaceEmbed vecZMod_subspaceEmbed_mem
    subspaceEmbed_zero subspaceEmbed_xor subspaceEmbed_injective
    mem_subspace_iff_exists_subspaceEmbed dotDualEquiv)
open PNP.GPT22DirectionalAffineExtractorCore
  (affBias affBias_eq_avg dirDeriv IsDirectionalAffineExtractor cubicTraceDAE
    gpt22_thm15_cubic_trace_dae)
open PNP.GPT22LinearBPAndAffineMixedCore
  (LinearBPNode LinearBP LinearBP.size LinearBP.child LinearBP.child_gt LinearBP.child_lt
    LinearBP.evalAt LinearBP.evalAt_inner LinearBP.evalAt_sink LinearBP.eval LinearBP.ComputesFn
    BPPath BPPath.length BPPath.edges BPPath.queries BPPath.accepts BPPath.querySpan
    BPPath.start_lt BPPath.end_lt BPPath.start_le_end BPPath.append BPPath.snoc
    CanReach CanReach.refl CanReach.trans CanReach.step CanReach.le_and_lt
    evalAt_of_bpPath_accepts bpPath_accepts_disjoint_of_not_reach bpPath_accepts_disjoint_of_edges_ne
    tracePathToSink tracePrefixBounded PreQueries PreSubspace preSubspace_root PostSubspace EffPostSubspace
    postSubspace_sink effPostSubspace_le_postSubspace effPostSubspace_sink
    preSubspace_edge_le preSubspace_le_of_reach postSubspace_anti_of_reach
    effPostSubspace_anti_of_reach bpPath_querySpan_le_preSubspace
    effEval_invariant_of_orthComp_effPost IsWeaklyReadOnce IsStronglyReadOnce
    isStronglyReadOnce_to_weaklyReadOnce stronglyRO_pre_inf_post_eq_bot bpPath_canonical_rep)
open PNP.GPT22FullBPAndRefutationCore
  (IsFullBP IsDownstreamOrthogonal isStronglyReadOnce_to_downstreamOrthogonal IsAntichain
    splitSinks mkFullBP gpt22_lemma16_repaired_full_bp)
open PNP.ResXorLinearAlgebraCore
  (F2Vec f2Zero f2Unit f2Add f2Add_comm f2Add_assoc f2Add_self f2Add_zero_left f2Add_zero_right
    LinLit LinLit.eval LinLit.neg LinLit.add LinLit.eval_neg LinLit.neg_neg
    LinClause LinClause.eval clauseToLinClause eval_clauseToLinClause
    linNegSum linNegSum_sound isLinTautCert isLinTautCert_sound
    isLinWeakenCert isLinWeakenCert_sound subsetWeakenCert isLinWeakenCert_subset
    DAGResXorStep DAGResXorStep.clause DAGResXorStep.isValid dagResXorStepsValid
    DAGResXorProof DAGResXorProof.size dagResXor_sound dagResXorSystem
    DAGResXorBuilder DAGResXorBuilder.empty DAGResXorBuilder.clauses
    DAGResXorBuilder.push DAGResXorBuilder.finish
    TreeResXorTree TreeResXorProof TreeResXorProof.size TreeResXorProof.leaves
    treeResXor_sound treeResXorSystem)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem zmod2_eq_one_or_zero (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl

@[simp] private theorem vecZMod_zmodToVec {n : Nat} (v : Fin n → ZMod 2) :
    vecZMod (zmodToVec v) = v :=
  (vecZModEquiv n).right_inv v

@[simp] private theorem zmodToVec_vecZMod {n : Nat} (u : Assignment n) :
    zmodToVec (vecZMod u) = u :=
  (vecZModEquiv n).left_inv u

private theorem subspaceDim_le_dim {n : Nat} (V : LinearSubspace n) : subspaceDim V ≤ n :=
  (Submodule.finrank_le V).trans_eq (Module.finrank_fin_fun (ZMod 2))

private theorem inf_span_singleton_eq_bot {n : Nat} {Q : LinearSubspace n}
    {w : Fin n → ZMod 2} (hw : w ∉ Q) :
    Q ⊓ Submodule.span (ZMod 2) {w} = ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hxQ, c, rfl⟩
    rcases zmod2_eq_one_or_zero c with rfl | rfl
    · simp
    · simp only [one_smul] at hxQ
      exact False.elim (hw hxQ)
  · rintro rfl
    exact ⟨Q.zero_mem, 0, zero_smul _ _⟩

private theorem subspaceDim_sup_singleton {n : Nat} (Q : LinearSubspace n)
    {w : Fin n → ZMod 2} (hw : w ∉ Q) :
    subspaceDim (Q ⊔ Submodule.span (ZMod 2) {w}) = subspaceDim Q + 1 := by
  have hw0 : w ≠ 0 := fun h => hw (h ▸ Q.zero_mem)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq Q (Submodule.span (ZMod 2) {w})
  rw [inf_span_singleton_eq_bot hw, finrank_bot, add_zero, finrank_span_singleton hw0] at hsup
  exact hsup

private theorem f2Dot_eq_true_iff_dot {n : Nat} (q x : Assignment n) :
    f2Dot q x = true ↔ vecZMod q ⬝ᵥ vecZMod x = 1 := by
  dsimp only [f2Dot]; simp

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

/-! ## Section 1: Shared-Sink Fullness Counterexample -/

private def sharedSinkNodes (u : Fin 3) : LinearBPNode 3 :=
  match u.val with
  | 0 => { query := vecUnit 3 ⟨0, by decide⟩, child0 := 1, child1 := 2 }
  | 1 => { query := vecUnit 3 ⟨1, by decide⟩, child0 := 3, child1 := 4 }
  | _ => { query := vecUnit 3 ⟨2, by decide⟩, child0 := 3, child1 := 4 }

/-- Explicit 5-vertex `𝔽₂³` strongly read-once linear branching program whose inner nodes are
uniformly structured yet whose shared sink `3` violates `IsFullBP`. -/
def sharedSinkCE : LinearBP 3 where
  numInner := 3
  numSinks := 2
  nonempty := by decide
  nodes := sharedSinkNodes
  sinkLabel s := decide (s.val = 1)
  child0_gt u := by fin_cases u <;> decide
  child0_lt u := by fin_cases u <;> decide
  child1_gt u := by fin_cases u <;> decide
  child1_lt u := by fin_cases u <;> decide

private def sharedSinkPrePred (v : Fin 3) (x : Assignment 3) : Bool :=
  match v.val with
  | 0 => !x 0 && !x 1 && !x 2
  | _ => !x 1 && !x 2

private theorem zmodToVec_add {n : Nat} (a b : Fin n → ZMod 2) (i : Fin n) :
    zmodToVec (a + b) i = xor (zmodToVec a i) (zmodToVec b i) := by
  have h := congrFun (congrArg zmodToVec (vecZMod_xor (zmodToVec a) (zmodToVec b))) i
  change zmodToVec (a + b) i = vecXor (zmodToVec a) (zmodToVec b) i
  simpa only [vecZMod_zmodToVec, zmodToVec_vecZMod] using h.symm

private theorem bool_not_xor_true {x y : Bool} (hx : (!x) = true) (hy : (!y) = true) :
    (!(xor x y)) = true := by
  cases x <;> cases y <;> simp at hx hy ⊢

private def sharedSinkPreSub (v : Fin 3) : LinearSubspace 3 where
  carrier := { w | sharedSinkPrePred v (zmodToVec w) = true }
  zero_mem' := by fin_cases v <;> decide
  add_mem' {a b} ha hb := by
    fin_cases v <;>
      dsimp only [Set.mem_ofPred_eq, sharedSinkPrePred] at ha hb ⊢ <;>
      simp only [Bool.and_eq_true, zmodToVec_add] at ha hb ⊢
    · exact ⟨⟨bool_not_xor_true ha.1.1 hb.1.1, bool_not_xor_true ha.1.2 hb.1.2⟩,
        bool_not_xor_true ha.2 hb.2⟩
    · exact ⟨bool_not_xor_true ha.1 hb.1, bool_not_xor_true ha.2 hb.2⟩
    · exact ⟨bool_not_xor_true ha.1 hb.1, bool_not_xor_true ha.2 hb.2⟩
  smul_mem' c a ha := by
    rcases zmod2_eq_one_or_zero c with rfl | rfl
    · simp only [zero_smul, Set.mem_ofPred_eq]; fin_cases v <;> decide
    · simpa only [one_smul] using ha

private def sharedSinkPostPred (v : Fin 3) (x : Assignment 3) : Bool :=
  match v.val with
  | 0 => true
  | 1 => !x 0 && !x 2
  | _ => !x 0 && !x 1

private def sharedSinkPostSub (v : Fin 3) : LinearSubspace 3 where
  carrier := { w | sharedSinkPostPred v (zmodToVec w) = true }
  zero_mem' := by fin_cases v <;> decide
  add_mem' {a b} ha hb := by
    fin_cases v <;>
      dsimp only [Set.mem_ofPred_eq, sharedSinkPostPred] at ha hb ⊢
    · rfl
    · simp only [Bool.and_eq_true, zmodToVec_add] at ha hb ⊢
      exact ⟨bool_not_xor_true ha.1 hb.1, bool_not_xor_true ha.2 hb.2⟩
    · simp only [Bool.and_eq_true, zmodToVec_add] at ha hb ⊢
      exact ⟨bool_not_xor_true ha.1 hb.1, bool_not_xor_true ha.2 hb.2⟩
  smul_mem' c a ha := by
    rcases zmod2_eq_one_or_zero c with rfl | rfl
    · simp only [zero_smul, Set.mem_ofPred_eq]; fin_cases v <;> decide
    · simpa only [one_smul] using ha

private theorem sharedSink_pre_edge (u c : Fin 3) (b : Bool) (h : sharedSinkCE.child u b = c.val) :
    sharedSinkPreSub u ≤ sharedSinkPreSub c ∧
    vecZMod (sharedSinkCE.nodes u).query ∈ sharedSinkPreSub c := by
  refine ⟨?_, ?_⟩
  · rcases c with ⟨cv, hcv⟩
    fin_cases u <;> cases b <;>
      simp only [LinearBP.child, sharedSinkCE, sharedSinkNodes, Bool.false_eq_true, ↓reduceIte] at h
    all_goals
      first
      | (exfalso; omega)
      | (subst h
         intro w hw
         dsimp only [sharedSinkPreSub, SetLike.mem_coe, Submodule.mem_mk, AddSubmonoid.mem_mk,
           AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, sharedSinkPrePred] at hw ⊢
         simp only [Bool.and_eq_true] at hw ⊢
         exact ⟨hw.1.2, hw.2⟩)
  · have hall : ∀ (u' c' : Fin 3) (b' : Bool), sharedSinkCE.child u' b' = c'.val →
        sharedSinkPrePred c' (zmodToVec (vecZMod (sharedSinkCE.nodes u').query)) = true := by
      decide
    exact hall u c b h

private theorem sharedSink_post_edge (u c : Fin 3) (b : Bool) (h : sharedSinkCE.child u b = c.val) :
    sharedSinkPostSub c ≤ sharedSinkPostSub u := by
  rcases c with ⟨cv, hcv⟩
  fin_cases u <;> cases b <;>
    simp only [LinearBP.child, sharedSinkCE, sharedSinkNodes, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    first
    | (exfalso; omega)
    | (subst h
       intro _ _
       dsimp only [sharedSinkPostSub, SetLike.mem_coe, Submodule.mem_mk, AddSubmonoid.mem_mk,
         AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, sharedSinkPostPred]
       rfl)

private theorem sharedSink_pre_le_sub {v : Fin 3} : PreSubspace sharedSinkCE v.val ≤ sharedSinkPreSub v := by
  refine Submodule.span_le.mpr ?_
  rintro w ⟨u, b, _, hur, rfl⟩
  have hclt : sharedSinkCE.child u b < 3 := Nat.lt_of_le_of_lt hur.le_and_lt.1 v.isLt
  have h1 := (sharedSink_pre_edge u ⟨sharedSinkCE.child u b, hclt⟩ b rfl).2
  obtain ⟨p⟩ := hur
  have hmono : ∀ {a c : Nat} (_p : BPPath sharedSinkCE a c) (ha : a < 3) (hc : c < 3),
      sharedSinkPreSub ⟨a, ha⟩ ≤ sharedSinkPreSub ⟨c, hc⟩ := by
    intro a c p
    induction p with
    | nil _ _ => intro _ _; exact le_rfl
    | @cons x y _ hx bx hxy rest ih =>
        intro hx' hc
        have hy : y < 3 := Nat.lt_of_le_of_lt rest.start_le_end hc
        exact (sharedSink_pre_edge ⟨x, hx⟩ ⟨y, hy⟩ bx hxy).1.trans (ih hy hc)
  exact hmono p hclt v.isLt h1

private theorem sharedSink_post_le_sub {v : Fin 3} : PostSubspace sharedSinkCE v.val ≤ sharedSinkPostSub v := by
  refine Submodule.span_le.mpr ?_
  rintro w ⟨u, hru, rfl⟩
  have hqm : vecZMod (sharedSinkCE.nodes u).query ∈ sharedSinkPostSub u := by
    have hall : ∀ u' : Fin 3,
        sharedSinkPostPred u' (zmodToVec (vecZMod (sharedSinkCE.nodes u').query)) = true := by decide
    exact hall u
  obtain ⟨p⟩ := hru
  have hanti : ∀ {a c : Nat} (_p : BPPath sharedSinkCE a c) (ha : a < 3) (hc : c < 3),
      sharedSinkPostSub ⟨c, hc⟩ ≤ sharedSinkPostSub ⟨a, ha⟩ := by
    intro a c p
    induction p with
    | nil _ _ => intro _ _; exact le_rfl
    | @cons x y _ hx bx hxy rest ih =>
        intro hx' hc
        have hy : y < 3 := Nat.lt_of_le_of_lt rest.start_le_end hc
        exact (ih hy hc).trans (sharedSink_post_edge ⟨x, hx⟩ ⟨y, hy⟩ bx hxy)
  exact hanti p v.isLt u.isLt hqm

/-- `sharedSinkCE` is strongly read-once. -/
theorem sharedSinkCE_isStronglyReadOnce : IsStronglyReadOnce sharedSinkCE := by
  refine ⟨fun v _ => ?_, fun v _ => ?_⟩
  · fin_cases v <;> decide
  · refine le_bot_iff.mp ((inf_le_inf sharedSink_pre_le_sub sharedSink_post_le_sub).trans ?_)
    intro w ⟨hpre, hpost⟩
    dsimp only [sharedSinkPreSub, sharedSinkPostSub, SetLike.mem_coe, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hpre hpost
    have h0 : ∀ v' : Fin 3, ∀ a : Assignment 3,
        sharedSinkPrePred v' a = true → sharedSinkPostPred v' a = true → a = vecZero 3 := by decide
    have hz := h0 v (zmodToVec w) hpre hpost
    rw [← vecZMod_zmodToVec w, hz, vecZMod_zero]; rfl

/-- **Refutation of Sink-Exempted Fullness (`[P2-GPT22-E6]`):** `sharedSinkCE` is strongly
read-once yet fails `IsFullBP` at shared sink `3` (`span(e₀, e₁) ≠ span(e₀, e₂)`), whereas
`mkFullBP sharedSinkCE` restores `IsFullBP` and `IsDownstreamOrthogonal`. -/
theorem sharedSinkCE_not_full_and_repaired :
    ¬ IsFullBP sharedSinkCE ∧
    IsFullBP (mkFullBP sharedSinkCE) ∧
    IsDownstreamOrthogonal (mkFullBP sharedSinkCE) := by
  refine ⟨fun hfull => ?_, ?_, ?_⟩
  · let p1_tail : BPPath sharedSinkCE 1 3 :=
      BPPath.cons (P := sharedSinkCE) (u := 1) (w := 3) (v := 3) (by decide) false (by decide)
        (BPPath.nil (P := sharedSinkCE) 3 (by decide))
    let p1 : BPPath sharedSinkCE 0 3 :=
      BPPath.cons (P := sharedSinkCE) (u := 0) (w := 1) (v := 3) (by decide) false (by decide) p1_tail
    let p2_tail : BPPath sharedSinkCE 2 3 :=
      BPPath.cons (P := sharedSinkCE) (u := 2) (w := 3) (v := 3) (by decide) false (by decide)
        (BPPath.nil (P := sharedSinkCE) 3 (by decide))
    let p2 : BPPath sharedSinkCE 0 3 :=
      BPPath.cons (P := sharedSinkCE) (u := 0) (w := 2) (v := 3) (by decide) true (by decide) p2_tail
    have h1 := hfull 3 (by decide) ⟨p1⟩ p1
    have h2 := hfull 3 (by decide) ⟨p1⟩ p2
    have hmem : vecZMod (vecUnit 3 ⟨1, by decide⟩) ∈ p1.querySpan :=
      Submodule.subset_span ⟨vecUnit 3 ⟨1, by decide⟩, by decide, rfl⟩
    rw [h1, ← h2] at hmem
    let subNo1 : LinearSubspace 3 :=
      { carrier := { w | zmodToVec w ⟨1, by decide⟩ = false }
        zero_mem' := by decide
        add_mem' := fun {a b} ha hb => by
          dsimp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [zmodToVec_add, ha, hb]; rfl
        smul_mem' := fun c a ha => by
          rcases zmod2_eq_one_or_zero c with rfl | rfl
          · simp only [zero_smul, Set.mem_ofPred_eq]; decide
          · simpa only [one_smul] using ha }
    have hsub : p2.querySpan ≤ subNo1 := by
      refine Submodule.span_le.mpr ?_
      rintro w ⟨q, hq, rfl⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · have : zmodToVec (vecZMod (sharedSinkCE.nodes ⟨0, by decide⟩).query) ⟨1, by decide⟩ =
            false := by decide
        exact this
      · rcases List.mem_singleton.mp hq' with rfl
        have : zmodToVec (vecZMod (sharedSinkCE.nodes ⟨2, by decide⟩).query) ⟨1, by decide⟩ =
            false := by decide
        exact this
    have hbad : zmodToVec (vecZMod (vecUnit 3 ⟨1, by decide⟩)) ⟨1, by decide⟩ = false :=
      hsub hmem
    revert hbad; decide
  · exact (gpt22_lemma16_repaired_full_bp (Or.inr sharedSinkCE_isStronglyReadOnce)).2.1
  · exact (gpt22_lemma16_repaired_full_bp (Or.inr sharedSinkCE_isStronglyReadOnce)).2.2.2.2.2.2
      sharedSinkCE_isStronglyReadOnce

/-! ## Section 2: Average-Case Lower Bounds (`Claim 18`, `Theorem 17`, `Corollary 19`) -/

private theorem walshSignF_eq_boolSign {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    walshSignF ℚ (f x) = boolSign ℚ f x := rfl

private theorem diff_ind_eq_walsh {b₁ b₂ : Bool} :
    (if b₁ ≠ b₂ then (1 : ℚ) else 0) =
      (1 - walshSignF ℚ b₁ * walshSignF ℚ b₂) / 2 := by
  cases b₁ <;> cases b₂ <;> norm_num [walshSignF]

private theorem xor_walsh_eq_mul (b₁ b₂ : Bool) :
    walshSignF ℚ (xor b₁ b₂) = walshSignF ℚ b₁ * walshSignF ℚ b₂ := by
  cases b₁ <;> cases b₂ <;> norm_num [walshSignF]

private theorem coset_correlation_le {n d : Nat} {ε : ℚ} {f : Assignment n → Bool}
    (hExt : IsDirectionalAffineExtractor n d ε f)
    {V : LinearSubspace n} (hdimV : d ≤ subspaceDim V)
    {b₁ b₂ : Assignment n} (hne : b₁ ≠ b₂) :
    (2 ^ subspaceDim V : ℚ) * (1 - ε) / 2 ≤
      ∑ u : Assignment (subspaceDim V),
        (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
         then (1 : ℚ) else 0) := by
  have ha0 : vecXor b₁ b₂ ≠ vecZero n := fun hz => hne ((vecXor_eq_zero_iff _ _).mp hz)
  have hbias := hExt (vecXor b₁ b₂) ha0 V b₂ hdimV
  rw [affBias_eq_avg] at hbias
  have hcardV : (0 : ℚ) < (2 ^ subspaceDim V : ℚ) := by positivity
  have hsum_le : ∑ u : Assignment (subspaceDim V),
      walshSignF ℚ (dirDeriv (vecXor b₁ b₂) f (vecXor b₂ (subspaceEmbed V u))) ≤
      ε * (2 ^ subspaceDim V : ℚ) := by
    have h1 := (abs_le.mp hbias).2
    have hmul := mul_le_mul_of_nonneg_left h1 hcardV.le
    rw [← mul_assoc, mul_inv_cancel₀ hcardV.ne', one_mul, mul_comm] at hmul
    exact hmul
  have hderiv_eq : ∀ u : Assignment (subspaceDim V),
      dirDeriv (vecXor b₁ b₂) f (vecXor b₂ (subspaceEmbed V u)) =
      xor (f (vecXor (subspaceEmbed V u) b₁)) (f (vecXor (subspaceEmbed V u) b₂)) := by
    intro u
    have h1 : vecXor (vecXor b₂ (subspaceEmbed V u)) (vecXor b₁ b₂) =
        vecXor (subspaceEmbed V u) b₁ := by
      funext i; simp only [vecXor]
      cases b₁ i <;> cases b₂ i <;> cases subspaceEmbed V u i <;> rfl
    have h2 : vecXor b₂ (subspaceEmbed V u) = vecXor (subspaceEmbed V u) b₂ := vecXor_comm _ _
    dsimp only [dirDeriv]
    rw [h1, h2]
  have hsum_walsh : ∑ u : Assignment (subspaceDim V),
      walshSignF ℚ (f (vecXor (subspaceEmbed V u) b₁)) *
      walshSignF ℚ (f (vecXor (subspaceEmbed V u) b₂)) ≤ ε * (2 ^ subspaceDim V : ℚ) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)) hsum_le
    rw [hderiv_eq u, xor_walsh_eq_mul]
  have hrewrite : ∑ u : Assignment (subspaceDim V),
      (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
       then (1 : ℚ) else 0) =
      ((2 ^ subspaceDim V : ℚ) - ∑ u : Assignment (subspaceDim V),
        walshSignF ℚ (f (vecXor (subspaceEmbed V u) b₁)) *
        walshSignF ℚ (f (vecXor (subspaceEmbed V u) b₂))) / 2 := by
    rw [Finset.sum_congr rfl fun _ _ => diff_ind_eq_walsh]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, card_assignment, nsmul_eq_mul, mul_one]
    push_cast; rfl
  rw [hrewrite]
  linarith

/-- **Abstract `Claim 18` (`gpt22_claim18_coset_bundle`):**
On any bundle of `k = shifts.card ≥ 1` disjoint `d'`-dimensional cosets (`d ≤ d'`) where `g` takes
identical values on corresponding offsets `z ⊕ bᵢ` (`z ∈ V`), the number of inputs in the bundle
where `g` disagrees with a `(d, ε)`-directional affine extractor `f` satisfies both the exact
rational quadratic bound `max 0 (k * 2^{d'}/2 - wrong)^2 ≤ (k^2 * 2^{2d'}/4) * (ε + 1/k)` and the
`Real.sqrt` bound `(k * 2^{d'}/2) * (1 - √(ε + 1/k)) ≤ wrong`. -/
theorem gpt22_claim18_coset_bundle {n d : Nat} {ε : ℚ} {f g : Assignment n → Bool}
    (hExt : IsDirectionalAffineExtractor n d ε f) (hε0 : 0 ≤ ε)
    {V : LinearSubspace n} (hdimV : d ≤ subspaceDim V)
    (shifts : Finset (Assignment n)) (hk : 1 ≤ shifts.card)
    (_hDisjCoset : ∀ b₁ ∈ shifts, ∀ b₂ ∈ shifts, b₁ ≠ b₂ → vecZMod (vecXor b₁ b₂) ∉ V)
    (hSame : ∀ (z : Assignment n), vecZMod z ∈ V →
      ∀ b₁ ∈ shifts, ∀ b₂ ∈ shifts, g (vecXor z b₁) = g (vecXor z b₂)) :
    let wrong := ((Finset.univ : Finset (Assignment (subspaceDim V))) ×ˢ shifts).filter
      fun p => f (vecXor (subspaceEmbed V p.1) p.2) ≠ g (vecXor (subspaceEmbed V p.1) p.2)
    let k : ℚ := shifts.card
    let szV : ℚ := 2 ^ subspaceDim V
    ((max 0 (k * szV / 2 - wrong.card)) ^ 2 ≤ (k ^ 2 * szV ^ 2 / 4) * (ε + k⁻¹) ∧
      (wrong.card : ℚ) ≤ k * szV) ∧
    (k : ℝ) * (szV : ℝ) / 2 * (1 - Real.sqrt ((ε : ℝ) + (k : ℝ)⁻¹)) ≤ (wrong.card : ℝ) := by
  classical
  intro wrong k szV
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hk
  let sF : Assignment (subspaceDim V) → Finset (Assignment n) := fun u =>
    shifts.filter fun b => f (vecXor (subspaceEmbed V u) b) = false
  let sT : Assignment (subspaceDim V) → Finset (Assignment n) := fun u =>
    shifts.filter fun b => f (vecXor (subspaceEmbed V u) b) = true
  let mU : Assignment (subspaceDim V) → Nat := fun u => min (sF u).card (sT u).card
  have hpart : ∀ u, (sF u).card + (sT u).card = shifts.card := by
    intro u
    have hdis : Disjoint (sF u) (sT u) := Finset.disjoint_filter.mpr fun b _ h1 h2 => by
      rw [h1] at h2; cases h2
    have hun : sF u ∪ sT u = shifts := by
      ext b; simp only [Finset.mem_union, Finset.mem_filter, sF, sT]
      cases f (vecXor (subspaceEmbed V u) b) <;> simp
    rw [← Finset.card_union_of_disjoint hdis, hun]
  have hmU_le_half : ∀ u, 2 * mU u ≤ shifts.card := by
    intro u; have := hpart u; dsimp only [mU]; omega
  let mSum : Nat := ∑ u : Assignment (subspaceDim V), mU u
  have hmSum_le_half : (2 : ℚ) * mSum ≤ k * szV := by
    have h1 : 2 * mSum ≤ ∑ _u : Assignment (subspaceDim V), shifts.card := by
      dsimp only [mSum]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ => hmU_le_half u
    rw [Finset.sum_const, Finset.card_univ, card_assignment, smul_eq_mul] at h1
    have hq : ((2 * mSum : Nat) : ℚ) ≤ ((2 ^ subspaceDim V * shifts.card : Nat) : ℚ) := by
      exact_mod_cast h1
    push_cast at hq
    dsimp only [k, szV]
    linarith only [hq]
  have hmSum_le_wrong : mSum ≤ wrong.card := by
    have hinj_wrong : ∀ u : Assignment (subspaceDim V), mU u ≤
        (shifts.filter fun b =>
          f (vecXor (subspaceEmbed V u) b) ≠ g (vecXor (subspaceEmbed V u) b)).card := by
      intro u
      cases hg : g (vecXor (subspaceEmbed V u) b₀) with
      | false =>
          refine le_trans (min_le_right _ _) (Finset.card_le_card fun b hb => ?_)
          simp only [Finset.mem_filter, sT] at hb ⊢
          refine ⟨hb.1, ?_⟩
          rw [hSame (subspaceEmbed V u) (vecZMod_subspaceEmbed_mem V u) b hb.1 b₀ hb₀, hg, hb.2]
          decide
      | true =>
          refine le_trans (min_le_left _ _) (Finset.card_le_card fun b hb => ?_)
          simp only [Finset.mem_filter, sF] at hb ⊢
          refine ⟨hb.1, ?_⟩
          rw [hSame (subspaceEmbed V u) (vecZMod_subspaceEmbed_mem V u) b hb.1 b₀ hb₀, hg, hb.2]
          decide
    have hwrong_eq : wrong.card = ∑ u : Assignment (subspaceDim V),
        (shifts.filter fun b =>
          f (vecXor (subspaceEmbed V u) b) ≠ g (vecXor (subspaceEmbed V u) b)).card := by
      dsimp only [wrong]
      simp only [Finset.card_filter, Finset.sum_product]
    rw [hwrong_eq]
    exact Finset.sum_le_sum fun u _ => hinj_wrong u
  have hwrong_le_total : wrong.card ≤ shifts.card * 2 ^ subspaceDim V := by
    have h1 : wrong.card ≤ (Finset.univ ×ˢ shifts : Finset _).card := Finset.card_filter_le _ _
    rw [Finset.card_product, Finset.card_univ, card_assignment, mul_comm] at h1
    exact h1
  let E : ℚ := ∑ u : Assignment (subspaceDim V),
    ∑ b₁ ∈ shifts, ∑ b₂ ∈ shifts,
      (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂) then (1 : ℚ) else 0)
  have hE_upper : E ≤ 2 * k * (mSum : ℚ) - 2 * (mSum : ℚ) ^ 2 / szV := by
    have hrow : ∀ u : Assignment (subspaceDim V),
        ∑ b₁ ∈ shifts, ∑ b₂ ∈ shifts,
          (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
           then (1 : ℚ) else 0) =
          2 * (mU u : ℚ) * (k - (mU u : ℚ)) := by
      intro u
      have hpF := Finset.sum_filter_add_sum_filter_not shifts
        (fun b => f (vecXor (subspaceEmbed V u) b) = false)
        (fun b₁ => ∑ b₂ ∈ shifts,
          if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
          then (1 : ℚ) else 0)
      have hF : ∀ b₁ ∈ sF u, ∑ b₂ ∈ shifts,
          (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
           then (1 : ℚ) else 0) = ((sT u).card : ℚ) := by
        intro b₁ hb₁
        rw [Finset.mem_filter] at hb₁
        have heq : ∑ b₂ ∈ shifts,
            (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
             then (1 : ℚ) else 0) =
            ∑ b₂ ∈ shifts, (if f (vecXor (subspaceEmbed V u) b₂) = true then (1 : ℚ) else 0) := by
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [hb₁.2]; cases f (vecXor (subspaceEmbed V u) b₂) <;> simp
        rw [heq, Finset.sum_boole]
      have hT : ∀ b₁ ∈ shifts.filter (fun b => ¬ f (vecXor (subspaceEmbed V u) b) = false),
          ∑ b₂ ∈ shifts,
            (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
             then (1 : ℚ) else 0) = ((sF u).card : ℚ) := by
        intro b₁ hb₁
        rw [Finset.mem_filter] at hb₁
        have hbt : f (vecXor (subspaceEmbed V u) b₁) = true := by
          cases h : f (vecXor (subspaceEmbed V u) b₁)
          · exact False.elim (hb₁.2 h)
          · rfl
        have heq : ∑ b₂ ∈ shifts,
            (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
             then (1 : ℚ) else 0) =
            ∑ b₂ ∈ shifts, (if f (vecXor (subspaceEmbed V u) b₂) = false then (1 : ℚ) else 0) := by
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [hbt]; cases f (vecXor (subspaceEmbed V u) b₂) <;> simp
        rw [heq, Finset.sum_boole]
      have hsF_sum := Finset.sum_congr rfl hF
      have hsT_sum := Finset.sum_congr rfl hT
      have hsT_card : (shifts.filter (fun b => ¬ f (vecXor (subspaceEmbed V u) b) = false)).card =
          (sT u).card := by
        congr 1; ext b; simp [sT]
      rw [← hpF, show shifts.filter (fun b => f (vecXor (subspaceEmbed V u) b) = false) = sF u
        from rfl, hsF_sum, hsT_sum, Finset.sum_const, Finset.sum_const, hsT_card,
        nsmul_eq_mul, nsmul_eq_mul]
      have hpt := hpart u
      have hsum_k : ((sF u).card + (sT u).card : ℚ) = k := by
        have : ((sF u).card + (sT u).card : ℚ) = (shifts.card : ℚ) := by exact_mod_cast hpt
        exact this
      have hle : mU u = (sF u).card ∧ ((sT u).card : ℚ) = k - (mU u : ℚ) ∨
          mU u = (sT u).card ∧ ((sF u).card : ℚ) = k - (mU u : ℚ) := by
        dsimp only [mU]
        by_cases hcmp : (sF u).card ≤ (sT u).card
        · left; rw [min_eq_left hcmp]; refine ⟨rfl, ?_⟩; linarith
        · right; rw [min_eq_right (le_of_not_ge hcmp)]; refine ⟨rfl, ?_⟩; linarith
      rcases hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, h2]; ring
      · rw [← h1, h2]; ring
    have hsum_mU : (mSum : ℚ) = ∑ u : Assignment (subspaceDim V), (mU u : ℚ) := by
      dsimp only [mSum]; exact Nat.cast_sum _ _
    have hE_eq : E = 2 * k * (mSum : ℚ) - 2 * ∑ u : Assignment (subspaceDim V), (mU u : ℚ) ^ 2 := by
      dsimp only [E]
      rw [Finset.sum_congr rfl fun u _ => hrow u]
      have h2 : ∑ u : Assignment (subspaceDim V), 2 * (mU u : ℚ) * (k - (mU u : ℚ)) =
          ∑ u : Assignment (subspaceDim V), (2 * k * (mU u : ℚ) - 2 * (mU u : ℚ) ^ 2) :=
        Finset.sum_congr rfl fun u _ => by ring
      rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hsum_mU]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Assignment (subspaceDim V)))
      (fun u => (mU u : ℚ)) (fun _ => (1 : ℚ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, card_assignment,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hcs
    have hszV_pos : (0 : ℚ) < szV := by positivity
    have hdiv : (mSum : ℚ) ^ 2 / szV ≤ ∑ u : Assignment (subspaceDim V), (mU u : ℚ) ^ 2 := by
      rw [div_le_iff₀ hszV_pos, hsum_mU]
      have hszV_eq : szV = (2 : ℚ) ^ subspaceDim V := rfl
      rw [hszV_eq]
      exact hcs
    have hmul2 : 2 * ((mSum : ℚ) ^ 2 / szV) = 2 * (mSum : ℚ) ^ 2 / szV :=
      (mul_div_assoc 2 ((mSum : ℚ) ^ 2) szV).symm
    linarith only [hE_eq, hdiv, hmul2]
  have hE_lower : k * (k - 1) * szV / 2 * (1 - ε) ≤ E := by
    have hswap1 : E = ∑ b₁ ∈ shifts, ∑ b₂ ∈ shifts,
        ∑ u : Assignment (subspaceDim V),
          (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
           then (1 : ℚ) else 0) := by
      dsimp only [E]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
    rw [hswap1]
    have hpair_ge : ∀ b₁ ∈ shifts, ∑ b₂ ∈ shifts,
        ∑ u : Assignment (subspaceDim V),
          (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
           then (1 : ℚ) else 0) ≥
        (k - 1) * (szV * (1 - ε) / 2) := by
      intro b₁ _
      calc (k - 1) * (szV * (1 - ε) / 2)
          = ∑ b₂ ∈ shifts.erase b₁, (szV * (1 - ε) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hmem : b₁ ∈ shifts := ‹_›
            have hc : ((shifts.erase b₁).card : ℚ) = k - 1 := by
              rw [Finset.card_erase_of_mem hmem, Nat.cast_sub hk]; simp [k]
            rw [hc]
        _ ≤ ∑ b₂ ∈ shifts.erase b₁, ∑ u : Assignment (subspaceDim V),
              (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
               then (1 : ℚ) else 0) := by
            refine Finset.sum_le_sum fun b₂ hb₂ => ?_
            exact coset_correlation_le hExt hdimV (Finset.ne_of_mem_erase hb₂).symm
        _ ≤ ∑ b₂ ∈ shifts, ∑ u : Assignment (subspaceDim V),
              (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
               then (1 : ℚ) else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => ?_
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc k * (k - 1) * szV / 2 * (1 - ε)
        = ∑ _b₁ ∈ shifts, ((k - 1) * (szV * (1 - ε) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [k]; ring
      _ ≤ ∑ b₁ ∈ shifts, ∑ b₂ ∈ shifts, ∑ u : Assignment (subspaceDim V),
            (if f (vecXor (subspaceEmbed V u) b₁) ≠ f (vecXor (subspaceEmbed V u) b₂)
             then (1 : ℚ) else 0) := Finset.sum_le_sum hpair_ge
  have hk_pos : (0 : ℚ) < k := by dsimp only [k]; exact_mod_cast hk
  have hszV_pos : (0 : ℚ) < szV := by positivity
  have hsq_mSum : (k * szV / 2 - mSum) ^ 2 ≤ (k ^ 2 * szV ^ 2 / 4) * (ε + k⁻¹) := by
    have hcomb : k * (k - 1) * szV / 2 * (1 - ε) ≤ 2 * k * (mSum : ℚ) - 2 * (mSum : ℚ) ^ 2 / szV :=
      hE_lower.trans hE_upper
    have hmul : k * (k - 1) * szV ^ 2 * (1 - ε) / 4 ≤ k * szV * (mSum : ℚ) - (mSum : ℚ) ^ 2 := by
      have h' := mul_le_mul_of_nonneg_right hcomb hszV_pos.le
      have hdiv : (2 * k * (mSum : ℚ) - 2 * (mSum : ℚ) ^ 2 / szV) * szV / 2 =
          k * szV * (mSum : ℚ) - (mSum : ℚ) ^ 2 := by
        field_simp [hszV_pos.ne']
      nlinarith
    have hdiff : (k * szV / 2 - (mSum : ℚ)) ^ 2 ≤
        k ^ 2 * szV ^ 2 / 4 - k * (k - 1) * szV ^ 2 * (1 - ε) / 4 := by
      nlinarith
    have hid : k ^ 2 * szV ^ 2 / 4 - k * (k - 1) * szV ^ 2 * (1 - ε) / 4 =
        (k ^ 2 * szV ^ 2 / 4) * (ε + (1 - ε) * k⁻¹) := by
      field_simp [hk_pos.ne']
      ring
    have hεk : (k ^ 2 * szV ^ 2 / 4) * (ε + (1 - ε) * k⁻¹) ≤
        (k ^ 2 * szV ^ 2 / 4) * (ε + k⁻¹) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : (1 - ε) * k⁻¹ ≤ 1 * k⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hk_pos.le)
      linarith
    exact hdiff.trans (hid ▸ hεk)
  have hq_bound : (max 0 (k * szV / 2 - (wrong.card : ℚ))) ^ 2 ≤
      (k ^ 2 * szV ^ 2 / 4) * (ε + k⁻¹) := by
    by_cases hhalf : (wrong.card : ℚ) ≤ k * szV / 2
    · have hgap : 0 ≤ k * szV / 2 - (wrong.card : ℚ) := by linarith
      rw [max_eq_right hgap]
      have hgap_le : k * szV / 2 - (wrong.card : ℚ) ≤ k * szV / 2 - (mSum : ℚ) := by
        have : (mSum : ℚ) ≤ (wrong.card : ℚ) := by exact_mod_cast hmSum_le_wrong
        linarith
      exact (pow_le_pow_left₀ hgap hgap_le 2).trans hsq_mSum
    · have hgap_neg : k * szV / 2 - (wrong.card : ℚ) ≤ 0 := by linarith
      rw [max_eq_left hgap_neg, sq, zero_mul]
      exact mul_nonneg (by positivity) (add_nonneg hε0 (inv_nonneg.mpr hk_pos.le))
  have hwrong_le_q : (wrong.card : ℚ) ≤ k * szV := by
    have : (wrong.card : ℚ) ≤ (shifts.card : ℚ) * (2 ^ subspaceDim V : ℚ) := by
      exact_mod_cast hwrong_le_total
    exact this
  refine ⟨⟨hq_bound, hwrong_le_q⟩, ?_⟩
  have hq_r : ((max 0 (k * szV / 2 - (wrong.card : ℚ)) : ℚ) : ℝ) ^ 2 ≤
      (((k ^ 2 * szV ^ 2 / 4) * (ε + k⁻¹) : ℚ) : ℝ) := by exact_mod_cast hq_bound
  have hsqrt := Real.sqrt_le_sqrt hq_r
  have hmax_nn : (0 : ℝ) ≤ ((max 0 (k * szV / 2 - (wrong.card : ℚ)) : ℚ) : ℝ) := by
    exact_mod_cast le_max_left 0 (k * szV / 2 - (wrong.card : ℚ))
  rw [Real.sqrt_sq hmax_nn] at hsqrt
  have hprod : ((k ^ 2 * szV ^ 2 / 4) * (ε + k⁻¹) : ℝ) =
      (((k : ℝ) * (szV : ℝ) / 2) ^ 2) * ((ε : ℝ) + (k : ℝ)⁻¹) := by
    push_cast; ring
  have hcast : (((k ^ 2 * szV ^ 2 / 4) * (ε + k⁻¹) : ℚ) : ℝ) =
      (((k : ℝ) * (szV : ℝ) / 2) ^ 2) * ((ε : ℝ) + (k : ℝ)⁻¹) := by
    push_cast; ring
  rw [hcast, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk_pos.le
                     have hs0 : (0 : ℝ) ≤ szV := by exact_mod_cast hszV_pos.le
                     positivity)] at hsqrt
  have hle_max : (k : ℝ) * (szV : ℝ) / 2 - (wrong.card : ℝ) ≤
      ((max 0 (k * szV / 2 - (wrong.card : ℚ)) : ℚ) : ℝ) := by
    exact_mod_cast le_max_right (0 : ℚ) (k * szV / 2 - (wrong.card : ℚ))
  have hle_tot := hle_max.trans hsqrt
  linarith only [hle_tot]

/-- Fractional Hamming distance `Pr_x[f(x) ≠ g(x)]` between two Boolean functions on `n` bits. -/
noncomputable def fnDist {n : Nat} (f g : Assignment n → Bool) : ℚ :=
  ((Finset.univ.filter fun x : Assignment n => f x ≠ g x).card : ℚ) / (2 ^ n : ℚ)

/-- **Refutation of `Theorem 17` Without the `s = 0` Lower Guard (`[F-GPT22-3]`):**
On `n = 2`, `f(x₀, x₁) = x₀ && x₁` is a `(2, 0)`-directional affine extractor, and the
constant-`false` program `P` has `numInner = 0`, `IsStronglyReadOnce P`, `2 * P.numInner = 0 ≤ 0`,
yet `fnDist f P.eval = 1 / 4 < 1 / 2 = (1 - √(2 * 0)) / 2`. Using `max 1 (2 * P.numInner)`
instead of `2 * P.numInner` rejects `ε = 0, d = n` (`1 ≤ 0 * 1` is false). -/
theorem s0_and2_counterexample :
    let f : Assignment 2 → Bool := fun x => x ⟨0, by decide⟩ && x ⟨1, by decide⟩
    let P : LinearBP 2 :=
      { numInner := 0, numSinks := 1, nonempty := by decide
        nodes := fun i => Fin.elim0 i, sinkLabel := fun _ => false
        child0_gt := fun i => Fin.elim0 i, child0_lt := fun i => Fin.elim0 i
        child1_gt := fun i => Fin.elim0 i, child1_lt := fun i => Fin.elim0 i }
    IsDirectionalAffineExtractor 2 2 0 f ∧
    IsStronglyReadOnce P ∧
    (2 * P.numInner : ℚ) ≤ 0 * (2 ^ (2 - 2) : ℚ) ∧
    fnDist f P.eval = 1 / 4 ∧
    fnDist f P.eval < (1 : ℚ) / 2 := by
  let f : Assignment 2 → Bool := fun x => x ⟨0, by decide⟩ && x ⟨1, by decide⟩
  let P : LinearBP 2 :=
    { numInner := 0, numSinks := 1, nonempty := by decide
      nodes := fun i => Fin.elim0 i, sinkLabel := fun _ => false
      child0_gt := fun i => Fin.elim0 i, child0_lt := fun i => Fin.elim0 i
      child1_gt := fun i => Fin.elim0 i, child1_lt := fun i => Fin.elim0 i }
  refine ⟨?_, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, by norm_num [P], ?_, ?_⟩
  · intro a ha V s₀ hdim
    have hdim_eq : subspaceDim V = 2 := le_antisymm (subspaceDim_le_dim V) hdim
    have hVtop : V = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [show Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 from Module.finrank_fin_fun _]; exact hdim_eq)
    have hembed : Function.Bijective (subspaceEmbed V) := by
      refine ⟨subspaceEmbed_injective V, fun x => ?_⟩
      have hxV : vecZMod x ∈ V := by rw [hVtop]; trivial
      exact (mem_subspace_iff_exists_subspaceEmbed V x).mp hxV
    let eV := Equiv.ofBijective (subspaceEmbed V) hembed
    have hsum_all : ∑ u : Assignment (subspaceDim V),
        boolSign ℚ (dirDeriv a f) (vecXor s₀ (subspaceEmbed V u)) =
        ∑ y : Assignment 2, boolSign ℚ (dirDeriv a f) y := by
      let eqv : Assignment (subspaceDim V) ≃ Assignment 2 :=
        { toFun := fun u => vecXor s₀ (eV u)
          invFun := fun y => eV.symm (vecXor s₀ y)
          left_inv := fun u => by
            dsimp only
            rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]
            exact eV.left_inv u
          right_inv := fun y => by
            dsimp only
            rw [eV.apply_symm_apply, ← vecXor_assoc, vecXor_self, vecXor_zero_left] }
      exact Fintype.sum_equiv eqv _ (fun y => boolSign ℚ (dirDeriv a f) y) fun _ => rfl
    rw [affBias_eq_avg, hsum_all, hdim_eq]
    have ha_cases : a ≠ vecZero 2 := ha
    have ha_enum : a = (fun i => decide (i.val = 0)) ∨ a = (fun i => decide (i.val = 1)) ∨
        a = (fun _ => true) := by
      by_cases h0 : a ⟨0, by decide⟩ <;> by_cases h1 : a ⟨1, by decide⟩
      · right; right; ext i
        fin_cases i
        · exact h0
        · exact h1
      · left; ext i
        fin_cases i
        · exact h0
        · exact Bool.eq_false_iff.mpr h1
      · right; left; ext i
        fin_cases i
        · exact Bool.eq_false_iff.mpr h0
        · exact h1
      · exfalso; apply ha_cases; ext i
        fin_cases i
        · exact Bool.eq_false_iff.mpr h0
        · exact Bool.eq_false_iff.mpr h1
    have hsum2 : ∀ g : Assignment 2 → ℚ, ∑ y : Assignment 2, g y =
        g (fun _ => false) + g (fun i => decide (i.val = 0)) +
          g (fun i => decide (i.val = 1)) + g (fun _ => true) := by
      intro g
      let pi2 : Assignment 2 ≃ Bool × Bool :=
        { toFun := fun y => (y ⟨0, by decide⟩, y ⟨1, by decide⟩)
          invFun := fun pr i => if i.val = 0 then pr.1 else pr.2
          left_inv := fun y => by ext i; fin_cases i <;> rfl
          right_inv := fun pr => by cases pr; rfl }
      rw [Fintype.sum_equiv pi2 _ (fun pr => g (pi2.symm pr)) (fun _ => by simp)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      have hf : pi2.symm (false, false) = fun _ => false := by
        ext i; fin_cases i <;> rfl
      have h10 : pi2.symm (true, false) = fun i => decide (i.val = 0) := by
        ext i; fin_cases i <;> rfl
      have h01 : pi2.symm (false, true) = fun i => decide (i.val = 1) := by
        ext i; fin_cases i <;> rfl
      have ht : pi2.symm (true, true) = fun _ => true := by
        ext i; fin_cases i <;> rfl
      rw [hf, h10, h01, ht]
      ring
    have hzero : ∑ y : Assignment 2, boolSign ℚ (dirDeriv a f) y = 0 := by
      rw [hsum2]
      rcases ha_enum with rfl | rfl | rfl <;>
        (simp only [dirDeriv, boolSign, walshSignF, f, vecXor]; norm_num)
    rw [hzero, mul_zero, abs_zero]
  · have hP : ∀ x : Assignment 2, P.eval x = false := fun x => by
      dsimp only [LinearBP.eval]; rw [LinearBP.evalAt_sink]; rfl
    have hcard : (Finset.univ.filter fun x : Assignment 2 => f x ≠ P.eval x).card = 1 := by
      have hflt : (Finset.univ.filter fun x : Assignment 2 => f x ≠ P.eval x) =
          {fun _ => true} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hP, ne_eq,
          f]
        constructor
        · intro hx
          ext i; fin_cases i <;> by_contra hf <;> simp_all
        · rintro rfl; decide
      rw [hflt, Finset.card_singleton]
    dsimp only [fnDist]
    rw [hcard]; norm_num
  · have : fnDist f P.eval = 1 / 4 := by
      have hP : ∀ x : Assignment 2, P.eval x = false := fun x => by
        dsimp only [LinearBP.eval]; rw [LinearBP.evalAt_sink]; rfl
      have hflt : (Finset.univ.filter fun x : Assignment 2 => f x ≠ P.eval x) =
          {fun _ => true} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hP, ne_eq,
          f]
        constructor
        · intro hx; ext i; fin_cases i <;> by_contra hf <;> simp_all
        · rintro rfl; decide
      dsimp only [fnDist]; rw [hflt, Finset.card_singleton]; norm_num
    linarith

private theorem exists_subspace_le_of_le_dim {n : Nat} :
    ∀ (d : Nat) (R : LinearSubspace n), d ≤ subspaceDim R →
      ∃ V : LinearSubspace n, V ≤ R ∧ subspaceDim V = d
  | 0, _, _ => ⟨⊥, bot_le, finrank_bot _ _⟩
  | d + 1, R, hd => by
      obtain ⟨V, hVR, hdimV⟩ := exists_subspace_le_of_le_dim d R (by omega)
      have hne : V ≠ R := fun heq => by subst heq; omega
      have hex : ∃ w ∈ R, w ∉ V := by
        by_contra hnone
        exact hne (le_antisymm hVR fun z hz => by by_contra hzV; exact hnone ⟨z, hz, hzV⟩)
      obtain ⟨w, hwR, hwV⟩ := hex
      refine ⟨V ⊔ Submodule.span (ZMod 2) {w},
        sup_le hVR (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwR)), ?_⟩
      rw [subspaceDim_sup_singleton V hwV, hdimV]

private theorem exists_split_subspace {n : Nat} (d : Nat) (R : LinearSubspace n)
    (hd : d ≤ subspaceDim R) :
    ∃ V W : LinearSubspace n, V ≤ R ∧ W ≤ R ∧ V ⊓ W = ⊥ ∧ V ⊔ W = R ∧ subspaceDim V = d := by
  obtain ⟨V, hVR, hdimV⟩ := exists_subspace_le_of_le_dim d R hd
  let V' : Submodule (ZMod 2) R := V.comap R.subtype
  obtain ⟨W', hCompl⟩ := V'.exists_isCompl
  let W : LinearSubspace n := W'.map R.subtype
  refine ⟨V, W, hVR, Submodule.map_subtype_le R W', ?_, ?_, hdimV⟩
  · rw [eq_bot_iff]
    rintro z ⟨hzV, hzW⟩
    obtain ⟨⟨r, hr⟩, hrW', rfl⟩ := Submodule.mem_map.mp hzW
    have hmem : (⟨r, hr⟩ : R) ∈ V' ⊓ W' := ⟨hzV, hrW'⟩
    rw [hCompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hr0 : r = 0 := congrArg Subtype.val hmem
    simp [hr0]
  · refine le_antisymm (sup_le hVR (Submodule.map_subtype_le R W')) fun z hzR => ?_
    have htop : (⟨z, hzR⟩ : R) ∈ V' ⊔ W' := by rw [hCompl.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨⟨v, hv⟩, hv', ⟨w, hw⟩, hw', heq⟩
    have hzeq : z = v + w := (congrArg Subtype.val heq).symm
    rw [hzeq]
    exact Submodule.add_mem_sup hv' (Submodule.mem_map.mpr ⟨⟨w, hw⟩, hw', rfl⟩)

private theorem bpPath_cons_querySpan {n : Nat} {P' : LinearBP n} {a mid w : Nat}
    (ha : a < P'.numInner) (br : Bool) (hc : P'.child ⟨a, ha⟩ br = mid)
    (rest : BPPath P' mid w) :
    (BPPath.cons ha br hc rest).querySpan =
      Submodule.span (ZMod 2) {vecZMod (P'.nodes ⟨a, ha⟩).query} ⊔ rest.querySpan := by
  dsimp only [BPPath.querySpan, BPPath.queries]
  have hs : { z | ∃ r ∈ (P'.nodes ⟨a, ha⟩).query :: rest.queries, z = vecZMod r } =
      {vecZMod (P'.nodes ⟨a, ha⟩).query} ∪ { z | ∃ r ∈ rest.queries, z = vecZMod r } := by
    ext z; simp [eq_comm]
  rw [hs, Submodule.span_union]

private theorem bpPath_snoc_decomp {n : Nat} {P' : LinearBP n} :
    ∀ {u w : Nat} (q : BPPath P' u w) (k : Nat), q.length = k + 1 →
      ∃ (mid : Nat) (hmid : mid < P'.numInner) (br : Bool) (_hch : P'.child ⟨mid, hmid⟩ br = w)
        (pref : BPPath P' u mid), pref.length = k ∧
        q.querySpan = pref.querySpan ⊔
          Submodule.span (ZMod 2) {vecZMod (P'.nodes ⟨mid, hmid⟩).query}
  | _, _, .nil _ _, _, h => by simp [BPPath.length] at h
  | _, _, .cons ha br hc rest, k, hlen => by
      cases rest with
      | nil _ _ =>
          simp [BPPath.length] at hlen
          subst hlen
          refine ⟨_, ha, br, hc, .nil _ (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)), rfl, ?_⟩
          simp only [BPPath.querySpan, BPPath.queries]
          ext z; simp [Submodule.mem_span_singleton]
      | cons h2 b2 c2 r2 =>
          rw [BPPath.length] at hlen
          cases k with
          | zero => simp [BPPath.length] at hlen
          | succ k' =>
              obtain ⟨m, hm, bm, cm, pref, hpl, hsp⟩ :=
                bpPath_snoc_decomp (.cons h2 b2 c2 r2) k' (Nat.succ.inj hlen)
              refine ⟨m, hm, bm, cm, .cons ha br hc pref, by simp [BPPath.length, hpl], ?_⟩
              rw [bpPath_cons_querySpan, hsp, bpPath_cons_querySpan, sup_assoc]

private theorem full_bp_path_dim_eq_length_snoc {n : Nat} {P' : LinearBP n}
    (hFull : IsFullBP P') (hw : IsWeaklyReadOnce P') :
    ∀ k {v : Nat} (p : BPPath P' 0 v), p.length = k → subspaceDim (PreSubspace P' v) = k := by
  intro k
  induction k with
  | zero =>
      intro v p hp0
      cases p with
      | nil _ _ =>
          have h0 : PreSubspace P' 0 = ⊥ := by
            rw [← hFull 0 P'.nonempty (.refl P' P'.nonempty) (.nil 0 P'.nonempty)]
            ext z; simp [BPPath.querySpan, BPPath.queries]
          dsimp only [subspaceDim]; rw [h0, finrank_bot]
      | cons _ _ _ rest => simp [BPPath.length] at hp0
  | succ k ih =>
      intro v p hpk
      obtain ⟨mid, hmid, br, hch, pref, hpl, hsp⟩ := bpPath_snoc_decomp p k hpk
      have hdim_mid := ih pref hpl
      have hpre_mid : pref.querySpan = PreSubspace P' mid :=
        hFull mid (Nat.lt_of_lt_of_le hmid (Nat.le_add_right _ _)) ⟨pref⟩ pref
      have hpre_v : p.querySpan = PreSubspace P' v := hFull v p.end_lt ⟨p⟩ p
      have hnot : vecZMod (P'.nodes ⟨mid, hmid⟩).query ∉ PreSubspace P' mid :=
        hw ⟨mid, hmid⟩ ⟨pref⟩
      rw [← hpre_v, hsp, hpre_mid, subspaceDim_sup_singleton _ hnot, hdim_mid]

private theorem full_bp_path_dim_eq_length {n : Nat} {P' : LinearBP n}
    (hFull : IsFullBP P') (hw : IsWeaklyReadOnce P') {v : Nat} (p : BPPath P' 0 v) :
    subspaceDim (PreSubspace P' v) = p.length :=
  full_bp_path_dim_eq_length_snoc hFull hw p.length p rfl

private theorem bpPath_accepts_eq_of_edges_eq {n : Nat} {P : LinearBP n} :
    ∀ {u v₁ v₂ : Nat} (p₁ : BPPath P u v₁) (p₂ : BPPath P u v₂),
      p₁.edges = p₂.edges → ∀ x : Assignment n, p₁.accepts x = p₂.accepts x
  | _, _, _, .nil _ _, .nil _ _, _, _ => rfl
  | _, _, _, .nil _ _, .cons _ _ _ _, h, _ => by cases h
  | _, _, _, .cons _ _ _ _, .nil _ _, h, _ => by cases h
  | _, _, _, .cons hu₁ b₁ hc₁ rest₁, .cons hu₂ b₂ hc₂ rest₂, heq, x => by
      dsimp only [BPPath.edges] at heq
      obtain ⟨hb, hr⟩ := List.cons.inj heq
      have hbeq : b₁ = b₂ := (Prod.ext_iff.mp hb).2
      subst hbeq
      have hce : P.child ⟨_, hu₁⟩ b₁ = P.child ⟨_, hu₂⟩ b₁ := rfl
      have hw : _ = _ := hc₁.symm.trans (hce.trans hc₂)
      subst hw
      simp only [BPPath.accepts]
      rw [bpPath_accepts_eq_of_edges_eq rest₁ rest₂ hr x]

/-- **Repaired `Theorem 17` (`gpt22_thm17_strongly_ro_average_case_lb`):**
Let `f` be a `(d, ε)`-directional affine extractor on `n` bits (`d ≤ n`) and let `P : LinearBP n`
be any strongly read-once linear branching program satisfying the `[F-GPT22-3]` guard
`(max 1 (2 * P.numInner) : ℚ) ≤ ε * (2 ^ (n - d) : ℚ)`. Then `P.eval` has distance at least
`(1 - √(2ε)) / 2` from `f` (in both the exact pure-`ℚ` squared form `max 0 (1 - 2*dist)^2 ≤ 2ε`
and the real `Real.sqrt` form `(1 - Real.sqrt (2ε)) / 2 ≤ dist`). -/
theorem gpt22_thm17_strongly_ro_average_case_lb {n d : Nat} {ε : ℚ}
    {f : Assignment n → Bool} {P : LinearBP n}
    (hdn : d ≤ n) (hExt : IsDirectionalAffineExtractor n d ε f)
    (hs : IsStronglyReadOnce P)
    (hSize : (max 1 (2 * P.numInner) : ℚ) ≤ ε * (2 ^ (n - d) : ℚ)) :
    (max 0 (1 - 2 * fnDist f P.eval) ^ 2 ≤ 2 * ε) ∧
    ((1 - Real.sqrt (2 * (ε : ℝ))) / 2 ≤ (fnDist f P.eval : ℝ)) := by
  classical
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    push Not at hneg
    have hSize' : max (1 : ℚ) (2 * (P.numInner : ℚ)) ≤ ε * (2 ^ (n - d) : ℚ) := hSize
    have hmax : (1 : ℚ) ≤ max 1 (2 * (P.numInner : ℚ)) := le_max_left _ _
    have hmul : ε * (2 ^ (n - d) : ℚ) < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    linarith only [hSize', hmax, hmul]
  have hL16 := gpt22_lemma16_repaired_full_bp (Or.inr hs)
  let P' : LinearBP n := mkFullBP P
  have hComp : P'.ComputesFn P.eval := hL16.1
  have hFull : IsFullBP P' := hL16.2.1
  have hAntiBound := hL16.2.2.2.2.1
  have hwP' : IsWeaklyReadOnce P' := hL16.2.2.2.2.2.1 (isStronglyReadOnce_to_weaklyReadOnce hs)
  have hDown : IsDownstreamOrthogonal P' := hL16.2.2.2.2.2.2 hs
  let cut (x : Assignment n) := tracePrefixBounded P' (n - d) 0 P'.nonempty x
  let cutVertex (x : Assignment n) : Nat := (cut x).1
  let cutPath (x : Assignment n) : BPPath P' 0 (cutVertex x) := (cut x).2.1
  have hcast_len : ∀ {a b : Nat} (h : a = b) (p : BPPath P' 0 a), (h ▸ p).length = p.length := by
    rintro a _ rfl p; rfl
  have hcast_acc : ∀ {a b : Nat} (h : a = b) (p : BPPath P' 0 a) (y : Assignment n),
      (h ▸ p).accepts y = p.accepts y := by
    rintro a _ rfl p y; rfl
  have hcast_edges : ∀ {a b : Nat} (h : a = b) (p : BPPath P' 0 a), (h ▸ p).edges = p.edges := by
    rintro a _ rfl p; rfl
  let A' : Finset Nat := Finset.univ.image cutVertex
  have hAntiA' : IsAntichain P' A' := by
    refine ⟨fun v hv => ?_, fun u hu v hv huv ⟨q⟩ => ?_⟩
    · obtain ⟨x, _, hux⟩ := Finset.mem_image.mp hv
      exact ⟨hux ▸ cutPath x⟩
    · obtain ⟨x, _, hux⟩ := Finset.mem_image.mp hu
      obtain ⟨y, _, hvy⟩ := Finset.mem_image.mp hv
      have hu_in : u < P'.numInner := by
        cases q with
        | nil _ _ => exact False.elim (huv rfl)
        | cons h _ _ _ => exact h
      have hlenx : (cutPath x).length = n - d := by
        by_contra hne
        have hlt : (cutPath x).length < n - d := lt_of_le_of_ne (cut x).2.2.1 hne
        have hlt_num := (cut x).2.2.2.2 hlt
        change P'.numInner ≤ cutVertex x at hlt_num
        rw [hux] at hlt_num
        omega
      let px : BPPath P' 0 u := hux ▸ cutPath x
      let py : BPPath P' 0 v := hvy ▸ cutPath y
      have hq_pos : 0 < q.length := by
        cases q with
        | nil _ _ => exact False.elim (huv rfl)
        | cons _ _ _ _ => simp [BPPath.length]
      have hdim_v1 : n - d + 1 ≤ subspaceDim (PreSubspace P' v) := by
        rw [full_bp_path_dim_eq_length hFull hwP' (px.append q), BPPath.append_length,
          hcast_len hux (cutPath x), hlenx]
        omega
      have hdim_v2 : subspaceDim (PreSubspace P' v) ≤ n - d := by
        rw [full_bp_path_dim_eq_length hFull hwP' py, hcast_len hvy (cutPath y)]
        exact (cut y).2.2.1
      omega
  have hA'_card : A'.card ≤ max 1 (2 * P.numInner) := (hAntiBound A' hAntiA').1
  have hPre_inf_eff : ∀ v : Nat, v < P'.size → CanReach P' 0 v →
      PreSubspace P' v ⊓ EffPostSubspace P' v = ⊥ := by
    intro v hv hr
    by_cases hvi : v < P'.numInner
    · exact hDown.2 ⟨v, hvi⟩ hr
    · rw [effPostSubspace_sink P' (Nat.le_of_not_lt hvi), inf_bot_eq]
  have hv_props : ∀ v ∈ A', ∃ x0 : Assignment n, cutVertex x0 = v ∧
      ∃ V W : LinearSubspace n,
        V ≤ orthComp (PreSubspace P' v) ∧ W ≤ orthComp (PreSubspace P' v) ∧
        V ⊓ W = ⊥ ∧ V ⊔ W = orthComp (PreSubspace P' v) ∧ subspaceDim V = d ∧
        W ≤ orthComp (EffPostSubspace P' v) := by
    intro v hv
    obtain ⟨x0, _, hux0⟩ := Finset.mem_image.mp hv
    let px0 : BPPath P' 0 v := hux0 ▸ cutPath x0
    have hdim_pre : subspaceDim (PreSubspace P' v) ≤ n - d := by
      rw [full_bp_path_dim_eq_length hFull hwP' px0, hcast_len hux0 (cutPath x0)]
      exact (cut x0).2.2.1
    have hsum_orth := subspaceDim_add_orthComp (PreSubspace P' v)
    have hd_orth : d ≤ subspaceDim (orthComp (PreSubspace P' v)) := by omega
    obtain ⟨V, W, hVR, hWR, hVW_inf, hVW_sup, hdimV⟩ :=
      exists_split_subspace d (orthComp (PreSubspace P' v)) hd_orth
    have hW_eff : W ≤ orthComp (EffPostSubspace P' v) := by
      by_cases hvi : v < P'.numInner
      · have hlen : (cutPath x0).length = n - d := by
          by_contra hne
          have hnum := (cut x0).2.2.2.2 (lt_of_le_of_ne (cut x0).2.2.1 hne)
          change P'.numInner ≤ cutVertex x0 at hnum
          rw [hux0] at hnum
          omega
        have hdim_pre_eq : subspaceDim (PreSubspace P' v) = n - d := by
          rw [full_bp_path_dim_eq_length hFull hwP' px0, hcast_len hux0 (cutPath x0), hlen]
        have hdimR : subspaceDim (orthComp (PreSubspace P' v)) = d := by omega
        have hVR_eq : V = orthComp (PreSubspace P' v) := by
          dsimp only [subspaceDim] at hdimV hdimR
          exact Submodule.eq_of_le_of_finrank_eq hVR (by rw [hdimV, hdimR])
        have hWbot : W = ⊥ := by
          rw [eq_bot_iff]; intro w hw
          have h1 : w ∈ V := hVR_eq ▸ hWR hw
          have h2 : w ∈ V ⊓ W := ⟨h1, hw⟩
          rwa [hVW_inf, Submodule.mem_bot] at h2
        rw [hWbot]; exact bot_le
      · rw [effPostSubspace_sink P' (Nat.le_of_not_lt hvi)]
        intro _ _ z hz; rw [Submodule.mem_bot] at hz; subst hz; simp
    exact ⟨x0, hux0, V, W, hVR, hWR, hVW_inf, hVW_sup, hdimV, hW_eff⟩
  -- Build canonical shift data for each `v ∈ A'`
  let getV (v : Nat) (hv : v ∈ A') : LinearSubspace n :=
    (hv_props v hv).choose_spec.2.choose
  let getW (v : Nat) (hv : v ∈ A') : LinearSubspace n :=
    (hv_props v hv).choose_spec.2.choose_spec.choose
  have getSplit (v : Nat) (hv : v ∈ A') :
      getV v hv ≤ orthComp (PreSubspace P' v) ∧ getW v hv ≤ orthComp (PreSubspace P' v) ∧
      getV v hv ⊓ getW v hv = ⊥ ∧ getV v hv ⊔ getW v hv = orthComp (PreSubspace P' v) ∧
      subspaceDim (getV v hv) = d ∧ getW v hv ≤ orthComp (EffPostSubspace P' v) :=
    (hv_props v hv).choose_spec.2.choose_spec.choose_spec
  have hv_lt (v : Nat) (hv : v ∈ A') : v < P'.size := by
    have hx := (hv_props v hv).choose_spec.1
    have := (cutPath (hv_props v hv).choose).end_lt
    rwa [hx] at this
  have hv_reach (v : Nat) (hv : v ∈ A') : CanReach P' 0 v := by
    have hx := (hv_props v hv).choose_spec.1
    exact ⟨hx ▸ cutPath (hv_props v hv).choose⟩
  let edgesAt (v : Nat) : Finset (List (Nat × Bool)) :=
    (Finset.univ.filter fun x : Assignment n => cutVertex x = v).image fun x => (cutPath x).edges
  have hedges_nonempty : ∀ v ∈ A', (edgesAt v).Nonempty := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(cutPath x).edges, Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩, rfl⟩⟩
  have hShift_exists : ∀ (v : Nat) (hv : v ∈ A') (ed : List (Nat × Bool)), ed ∈ edgesAt v →
      ∃ x : Assignment n, cutVertex x = v ∧ (cutPath x).edges = ed := by
    intro v _ ed hed
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hed
    exact ⟨x, (Finset.mem_filter.mp hx).2, he⟩
  have hCanon_exists : ∀ (v : Nat) (hv : v ∈ A') (ed : List (Nat × Bool)) (hed : ed ∈ edgesAt v),
      ∃ b : Assignment n, vecZMod b ∈ orthComp (EffPostSubspace P' v) ∧
        ∀ y : Assignment n,
          (have hx := (hShift_exists v hv ed hed).choose_spec.1
           (hx ▸ cutPath (hShift_exists v hv ed hed).choose : BPPath P' 0 v).accepts y = true) ↔
          vecZMod (vecXor y b) ∈ orthComp (PreSubspace P' v) := by
    intro v hv ed hed
    set x0 := (hShift_exists v hv ed hed).choose
    have hx0v : cutVertex x0 = v := (hShift_exists v hv ed hed).choose_spec.1
    let p0 : BPPath P' 0 v := hx0v ▸ cutPath x0
    have hp0_acc : p0.accepts x0 = true := by
      rw [hcast_acc hx0v]; exact (cut x0).2.2.2.1
    have hp0_span : p0.querySpan = PreSubspace P' v := hFull v (hv_lt v hv) (hv_reach v hv) p0
    have hdisj : p0.querySpan ⊓ EffPostSubspace P' v = ⊥ := by
      rw [hp0_span]; exact hPre_inf_eff v (hv_lt v hv) (hv_reach v hv)
    obtain ⟨b, hb_eff, hcan⟩ := bpPath_canonical_rep p0 (EffPostSubspace P' v) hdisj hp0_acc
    refine ⟨b, hb_eff, fun y => ?_⟩
    rw [hcan y, hp0_span]
  let wSet (v : Nat) (hv : v ∈ A') : Finset (Assignment n) :=
    Finset.univ.filter fun w => vecZMod w ∈ getW v hv
  have hwSet_nonempty : ∀ (v : Nat) (hv : v ∈ A'), (wSet v hv).Nonempty := by
    intro v hv
    refine ⟨vecZero n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [vecZMod_zero]; exact (getW v hv).zero_mem
  let canonShift (v : Nat) (hv : v ∈ A') (ed : List (Nat × Bool)) : Assignment n :=
    if hed : ed ∈ edgesAt v then (hCanon_exists v hv ed hed).choose else vecZero n
  let shifts (v : Nat) (hv : v ∈ A') : Finset (Assignment n) :=
    ((edgesAt v).attach ×ˢ (wSet v hv)).image fun pr => vecXor (canonShift v hv pr.1.1) pr.2
  have hshifts_card_pos : ∀ (v : Nat) (hv : v ∈ A'), 1 ≤ (shifts v hv).card := by
    intro v hv
    obtain ⟨ed, hed⟩ := hedges_nonempty v hv
    obtain ⟨w, hw⟩ := hwSet_nonempty v hv
    exact Finset.card_pos.mpr ⟨vecXor (canonShift v hv ed) w,
      Finset.mem_image.mpr ⟨(⟨ed, hed⟩, w), Finset.mem_product.mpr
        ⟨Finset.mem_attach _ ⟨ed, hed⟩, hw⟩, rfl⟩⟩
  have hDisjCoset : ∀ (v : Nat) (hv : v ∈ A') (b₁ : Assignment n) (_ : b₁ ∈ shifts v hv)
      (b₂ : Assignment n) (_ : b₂ ∈ shifts v hv), b₁ ≠ b₂ →
      vecZMod (vecXor b₁ b₂) ∉ getV v hv := by
    intro v hv b₁ hb1 b₂ hb2 hne hmemV
    obtain ⟨⟨⟨ed1, hed1⟩, w1⟩, hpr1, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨⟨⟨ed2, hed2⟩, w2⟩, hpr2, rfl⟩ := Finset.mem_image.mp hb2
    dsimp only at hne hmemV
    have hw1 : vecZMod w1 ∈ getW v hv := (Finset.mem_filter.mp (Finset.mem_product.mp hpr1).2).2
    have hw2 : vecZMod w2 ∈ getW v hv := (Finset.mem_filter.mp (Finset.mem_product.mp hpr2).2).2
    have hsp := getSplit v hv
    have hw1R := hsp.2.1 hw1
    have hw2R := hsp.2.1 hw2
    have hVR := hsp.1 hmemV
    have hdiff_R : vecZMod (vecXor (canonShift v hv ed1) (canonShift v hv ed2)) ∈
        orthComp (PreSubspace P' v) := by
      have heq : vecXor (canonShift v hv ed1) (canonShift v hv ed2) =
          vecXor (vecXor (vecXor (canonShift v hv ed1) w1) (vecXor (canonShift v hv ed2) w2))
            (vecXor w1 w2) := by
        funext i; simp only [vecXor]
        cases canonShift v hv ed1 i <;> cases canonShift v hv ed2 i <;>
          cases w1 i <;> cases w2 i <;> rfl
      rw [heq, vecZMod_xor, vecZMod_xor w1 w2]
      exact (orthComp _).add_mem hVR ((orthComp _).add_mem hw1R hw2R)
    have h1_acc : (have hx := (hShift_exists v hv ed1 hed1).choose_spec.1
        (hx ▸ cutPath (hShift_exists v hv ed1 hed1).choose : BPPath P' 0 v).accepts
          (canonShift v hv ed1) = true) := by
      have hspec := (hCanon_exists v hv ed1 hed1).choose_spec.2 (canonShift v hv ed1)
      have hc1 : canonShift v hv ed1 = (hCanon_exists v hv ed1 hed1).choose := by
        dsimp only [canonShift]; simp [hed1]
      rw [hspec, ← hc1, vecXor_self, vecZMod_zero]
      exact (orthComp _).zero_mem
    have h2_acc : (have hx := (hShift_exists v hv ed2 hed2).choose_spec.1
        (hx ▸ cutPath (hShift_exists v hv ed2 hed2).choose : BPPath P' 0 v).accepts
          (canonShift v hv ed1) = true) := by
      have hspec := (hCanon_exists v hv ed2 hed2).choose_spec.2 (canonShift v hv ed1)
      have hc2 : canonShift v hv ed2 = (hCanon_exists v hv ed2 hed2).choose := by
        dsimp only [canonShift]; simp [hed2]
      rw [hspec, ← hc2]
      exact hdiff_R
    have hed_eq : ed1 = ed2 := by
      by_contra hed_ne
      set x1 := (hShift_exists v hv ed1 hed1).choose
      set x2 := (hShift_exists v hv ed2 hed2).choose
      have hx1v : cutVertex x1 = v := (hShift_exists v hv ed1 hed1).choose_spec.1
      have hx2v : cutVertex x2 = v := (hShift_exists v hv ed2 hed2).choose_spec.1
      let p1 : BPPath P' 0 v := hx1v ▸ cutPath x1
      let p2 : BPPath P' 0 v := hx2v ▸ cutPath x2
      have hp1_ed : p1.edges = ed1 := by
        rw [hcast_edges hx1v]; exact (hShift_exists v hv ed1 hed1).choose_spec.2
      have hp2_ed : p2.edges = ed2 := by
        rw [hcast_edges hx2v]; exact (hShift_exists v hv ed2 hed2).choose_spec.2
      have hp_ne : p1.edges ≠ p2.edges := by rw [hp1_ed, hp2_ed]; exact hed_ne
      exact bpPath_accepts_disjoint_of_edges_ne p1 p2 hp_ne _ h1_acc h2_acc
    subst hed_eq
    have hw_eq : vecZMod (vecXor w1 w2) ∈ getV v hv := by
      have heq : vecXor w1 w2 =
          vecXor (vecXor (canonShift v hv ed1) w1) (vecXor (canonShift v hv ed1) w2) := by
        funext i; simp only [vecXor]
        cases canonShift v hv ed1 i <;> cases w1 i <;> cases w2 i <;> rfl
      rw [heq]; exact hmemV
    have hinf : vecZMod (vecXor w1 w2) ∈ getV v hv ⊓ getW v hv := by
      refine ⟨hw_eq, ?_⟩
      rw [vecZMod_xor]; exact (getW v hv).add_mem hw1 hw2
    rw [hsp.2.2.1, Submodule.mem_bot, ← vecZMod_zero] at hinf
    have hwz := (vecXor_eq_zero_iff _ _).mp (vecZMod_injective n hinf)
    subst hwz
    exact hne rfl
  have hSame : ∀ (v : Nat) (hv : v ∈ A') (z : Assignment n), vecZMod z ∈ getV v hv →
      ∀ b₁ ∈ shifts v hv, ∀ b₂ ∈ shifts v hv, P'.eval (vecXor z b₁) = P'.eval (vecXor z b₂) := by
    intro v hv z hz b₁ hb1 b₂ hb2
    obtain ⟨⟨⟨ed1, hed1⟩, w1⟩, hpr1, rfl⟩ := Finset.mem_image.mp hb1
    obtain ⟨⟨⟨ed2, hed2⟩, w2⟩, hpr2, rfl⟩ := Finset.mem_image.mp hb2
    dsimp only
    have hw1 : vecZMod w1 ∈ getW v hv := (Finset.mem_filter.mp (Finset.mem_product.mp hpr1).2).2
    have hw2 : vecZMod w2 ∈ getW v hv := (Finset.mem_filter.mp (Finset.mem_product.mp hpr2).2).2
    have hsp := getSplit v hv
    have hzR := hsp.1 hz
    have hw1R := hsp.2.1 hw1
    have hw2R := hsp.2.1 hw2
    have hx1_acc : (have hx := (hShift_exists v hv ed1 hed1).choose_spec.1
        (hx ▸ cutPath (hShift_exists v hv ed1 hed1).choose : BPPath P' 0 v).accepts
          (vecXor z (vecXor (canonShift v hv ed1) w1)) = true) := by
      have hspec := (hCanon_exists v hv ed1 hed1).choose_spec.2
        (vecXor z (vecXor (canonShift v hv ed1) w1))
      have hc1 : canonShift v hv ed1 = (hCanon_exists v hv ed1 hed1).choose := by
        dsimp only [canonShift]; simp [hed1]
      rw [← hc1] at hspec
      rw [hspec]
      have heq : vecXor (vecXor z (vecXor (canonShift v hv ed1) w1)) (canonShift v hv ed1) =
          vecXor z w1 := by
        funext i; simp only [vecXor]
        cases z i <;> cases canonShift v hv ed1 i <;> cases w1 i <;> rfl
      rw [heq, vecZMod_xor]
      exact (orthComp _).add_mem hzR hw1R
    have hx2_acc : (have hx := (hShift_exists v hv ed2 hed2).choose_spec.1
        (hx ▸ cutPath (hShift_exists v hv ed2 hed2).choose : BPPath P' 0 v).accepts
          (vecXor z (vecXor (canonShift v hv ed2) w2)) = true) := by
      have hspec := (hCanon_exists v hv ed2 hed2).choose_spec.2
        (vecXor z (vecXor (canonShift v hv ed2) w2))
      have hc2 : canonShift v hv ed2 = (hCanon_exists v hv ed2 hed2).choose := by
        dsimp only [canonShift]; simp [hed2]
      rw [← hc2] at hspec
      rw [hspec]
      have heq : vecXor (vecXor z (vecXor (canonShift v hv ed2) w2)) (canonShift v hv ed2) =
          vecXor z w2 := by
        funext i; simp only [vecXor]
        cases z i <;> cases canonShift v hv ed2 i <;> cases w2 i <;> rfl
      rw [heq, vecZMod_xor]
      exact (orthComp _).add_mem hzR hw2R
    set x1 := (hShift_exists v hv ed1 hed1).choose
    set x2 := (hShift_exists v hv ed2 hed2).choose
    have hx1v : cutVertex x1 = v := (hShift_exists v hv ed1 hed1).choose_spec.1
    have hx2v : cutVertex x2 = v := (hShift_exists v hv ed2 hed2).choose_spec.1
    let p1 : BPPath P' 0 v := hx1v ▸ cutPath x1
    let p2 : BPPath P' 0 v := hx2v ▸ cutPath x2
    have hev1 : P'.eval (vecXor z (vecXor (canonShift v hv ed1) w1)) =
        P'.evalAt v (hv_lt v hv) (vecXor z (vecXor (canonShift v hv ed1) w1)) := by
      dsimp only [LinearBP.eval]; exact evalAt_of_bpPath_accepts p1 _ hx1_acc
    have hev2 : P'.eval (vecXor z (vecXor (canonShift v hv ed2) w2)) =
        P'.evalAt v (hv_lt v hv) (vecXor z (vecXor (canonShift v hv ed2) w2)) := by
      dsimp only [LinearBP.eval]; exact evalAt_of_bpPath_accepts p2 _ hx2_acc
    have hc1_eff : vecZMod (canonShift v hv ed1) ∈ orthComp (EffPostSubspace P' v) := by
      have hc1 : canonShift v hv ed1 = (hCanon_exists v hv ed1 hed1).choose := by
        dsimp only [canonShift]; simp [hed1]
      rw [hc1]; exact (hCanon_exists v hv ed1 hed1).choose_spec.1
    have hc2_eff : vecZMod (canonShift v hv ed2) ∈ orthComp (EffPostSubspace P' v) := by
      have hc2 : canonShift v hv ed2 = (hCanon_exists v hv ed2 hed2).choose := by
        dsimp only [canonShift]; simp [hed2]
      rw [hc2]; exact (hCanon_exists v hv ed2 hed2).choose_spec.1
    have hdiff_eff : vecZMod (vecXor (vecXor z (vecXor (canonShift v hv ed1) w1))
        (vecXor z (vecXor (canonShift v hv ed2) w2))) ∈ orthComp (EffPostSubspace P' v) := by
      have heq : vecXor (vecXor z (vecXor (canonShift v hv ed1) w1))
          (vecXor z (vecXor (canonShift v hv ed2) w2)) =
          vecXor (vecXor (canonShift v hv ed1) (canonShift v hv ed2)) (vecXor w1 w2) := by
        funext i; simp only [vecXor]
        cases z i <;> cases canonShift v hv ed1 i <;> cases canonShift v hv ed2 i <;>
          cases w1 i <;> cases w2 i <;> rfl
      rw [heq, vecZMod_xor, vecZMod_xor, vecZMod_xor]
      exact (orthComp _).add_mem ((orthComp _).add_mem hc1_eff hc2_eff)
        ((orthComp _).add_mem (hsp.2.2.2.2.2 hw1) (hsp.2.2.2.2.2 hw2))
    have heq_eff := effEval_invariant_of_orthComp_effPost P' v (hv_lt v hv) hdiff_eff
      (vecXor z (vecXor (canonShift v hv ed1) w1))
    have hcancel : vecXor (vecXor z (vecXor (canonShift v hv ed1) w1))
        (vecXor (vecXor z (vecXor (canonShift v hv ed1) w1))
          (vecXor z (vecXor (canonShift v hv ed2) w2))) =
        vecXor z (vecXor (canonShift v hv ed2) w2) := by
      funext i; simp only [vecXor]
      cases z i <;> cases canonShift v hv ed1 i <;> cases canonShift v hv ed2 i <;>
        cases w1 i <;> cases w2 i <;> rfl
    rw [hcancel] at heq_eff
    exact hev1.trans (heq_eff.symm.trans hev2.symm)
  -- Bijection between `(Finset.univ ×ˢ shifts v hv)` and `{ x | cutVertex x = v }`
  have hfiber_biject : ∀ (v : Nat) (hv : v ∈ A'),
      (shifts v hv).card * 2 ^ d = (Finset.univ.filter fun x : Assignment n => cutVertex x = v).card ∧
      ((Finset.univ ×ˢ shifts v hv).filter fun p =>
        f (vecXor (subspaceEmbed (getV v hv) p.1) p.2) ≠
          P'.eval (vecXor (subspaceEmbed (getV v hv) p.1) p.2)).card =
      (Finset.univ.filter fun x : Assignment n => cutVertex x = v ∧ f x ≠ P'.eval x).card := by
    intro v hv
    let univV : Finset (Assignment (subspaceDim (getV v hv))) := Finset.univ
    let pack (p : Assignment (subspaceDim (getV v hv)) × Assignment n) : Assignment n :=
      vecXor (subspaceEmbed (getV v hv) p.1) p.2
    have hpack_inj : ∀ p₁ ∈ (univV ×ˢ shifts v hv), ∀ p₂ ∈ (univV ×ˢ shifts v hv),
        pack p₁ = pack p₂ → p₁ = p₂ := by
      rintro ⟨u₁, b₁⟩ hp1 ⟨u₂, b₂⟩ hp2 heq
      have hb1 : b₁ ∈ shifts v hv := (Finset.mem_product.mp hp1).2
      have hb2 : b₂ ∈ shifts v hv := (Finset.mem_product.mp hp2).2
      have hb_eq : b₁ = b₂ := by
        by_contra hne
        have hxor : vecXor b₁ b₂ = vecXor (subspaceEmbed (getV v hv) u₁)
            (subspaceEmbed (getV v hv) u₂) := by
          have : vecXor (vecXor (subspaceEmbed (getV v hv) u₁) b₁) b₂ =
              vecXor (vecXor (subspaceEmbed (getV v hv) u₂) b₂) b₂ := congrArg (vecXor · b₂) heq
          rw [vecXor_assoc _ b₁ b₂, vecXor_assoc _ b₂ b₂, vecXor_self, vecXor_zero_right] at this
          have h2 := congrArg (vecXor (subspaceEmbed (getV v hv) u₁)) this
          rw [← vecXor_assoc, vecXor_self, vecXor_zero_left] at h2
          exact h2
        apply hDisjCoset v hv b₁ hb1 b₂ hb2 hne
        rw [hxor, vecZMod_xor]
        exact (getV v hv).add_mem (vecZMod_subspaceEmbed_mem _ _) (vecZMod_subspaceEmbed_mem _ _)
      subst hb_eq
      have hu_eq : subspaceEmbed (getV v hv) u₁ = subspaceEmbed (getV v hv) u₂ := by
        have h := congrArg (vecXor · b₁) heq
        simpa only [pack, vecXor_assoc, vecXor_self, vecXor_zero_right] using h
      exact Prod.ext (subspaceEmbed_injective _ hu_eq) rfl
    have hpack_mem : ∀ p ∈ (univV ×ˢ shifts v hv), cutVertex (pack p) = v := by
      rintro ⟨u, b⟩ hp
      have hb : b ∈ shifts v hv := (Finset.mem_product.mp hp).2
      obtain ⟨⟨⟨ed, hed⟩, w⟩, hpr, rfl⟩ := Finset.mem_image.mp hb
      have hw : vecZMod w ∈ getW v hv := (Finset.mem_filter.mp (Finset.mem_product.mp hpr).2).2
      have hsp := getSplit v hv
      have hacc : (have hx := (hShift_exists v hv ed hed).choose_spec.1
          (hx ▸ cutPath (hShift_exists v hv ed hed).choose : BPPath P' 0 v).accepts
            (pack (u, vecXor (canonShift v hv ed) w)) = true) := by
        have hspec := (hCanon_exists v hv ed hed).choose_spec.2
          (pack (u, vecXor (canonShift v hv ed) w))
        have hc : canonShift v hv ed = (hCanon_exists v hv ed hed).choose := by
          dsimp only [canonShift]; simp [hed]
        rw [← hc] at hspec
        rw [hspec]
        have heq : vecXor (pack (u, vecXor (canonShift v hv ed) w)) (canonShift v hv ed) =
            vecXor (subspaceEmbed (getV v hv) u) w := by
          dsimp only [pack]
          funext i; simp only [vecXor]
          cases subspaceEmbed (getV v hv) u i <;> cases canonShift v hv ed i <;>
            cases w i <;> rfl
        rw [heq, vecZMod_xor]
        exact (orthComp _).add_mem (hsp.1 (vecZMod_subspaceEmbed_mem _ _)) (hsp.2.1 hw)
      set x0 := (hShift_exists v hv ed hed).choose
      have hx0v : cutVertex x0 = v := (hShift_exists v hv ed hed).choose_spec.1
      let p0 : BPPath P' 0 v := hx0v ▸ cutPath x0
      have hy_acc := (cut (pack (u, vecXor (canonShift v hv ed) w))).2.2.2.1
      have hdisj := bpPath_accepts_disjoint_of_not_reach
        (cutPath (pack (u, vecXor (canonShift v hv ed) w))) p0
        (fun hne => ⟨hAntiA'.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _ hv hne,
          hAntiA'.2 _ hv _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hne.symm⟩)
        (pack (u, vecXor (canonShift v hv ed) w)) hy_acc hacc
      exact hdisj.1
    have hpack_surj : ∀ x : Assignment n, cutVertex x = v →
        ∃ p ∈ (univV ×ˢ shifts v hv), pack p = x := by
      intro x hxv
      have hed : (cutPath x).edges ∈ edgesAt v := Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv⟩, rfl⟩
      set x0 := (hShift_exists v hv _ hed).choose
      have hx0v : cutVertex x0 = v := (hShift_exists v hv _ hed).choose_spec.1
      let p0 : BPPath P' 0 v := hx0v ▸ cutPath x0
      have hp0_ed : p0.edges = (cutPath x).edges := by
        rw [hcast_edges hx0v]; exact (hShift_exists v hv _ hed).choose_spec.2
      have hx_acc : p0.accepts x = true := by
        rw [bpPath_accepts_eq_of_edges_eq p0 (cutPath x) hp0_ed x]
        exact (cut x).2.2.2.1
      have hmem_orth : vecZMod (vecXor x (canonShift v hv (cutPath x).edges)) ∈
          orthComp (PreSubspace P' v) := by
        have hspec := (hCanon_exists v hv _ hed).choose_spec.2 x
        have hc : canonShift v hv (cutPath x).edges = (hCanon_exists v hv _ hed).choose := by
          dsimp only [canonShift]; simp [hed]
        rw [hc]; exact hspec.mp hx_acc
      have hsp := getSplit v hv
      rw [← hsp.2.2.2.1] at hmem_orth
      rcases Submodule.mem_sup.mp hmem_orth with ⟨vvec, hvvec, wvec, hwvec, hsum⟩
      obtain ⟨u, hu⟩ := (mem_subspace_iff_exists_subspaceEmbed (getV v hv) (zmodToVec vvec)).mp
        (by simpa using hvvec)
      refine ⟨(u, vecXor (canonShift v hv (cutPath x).edges) (zmodToVec wvec)),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
          ⟨(⟨_, hed⟩, zmodToVec wvec), Finset.mem_product.mpr
            ⟨Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwvec⟩⟩,
            rfl⟩⟩, ?_⟩
      apply vecZMod_injective n
      dsimp only [pack]
      rw [vecZMod_xor, vecZMod_xor, hu, vecZMod_zmodToVec, vecZMod_zmodToVec]
      have hsum' : vvec + wvec = vecZMod x + vecZMod (canonShift v hv (cutPath x).edges) := by
        rw [← vecZMod_xor]; exact hsum
      calc vvec + (vecZMod (canonShift v hv (cutPath x).edges) + wvec)
          = (vvec + wvec) + vecZMod (canonShift v hv (cutPath x).edges) := by abel
        _ = (vecZMod x + vecZMod (canonShift v hv (cutPath x).edges)) +
              vecZMod (canonShift v hv (cutPath x).edges) := by rw [hsum']
        _ = vecZMod x := by
            ext i; dsimp only [Pi.add_apply]
            rcases zmod2_eq_one_or_zero (vecZMod x i) with h1 | h1 <;>
              rcases zmod2_eq_one_or_zero (vecZMod (canonShift v hv (cutPath x).edges) i) with h2 | h2 <;>
              simp [h1, h2] <;> decide
    constructor
    · have hbij : (univV ×ˢ shifts v hv).card =
          (Finset.univ.filter fun x : Assignment n => cutVertex x = v).card :=
        Finset.card_bij (fun p _ => pack p)
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpack_mem p hp⟩)
          hpack_inj
          (fun x hx => let ⟨p, hp, heq⟩ := hpack_surj x (Finset.mem_filter.mp hx).2; ⟨p, hp, heq⟩)
      rw [← hbij, Finset.card_product, Finset.card_univ, card_assignment,
        (getSplit v hv).2.2.2.2.1, mul_comm]
    · exact Finset.card_bij (fun p _ => pack p)
        (fun p hp => by
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpack_mem p hp1, hp2⟩)
        (fun p₁ hp₁ p₂ hp₂ heq =>
          hpack_inj p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1 heq)
        (fun x hx => by
          obtain ⟨_, hxv, hne⟩ := Finset.mem_filter.mp hx
          obtain ⟨p, hp1, rfl⟩ := hpack_surj x hxv
          exact ⟨p, Finset.mem_filter.mpr ⟨hp1, hne⟩, rfl⟩)
  -- Sum Claim 18 over `v ∈ A'` using Cauchy-Schwarz on `ℝ`
  let kNat (v : Nat) : Nat := if hv : v ∈ A' then (shifts v hv).card else 0
  let wNat (v : Nat) : Nat :=
    (Finset.univ.filter fun x : Assignment n => cutVertex x = v ∧ f x ≠ P'.eval x).card
  have hsum_k : ∑ v ∈ A', kNat v = 2 ^ (n - d) := by
    have hmul : (∑ v ∈ A', kNat v) * 2 ^ d = 2 ^ n := by
      rw [Finset.sum_mul]
      calc ∑ v ∈ A', kNat v * 2 ^ d
          = ∑ v ∈ A', (Finset.univ.filter fun x : Assignment n => cutVertex x = v).card := by
            refine Finset.sum_congr rfl fun v hv => ?_
            simp only [kNat, hv, ↓reduceDIte]
            exact (hfiber_biject v hv).1
        _ = (Finset.univ : Finset (Assignment n)).card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := cutVertex) (t := A')]
            exact fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)
        _ = 2 ^ n := card_assignment n
    have hmul' : (∑ v ∈ A', kNat v) * 2 ^ d = 2 ^ (n - d) * 2 ^ d := by
      rw [hmul, ← Nat.pow_add, Nat.sub_add_cancel hdn]
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hmul'
  have hsum_w : ∑ v ∈ A', wNat v =
      (Finset.univ.filter fun x : Assignment n => f x ≠ P'.eval x).card := by
    dsimp only [wNat]
    have heq : ∑ v ∈ A',
        (Finset.univ.filter fun x : Assignment n => cutVertex x = v ∧ f x ≠ P'.eval x).card =
        ∑ v ∈ A', ((Finset.univ.filter fun x : Assignment n => f x ≠ P'.eval x).filter
          fun x => cutVertex x = v).card := by
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [heq, ← Finset.card_eq_sum_card_fiberwise]
    intro x _; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hper_v : ∀ v ∈ A',
      ((kNat v : ℝ) * (2 ^ d : ℝ) / 2 - (wNat v : ℝ)) ≤
      ((2 ^ d : ℝ) / 2) * (Real.sqrt (kNat v : ℝ) *
        Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1)) := by
    intro v hv
    have hsp := getSplit v hv
    have hk1 := hshifts_card_pos v hv
    have hC18 := gpt22_claim18_coset_bundle hExt hε0 (by rw [hsp.2.2.2.2.1]) (shifts v hv) hk1
      (hDisjCoset v hv) (hSame v hv)
    have hr := hC18.2
    rw [(hfiber_biject v hv).2] at hr
    have hcard_eq : ((2 : ℚ) ^ subspaceDim (getV v hv)) = (2 : ℚ) ^ d := by
      rw [hsp.2.2.2.2.1]
    rw [hcard_eq] at hr
    have hk_eq : kNat v = (shifts v hv).card := by simp [kNat, hv]
    rw [← hk_eq] at hr
    have hsqrt_eq : (kNat v : ℝ) * Real.sqrt ((ε : ℝ) + (kNat v : ℝ)⁻¹) =
        Real.sqrt (kNat v : ℝ) * Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1) := by
      have hk_pos : (0 : ℝ) < (kNat v : ℝ) := by
        rw [hk_eq]; exact_mod_cast hk1
      calc (kNat v : ℝ) * Real.sqrt ((ε : ℝ) + (kNat v : ℝ)⁻¹)
          = Real.sqrt (kNat v : ℝ) * Real.sqrt (kNat v : ℝ) *
              Real.sqrt ((ε : ℝ) + (kNat v : ℝ)⁻¹) := by
            rw [Real.mul_self_sqrt hk_pos.le]
        _ = Real.sqrt (kNat v : ℝ) *
              (Real.sqrt (kNat v : ℝ) * Real.sqrt ((ε : ℝ) + (kNat v : ℝ)⁻¹)) := by ring
        _ = Real.sqrt (kNat v : ℝ) *
              Real.sqrt ((kNat v : ℝ) * ((ε : ℝ) + (kNat v : ℝ)⁻¹)) := by
            rw [← Real.sqrt_mul hk_pos.le]
        _ = Real.sqrt (kNat v : ℝ) * Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1) := by
            congr 2; field_simp [hk_pos.ne']
    have hr' : (kNat v : ℝ) * (2 ^ d : ℝ) / 2 - (wNat v : ℝ) ≤
        ((2 ^ d : ℝ) / 2) * ((kNat v : ℝ) * Real.sqrt ((ε : ℝ) + (kNat v : ℝ)⁻¹)) := by
      push_cast at hr ⊢; linarith
    rw [hsqrt_eq] at hr'
    exact hr'
  let totalW : Nat := (Finset.univ.filter fun x : Assignment n => f x ≠ P'.eval x).card
  have htotalW_eq : totalW = (Finset.univ.filter fun x : Assignment n => f x ≠ P.eval x).card :=
    congrArg Finset.card (Finset.filter_congr fun x _ => by simp [hComp x])
  have hsum_ineq : (2 ^ n : ℝ) / 2 - (totalW : ℝ) ≤
      ((2 ^ d : ℝ) / 2) *
        ∑ v ∈ A', Real.sqrt (kNat v : ℝ) * Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1) := by
    have h1 : (2 ^ (n - d) : ℝ) * (2 ^ d : ℝ) / 2 - (totalW : ℝ) =
        ∑ v ∈ A', ((kNat v : ℝ) * (2 ^ d : ℝ) / 2 - (wNat v : ℝ)) := by
      simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      have hk_r : ∑ v ∈ A', (kNat v : ℝ) = (2 ^ (n - d) : ℝ) := by exact_mod_cast hsum_k
      have hw_r : ∑ v ∈ A', (wNat v : ℝ) = (totalW : ℝ) := by exact_mod_cast hsum_w
      rw [hk_r, hw_r]
    have hpow_half : (2 ^ (n - d) : ℝ) * (2 ^ d : ℝ) / 2 = (2 ^ n : ℝ) / 2 := by
      rw [← pow_add, Nat.sub_add_cancel hdn]
    rw [← hpow_half, h1, Finset.mul_sum]
    exact Finset.sum_le_sum hper_v
  have hcs_r := Finset.sum_mul_sq_le_sq_mul_sq A'
    (fun v => Real.sqrt (kNat v : ℝ))
    (fun v => Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1))
  have hsq1 : ∑ v ∈ A', (Real.sqrt (kNat v : ℝ)) ^ 2 = (2 ^ (n - d) : ℝ) := by
    have heq : ∑ v ∈ A', (Real.sqrt (kNat v : ℝ)) ^ 2 = ∑ v ∈ A', (kNat v : ℝ) :=
      Finset.sum_congr rfl fun v _ => Real.sq_sqrt (Nat.cast_nonneg _)
    rw [heq]; exact_mod_cast hsum_k
  have hε_r0 : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε0
  have hsq2 : ∑ v ∈ A', (Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1)) ^ 2 ≤
      2 * (ε : ℝ) * (2 ^ (n - d) : ℝ) := by
    have hcongr : ∑ v ∈ A', (Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1)) ^ 2 =
        ∑ v ∈ A', ((ε : ℝ) * (kNat v : ℝ) + 1) :=
      Finset.sum_congr rfl fun v _ =>
        Real.sq_sqrt (add_nonneg (mul_nonneg hε_r0 (Nat.cast_nonneg _)) zero_le_one)
    have heq : ∑ v ∈ A', (Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1)) ^ 2 =
        (ε : ℝ) * (2 ^ (n - d) : ℝ) + (A'.card : ℝ) := by
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      have hk_r : ∑ v ∈ A', (kNat v : ℝ) = (2 ^ (n - d) : ℝ) := by exact_mod_cast hsum_k
      rw [hk_r]
    have hA_r : (A'.card : ℝ) ≤ (ε : ℝ) * (2 ^ (n - d) : ℝ) := by
      have h1 : (A'.card : ℚ) ≤ (max 1 (2 * P.numInner) : ℚ) := by exact_mod_cast hA'_card
      exact_mod_cast h1.trans hSize
    rw [heq]
    linarith only [hA_r]
  have hcs_bound : (∑ v ∈ A', Real.sqrt (kNat v : ℝ) * Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1)) ^ 2 ≤
      (2 ^ (n - d) : ℝ) ^ 2 * (2 * (ε : ℝ)) := by
    calc (∑ v ∈ A', Real.sqrt (kNat v : ℝ) * Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1)) ^ 2
        ≤ (∑ v ∈ A', (Real.sqrt (kNat v : ℝ)) ^ 2) *
            (∑ v ∈ A', (Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1)) ^ 2) := hcs_r
      _ ≤ (2 ^ (n - d) : ℝ) * (2 * (ε : ℝ) * (2 ^ (n - d) : ℝ)) := by
            rw [hsq1]; exact mul_le_mul_of_nonneg_left hsq2 (by positivity)
      _ = (2 ^ (n - d) : ℝ) ^ 2 * (2 * (ε : ℝ)) := by ring
  have hsum_cs : ∑ v ∈ A', Real.sqrt (kNat v : ℝ) * Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1) ≤
      (2 ^ (n - d) : ℝ) * Real.sqrt (2 * (ε : ℝ)) := by
    have hsqrt_le := Real.sqrt_le_sqrt hcs_bound
    have hnn : 0 ≤ ∑ v ∈ A', Real.sqrt (kNat v : ℝ) * Real.sqrt ((ε : ℝ) * (kNat v : ℝ) + 1) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_sq hnn, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hsqrt_le
    exact hsqrt_le
  have htot_r : (2 ^ n : ℝ) / 2 - (totalW : ℝ) ≤ (2 ^ n : ℝ) / 2 * Real.sqrt (2 * (ε : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_cs (by positivity : (0 : ℝ) ≤ (2 ^ d : ℝ) / 2)
    have hpow_eq : ((2 ^ d : ℝ) / 2) * ((2 ^ (n - d) : ℝ) * Real.sqrt (2 * (ε : ℝ))) =
        (2 ^ n : ℝ) / 2 * Real.sqrt (2 * (ε : ℝ)) := by
      have hp : (2 ^ d : ℝ) * (2 ^ (n - d) : ℝ) = (2 ^ n : ℝ) := by
        rw [← pow_add, Nat.add_sub_cancel' hdn]
      calc ((2 ^ d : ℝ) / 2) * ((2 ^ (n - d) : ℝ) * Real.sqrt (2 * (ε : ℝ)))
          = ((2 ^ d : ℝ) * (2 ^ (n - d) : ℝ)) / 2 * Real.sqrt (2 * (ε : ℝ)) := by ring
        _ = (2 ^ n : ℝ) / 2 * Real.sqrt (2 * (ε : ℝ)) := by rw [hp]
    rw [hpow_eq] at hmul
    exact hsum_ineq.trans hmul
  have hdist_real : (1 - Real.sqrt (2 * (ε : ℝ))) / 2 ≤ (fnDist f P.eval : ℝ) := by
    have hfn : (fnDist f P.eval : ℝ) = (totalW : ℝ) / (2 ^ n : ℝ) := by
      dsimp only [fnDist]; rw [← htotalW_eq]; push_cast; rfl
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    rw [hfn, div_le_div_iff₀ (by norm_num) h2n_pos]
    nlinarith only [htot_r]
  refine ⟨?_, hdist_real⟩
  by_cases hle : 1 - 2 * fnDist f P.eval ≤ 0
  · rw [max_eq_left hle, sq, zero_mul]; linarith only [hε0]
  · have hge : 0 ≤ 1 - 2 * fnDist f P.eval := le_of_not_ge hle
    rw [max_eq_right hge]
    have hgap_r : ((1 - 2 * fnDist f P.eval : ℚ) : ℝ) ≤ Real.sqrt (2 * (ε : ℝ)) := by
      push_cast; linarith only [hdist_real]
    have hsq_r : ((1 - 2 * fnDist f P.eval : ℚ) : ℝ) ^ 2 ≤ (Real.sqrt (2 * (ε : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by exact_mod_cast hge) hgap_r 2
    rw [Real.sq_sqrt (by linarith only [hε_r0])] at hsq_r
    exact_mod_cast hsq_r

/-- **Corollary 19 (`gpt22_cor19_cubic_trace_average_case_lb`):**
For every `k ≥ 1` and `c : Nat`, any strongly read-once linear branching program `P` on `3 * k`
bits satisfying the explicit size bound `(max 1 (2 * P.numInner) : ℚ) ≤ (2 ^ c : ℚ)⁻¹ *
(2 ^ (k - c) : ℚ)` disagrees with `cubicTraceDAE k hk (x, y, z) = Tr(ϕ(x) · ϕ(y) · ϕ(z))` on
at least a `(1 - √(2^{1-c})) / 2` fraction of all `2^(3k)` inputs (in particular `1/2 - 2^{-Ω(n)}`
when `c = Θ(k)`). -/
theorem gpt22_cor19_cubic_trace_average_case_lb (k : Nat) (hk : 1 ≤ k) (c : Nat)
    (hck : c ≤ k) {P : LinearBP (3 * k)} (hs : IsStronglyReadOnce P)
    (hSize : (max 1 (2 * P.numInner) : ℚ) ≤ (2 ^ c : ℚ)⁻¹ * (2 ^ (k - c) : ℚ)) :
    (max 0 (1 - 2 * fnDist (cubicTraceDAE k hk) P.eval) ^ 2 ≤ 2 * (2 ^ c : ℚ)⁻¹) ∧
    ((1 - Real.sqrt (2 * ((2 ^ c : ℚ)⁻¹ : ℝ))) / 2 ≤ (fnDist (cubicTraceDAE k hk) P.eval : ℝ)) := by
  have hdn : 2 * k + c ≤ 3 * k := by omega
  have hsub : 3 * k - (2 * k + c) = k - c := by omega
  have hSize' : (max 1 (2 * P.numInner) : ℚ) ≤ (2 ^ c : ℚ)⁻¹ * (2 ^ (3 * k - (2 * k + c)) : ℚ) := by
    rw [hsub]; exact hSize
  have hres := gpt22_thm17_strongly_ro_average_case_lb hdn (gpt22_thm15_cubic_trace_dae k hk c) hs hSize'
  have hfin := hres.2
  push_cast at hfin ⊢
  exact ⟨hres.1, hfin⟩

/-! ## Section 3: Regular `Res(⊕)` ↔ Weakly Read-Once Linear BPs (`Theorem 20`, `[F-GPT22-5]`) -/

private theorem foldr_xor_eq_sum_zmod {n : Nat} (u a : Assignment n) :
    ∀ (l : List (Fin n)), l.Nodup →
      (if l.foldr (fun i acc => xor (u i && a i) acc) false then (1 : ZMod 2) else 0) =
        ∑ i ∈ l.toFinset, vecZMod u i * vecZMod a i
  | [], _ => by simp
  | i :: xs, hnd => by
      obtain ⟨hi_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have ih := foldr_xor_eq_sum_zmod u a xs hxs_nd
      have hi_fs : i ∉ xs.toFinset := by simpa using hi_not
      rw [List.toFinset_cons, Finset.sum_insert hi_fs, ← ih]
      simp only [List.foldr_cons, vecZMod]
      let tail := xs.foldr (fun j acc => xor (u j && a j) acc) false
      change (if xor (u i && a i) tail then (1 : ZMod 2) else 0) =
        (if u i = true then (1 : ZMod 2) else 0) * (if a i = true then 1 else 0) +
          (if tail then (1 : ZMod 2) else 0)
      cases u i <;> cases a i <;> cases tail <;> decide

/-- Exact agreement between `ResXorLinearAlgebraCore.f2Dot` and `XORCommFourierSparsityCore.f2Dot`. -/
theorem resF2Dot_eq_f2Dot {n : Nat} (u a : Assignment n) :
    ResXorLinearAlgebraCore.f2Dot u a = f2Dot u a := by
  have hsum := foldr_xor_eq_sum_zmod u a (List.finRange n) (List.nodup_finRange n)
  have hfin : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i; simp
  rw [hfin] at hsum
  have hdot : vecZMod u ⬝ᵥ vecZMod a = ∑ i : Fin n, vecZMod u i * vecZMod a i := rfl
  rw [← hdot] at hsum
  change (if ResXorLinearAlgebraCore.f2Dot u a then (1 : ZMod 2) else 0) =
    vecZMod u ⬝ᵥ vecZMod a at hsum
  cases hres : ResXorLinearAlgebraCore.f2Dot u a <;>
    cases hf2 : f2Dot u a
  · rfl
  · rw [f2Dot_eq_true_iff_dot] at hf2
    rw [hres, hf2] at hsum; simp at hsum
  · rw [hres] at hsum
    have hdot1 : vecZMod u ⬝ᵥ vecZMod a = 1 := hsum.symm
    have ht := (f2Dot_eq_true_iff_dot u a).mpr hdot1
    rw [ht] at hf2; cases hf2
  · rfl

private theorem linLit_eval_iff_f2Dot {n : Nat} (l : LinLit n) (x : Assignment n) :
    l.eval x = true ↔ f2Dot l.vec x = l.rhs := by
  dsimp only [LinLit.eval]
  rw [resF2Dot_eq_f2Dot, beq_iff_eq]

private theorem linClause_eval_eq_false_iff {n : Nat} (C : LinClause n) (x : Assignment n) :
    C.eval x = false ↔ ∀ l ∈ C, l.eval x = false := by
  dsimp only [LinClause.eval]
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
  push Not
  refine ⟨fun h l hl => Bool.eq_false_iff.mpr (h l hl), fun h l hl => by
    rw [h l hl]; decide⟩

/-- A `LinearBPSearchSolver cnf` is a linear branching program `bp` whose sinks are labeled by
clauses `sinkClause s ∈ cnf` such that every assignment reaching sink `s` falsifies
`sinkClause s`. -/
structure LinearBPSearchSolver {n : Nat} (cnf : CNF n) where
  bp : LinearBP n
  sinkClause : Fin bp.numSinks → Clause n
  mem_cnf : ∀ s : Fin bp.numSinks, sinkClause s ∈ cnf
  falsifies : ∀ (s : Nat) (hs : s < bp.numSinks) (p : BPPath bp 0 (bp.numInner + s))
    (x : Assignment n), p.accepts x = true → (sinkClause ⟨s, hs⟩).eval x = false

/-- Size of a `LinearBPSearchSolver`. -/
abbrev LinearBPSearchSolver.size {n : Nat} {cnf : CNF n} (S : LinearBPSearchSolver cnf) : Nat :=
  S.bp.size

/-- Every `LinearBPSearchSolver cnf` witnesses that `cnf` is unsatisfiable. -/
theorem LinearBPSearchSolver.unsat {n : Nat} {cnf : CNF n} (S : LinearBPSearchSolver cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      obtain ⟨s, p, hge, hs, hacc, _⟩ := tracePathToSink S.bp 0 S.bp.nonempty a
      have hslt : s - S.bp.numInner < S.bp.numSinks := by
        dsimp only [LinearBP.size] at hs; omega
      have hseq : S.bp.numInner + (s - S.bp.numInner) = s := by omega
      have hacc_eq : ∀ {w₁ w₂ : Nat} (h : w₁ = w₂) (q : BPPath S.bp 0 w₁),
          (h ▸ q).accepts a = q.accepts a := by rintro _ _ rfl _; rfl
      let p' : BPPath S.bp 0 (S.bp.numInner + (s - S.bp.numInner)) := hseq.symm ▸ p
      have hacc' : p'.accepts a = true := (hacc_eq hseq.symm p).trans hacc
      have hfal := S.falsifies (s - S.bp.numInner) hslt p' a hacc'
      have hctrue := (CNF.eval_eq_true_iff cnf a).mp ha _ (S.mem_cnf ⟨s - S.bp.numInner, hslt⟩)
      rw [hctrue] at hfal; cases hfal

/-- Single premise-to-conclusion edge in a `DAGResXorStep` list: step `b` directly uses step `a`'s
derived clause as a weakening or resolution premise. -/
def dagXorDirectUses {n : Nat} (steps : List (DAGResXorStep n)) (a b : Nat) : Prop :=
  match steps[b]? with
  | some (.weaken idx _ _) => idx = a
  | some (.resolve _ iL iR _) => iL = a ∨ iR = a
  | _ => False

/-- Reflexive-transitive closure of `dagXorDirectUses`: step `a` feeds (directly or transitively)
into step `b`. -/
abbrev dagXorReach {n : Nat} (steps : List (DAGResXorStep n)) : Nat → Nat → Prop :=
  Relation.ReflTransGen (dagXorDirectUses steps)

/-- Strict transitive premise-to-conclusion reachability in `steps`. -/
def dagXorStrictReach {n : Nat} (steps : List (DAGResXorStep n)) (a b : Nat) : Prop :=
  ∃ k : Nat, dagXorDirectUses steps a k ∧ dagXorReach steps k b

/-- Linear span of all resolution pivots occurring strictly above step `i` on derivation paths
reaching the final empty clause (`steps.length - 1`) in `δ : DAGResXorProof cnf`. -/
def dagXorAncSpan {n : Nat} {cnf : CNF n} (δ : DAGResXorProof cnf) (i : Nat) :
    LinearSubspace n :=
  Submodule.span (ZMod 2)
    { w | ∃ (j : Nat) (hj : j < δ.steps.length) (l' : LinLit n) (jL jR : Nat)
        (C' : LinClause n),
        δ.steps[j] = .resolve l' jL jR C' ∧
        dagXorStrictReach δ.steps i j ∧
        dagXorReach δ.steps j (δ.steps.length - 1) ∧
        w = vecZMod l'.vec }

/-- **Definition 2 (Regular `Res(⊕)`, Gryaznov–Pudlák–Talebanfard 2022):**
A `DAGResXorProof` is regular if at every resolution step `i` (`resolve l iL iR C`) that
contributes to the final empty clause, the pivot vector `l.vec` does not lie in `dagXorAncSpan δ i`
(the span of resolution pivots resolved strictly above `i` on paths to the root). -/
def IsRegularDAGResXor {n : Nat} {cnf : CNF n} (δ : DAGResXorProof cnf) : Prop :=
  ∀ (i : Nat) (hi : i < δ.steps.length) (l : LinLit n) (iL iR : Nat) (C : LinClause n),
    δ.steps[i] = .resolve l iL iR C →
    dagXorReach δ.steps i (δ.steps.length - 1) →
    vecZMod l.vec ∉ dagXorAncSpan δ i

/-- Regular `Res(⊕)` refutation of `cnf` (a `DAGResXorProof` satisfying `IsRegularDAGResXor`). -/
structure RegularResXorProof {n : Nat} (cnf : CNF n) where
  proof : DAGResXorProof cnf
  regular : IsRegularDAGResXor proof

/-- Size of a `RegularResXorProof`. -/
abbrev RegularResXorProof.size {n : Nat} {cnf : CNF n} (π : RegularResXorProof cnf) : Nat :=
  π.proof.size

/-- Sound `CNFProofSystem` for Regular Parity Resolution (`RegularRes(⊕)`). -/
def regularResXorSystem : CNFProofSystem where
  Proof := fun cnf => RegularResXorProof cnf
  size := fun π => π.size
  sound := fun π => dagResXor_sound π.proof

private def idxOfList : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, k => if x = k then 0 else idxOfList xs k + 1

private theorem idxOfList_lt_length {k : Nat} : ∀ {xs : List Nat}, k ∈ xs → idxOfList xs k < xs.length
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [idxOfList]
      split_ifs with heq
      · simp
      · have hmem : k ∈ xs := by
          rcases List.mem_cons.mp h with rfl | hxs
          · exact False.elim (heq rfl)
          · exact hxs
        exact Nat.succ_lt_succ (idxOfList_lt_length hmem)

private theorem getElem?_idxOfList {k : Nat} : ∀ {xs : List Nat},
    k ∈ xs → xs[idxOfList xs k]? = some k
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [idxOfList]
      split_ifs with heq
      · subst heq; rfl
      · have hmem : k ∈ xs := by
          rcases List.mem_cons.mp h with rfl | hxs
          · exact False.elim (heq rfl)
          · exact hxs
        exact getElem?_idxOfList hmem

private theorem idxOfList_inj_getElem? {i k : Nat} : ∀ {xs : List Nat},
    xs.Nodup → xs[i]? = some k → idxOfList xs k = i
  | [], _, h => by cases h
  | x :: xs, hnd, hi => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [idxOfList]
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; simp
      | succ i' =>
          simp only [List.getElem?_cons_succ] at hi
          have hne : x ≠ k := fun h => by
            subst h; exact hx_not (List.mem_of_getElem? hi)
          simp only [hne, ↓reduceIte]
          rw [idxOfList_inj_getElem? hxs_nd hi]

private theorem idxOfList_lt_of_gt {a b : Nat} : ∀ {xs : List Nat},
    xs.Pairwise (· > ·) → a ∈ xs → b ∈ xs → b < a → idxOfList xs a < idxOfList xs b
  | [], _, ha, _, _ => by cases ha
  | x :: xs, hpw, ha, hb, hba => by
      obtain ⟨hx_gt, hxs_pw⟩ := List.pairwise_cons.mp hpw
      dsimp only [idxOfList]
      by_cases hxa : x = a <;> by_cases hxb : x = b
      · subst hxa; subst hxb; omega
      · have hne : a ≠ b := hxa ▸ hxb; subst hxa; simp [hxb]
      · subst hxb
        have hamem : a ∈ xs := by
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact False.elim (hxa rfl)
          · exact hmem
        have hlt := hx_gt a hamem
        omega
      · have hamem : a ∈ xs := by
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact False.elim (hxa rfl)
          · exact hmem
        have hbmem : b ∈ xs := by
          rcases List.mem_cons.mp hb with rfl | hmem
          · exact False.elim (hxb rfl)
          · exact hmem
        simp only [hxa, hxb, ↓reduceIte]
        exact Nat.succ_lt_succ (idxOfList_lt_of_gt hxs_pw hamem hbmem hba)

private theorem dagXorStep_valid_indices {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (DAGResXorStep n)) (prev : List (LinClause n)),
      dagResXorStepsValid cnf prev steps = true →
      ∀ (j : Nat) (hj : j < steps.length),
        steps[j].isValid cnf (prev ++ (steps.take j).map DAGResXorStep.clause) = true
  | [], _, _, j, hj => by simp at hj
  | s :: rest, prev, hval, j, hj => by
      dsimp only [dagResXorStepsValid] at hval
      obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp hval
      cases j with
      | zero => simpa using hs
      | succ j' =>
          have hj' : j' < rest.length := by simp at hj; omega
          have ih := dagXorStep_valid_indices rest (prev ++ [s.clause]) hrest j' hj'
          simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using ih

private theorem dagXor_weaken_lt {n : Nat} {cnf : CNF n} (δ : DAGResXorProof cnf)
    {k : Nat} (hk : k < δ.steps.length) {idx : Nat} {C : LinClause n}
    {W : List (LinLit n × LinClause n)} (hstep : δ.steps[k] = .weaken idx C W) :
    idx < k := by
  have hv := dagXorStep_valid_indices δ.steps [] δ.valid k hk
  rw [hstep, List.nil_append] at hv
  dsimp only [DAGResXorStep.isValid] at hv
  by_contra hge
  have hlen : ((δ.steps.take k).map DAGResXorStep.clause).length ≤ idx := by
    rw [List.length_map, List.length_take]; omega
  rw [List.getElem?_eq_none hlen] at hv
  cases hv

private theorem dagXor_resolve_lt {n : Nat} {cnf : CNF n} (δ : DAGResXorProof cnf)
    {k : Nat} (hk : k < δ.steps.length) {l : LinLit n} {iL iR : Nat} {C : LinClause n}
    (hstep : δ.steps[k] = .resolve l iL iR C) : iL < k ∧ iR < k := by
  have hv := dagXorStep_valid_indices δ.steps [] δ.valid k hk
  rw [hstep, List.nil_append] at hv
  dsimp only [DAGResXorStep.isValid] at hv
  let prev := (δ.steps.take k).map DAGResXorStep.clause
  have hlen : prev.length ≤ k := by dsimp only [prev]; rw [List.length_map, List.length_take]; exact Nat.min_le_left _ _
  by_cases hL : iL < prev.length
  · by_cases hR : iR < prev.length
    · dsimp only [prev] at hL hR; rw [List.length_map, List.length_take] at hL hR; omega
    · change (match prev[iL]?, prev[iR]? with | some C₁, some C₂ => _ | _, _ => false) = true at hv
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hR)] at hv
      cases hgetL : prev[iL]? <;> simp [hgetL] at hv
  · change (match prev[iL]?, prev[iR]? with | some C₁, some C₂ => _ | _, _ => false) = true at hv
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hL)] at hv; cases hv

private theorem dagXorDirectUses_lt {n : Nat} {cnf : CNF n} (δ : DAGResXorProof cnf)
    {a b : Nat} (hb : b < δ.steps.length) (h : dagXorDirectUses δ.steps a b) : a < b := by
  dsimp only [dagXorDirectUses] at h
  rw [List.getElem?_eq_getElem hb] at h
  cases hst : δ.steps[b] with
  | axiomClause _ => rw [hst] at h; cases h
  | taut _ _ => rw [hst] at h; cases h
  | weaken idx C W =>
      rw [hst] at h; dsimp only at h; subst h
      exact dagXor_weaken_lt δ hb hst
  | resolve l iL iR C =>
      rw [hst] at h; dsimp only at h
      have hlt := dagXor_resolve_lt δ hb hst
      rcases h with rfl | rfl <;> omega

private theorem dagXorReach_le {n : Nat} {cnf : CNF n} (δ : DAGResXorProof cnf)
    {a b : Nat} (hb : b < δ.steps.length) (h : dagXorReach δ.steps a b) :
    a ≤ b ∧ a < δ.steps.length := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Nat.le_refl _, hb⟩
  | @head x y hxy _ ih =>
      obtain ⟨hyb, hylt⟩ := ih
      have hlt := dagXorDirectUses_lt δ hylt hxy
      exact ⟨Nat.le_trans (Nat.le_of_lt hlt) hyb, lt_trans hlt hylt⟩

private def followWeaken {n : Nat} (steps : List (DAGResXorStep n)) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
      match steps[k]? with
      | some (.weaken idx _ _) => if idx < k then followWeaken steps fuel idx else k
      | _ => k

private theorem followWeaken_spec {n : Nat} {cnf : CNF n} (δ : DAGResXorProof cnf) :
    ∀ (fuel k : Nat), k < δ.steps.length → k ≤ fuel →
      let r := followWeaken δ.steps fuel k
      r ≤ k ∧ r < δ.steps.length ∧
      (∀ idx C W, δ.steps[r]? ≠ some (.weaken idx C W)) ∧
      dagXorReach δ.steps r k ∧
      ∀ x : Assignment n,
        (∀ sk, δ.steps[k]? = some sk → sk.clause.eval x = false) →
        ∀ sr, δ.steps[r]? = some sr → sr.clause.eval x = false := by
  intro fuel
  induction fuel with
  | zero =>
      intro k hk hle
      have hk0 : k = 0 := by omega
      subst hk0
      have hv := dagXorStep_valid_indices δ.steps [] δ.valid 0 hk
      dsimp only [followWeaken, DAGResXorStep.isValid] at *
      refine ⟨Nat.le_refl _, hk, ?_, Relation.ReflTransGen.refl, fun x hk_ev sr hsr => hk_ev sr hsr⟩
      intro idx C W hw
      rw [List.getElem?_eq_getElem hk] at hw
      rw [Option.some.inj hw] at hv
      simp at hv
  | succ fuel' ih =>
      intro k hk hle
      dsimp only [followWeaken]
      rw [List.getElem?_eq_getElem hk]
      cases hst : δ.steps[k] with
      | weaken idx C W =>
          have hidx_lt : idx < k := dagXor_weaken_lt δ hk hst
          simp only [hidx_lt, ↓reduceIte]
          obtain ⟨hrle, hrlt, hnr, hreach, heval⟩ :=
            ih idx (lt_trans hidx_lt hk) (by omega)
          refine ⟨le_trans hrle (Nat.le_of_lt hidx_lt), hrlt, hnr, ?_, fun x hk_ev sr hsr => ?_⟩
          · refine Relation.ReflTransGen.trans hreach (Relation.ReflTransGen.single ?_)
            dsimp only [dagXorDirectUses]; rw [List.getElem?_eq_getElem hk, hst]
          · have hk_fal : C.eval x = false := hk_ev (.weaken idx C W) rfl
            have hv := dagXorStep_valid_indices δ.steps [] δ.valid k hk
            rw [hst, List.nil_append] at hv
            dsimp only [DAGResXorStep.isValid] at hv
            let prev := (δ.steps.take k).map DAGResXorStep.clause
            have hprev_eq : prev[idx]? = Option.map DAGResXorStep.clause δ.steps[idx]? := by
              dsimp only [prev]; rw [List.getElem?_map, List.getElem?_take_of_lt hidx_lt]
            change (match prev[idx]? with | some C₀ => isLinWeakenCert C₀ C W | none => false) = true at hv
            rw [hprev_eq, List.getElem?_eq_getElem (lt_trans hidx_lt hk)] at hv
            dsimp only [Option.map_some] at hv
            have hidx_fal : δ.steps[idx].clause.eval x = false := by
              cases h0 : δ.steps[idx].clause.eval x with
              | false => rfl
              | true =>
                  have hbad := isLinWeakenCert_sound hv h0
                  rw [hk_fal] at hbad; cases hbad
            exact heval x (fun s hs => by
              rw [List.getElem?_eq_getElem (lt_trans hidx_lt hk)] at hs
              cases hs; exact hidx_fal) sr hsr
      | axiomClause C =>
          refine ⟨Nat.le_refl _, hk, ?_, Relation.ReflTransGen.refl, fun x hk_ev sr hsr => ?_⟩
          · intro _ _ _ hw; rw [List.getElem?_eq_getElem hk, hst] at hw; cases hw
          · dsimp only at hsr; rw [List.getElem?_eq_getElem hk, hst] at hsr; exact hk_ev sr hsr
      | taut C S =>
          refine ⟨Nat.le_refl _, hk, ?_, Relation.ReflTransGen.refl, fun x hk_ev sr hsr => ?_⟩
          · intro _ _ _ hw; rw [List.getElem?_eq_getElem hk, hst] at hw; cases hw
          · dsimp only at hsr; rw [List.getElem?_eq_getElem hk, hst] at hsr; exact hk_ev sr hsr
      | resolve l iL iR C =>
          refine ⟨Nat.le_refl _, hk, ?_, Relation.ReflTransGen.refl, fun x hk_ev sr hsr => ?_⟩
          · intro _ _ _ hw; rw [List.getElem?_eq_getElem hk, hst] at hw; cases hw
          · dsimp only at hsr; rw [List.getElem?_eq_getElem hk, hst] at hsr; exact hk_ev sr hsr

/-- **Theorem 20 Part 1 (`gpt22_thm20_part1_resXor_to_linearBP`):**
Every `DAGResXorProof cnf` compiles without size increase (`S.size ≤ δ.size`) to a
`LinearBPSearchSolver cnf`, and if `δ` is regular (`IsRegularDAGResXor δ`), then `S.bp` is weakly
read-once (`IsWeaklyReadOnce S.bp`). -/
theorem gpt22_thm20_part1_resXor_to_linearBP {n : Nat} {cnf : CNF n} (δ : DAGResXorProof cnf) :
    ∃ S : LinearBPSearchSolver cnf,
      S.size ≤ δ.size ∧
      (IsRegularDAGResXor δ → IsWeaklyReadOnce S.bp) := by
  classical
  have hunsat : cnf.Unsatisfiable := dagResXor_sound δ
  have hexC : ∃ C_def : Clause n, C_def ∈ cnf := by
    have hfa := hunsat (fun _ => false)
    rw [Bool.eq_false_iff, ne_eq, CNF.eval_eq_true_iff] at hfa
    push Not at hfa
    obtain ⟨C_def, hC, _⟩ := hfa
    exact ⟨C_def, hC⟩
  obtain ⟨C_def, hC_def⟩ := hexC
  let N := δ.steps.length
  have hN : 0 < N := List.length_pos_of_ne_nil δ.nonempty
  let fw (k : Nat) : Nat := followWeaken δ.steps N k
  let r0 := fw (N - 1)
  obtain ⟨hr0_le, hr0_lt, hr0_nw, hr0_reach, hr0_eval⟩ :=
    followWeaken_spec δ N (N - 1) (Nat.sub_lt hN Nat.one_pos) (Nat.sub_le N 1)
  let isResBool (k : Nat) : Bool :=
    match δ.steps[k]? with
    | some (.resolve _ _ _ _) => true
    | _ => false
  let isLeafBool (k : Nat) : Bool :=
    match δ.steps[k]? with
    | some (.axiomClause _) => true
    | some (.taut _ _) => true
    | _ => false
  let innerIdxs : List Nat :=
    if isResBool r0 then ((List.range (r0 + 1)).reverse).filter isResBool else []
  let leafIdxsRaw : List Nat := (List.range N).filter isLeafBool
  let leafIdxs : List Nat :=
    if r0 ∈ leafIdxsRaw then r0 :: leafIdxsRaw.filter (· ≠ r0) else leafIdxsRaw
  have hdisj_nodup :
      innerIdxs.Nodup ∧ leafIdxs.Nodup ∧ List.Disjoint innerIdxs leafIdxs ∧
      (∀ k ∈ innerIdxs, k ≤ r0 ∧ k < N ∧ isResBool k = true) ∧
      (∀ k ∈ leafIdxs, k < N ∧ isLeafBool k = true) := by
    have hnd_rev : ((List.range (r0 + 1)).reverse).Nodup :=
      List.nodup_reverse.mpr List.nodup_range
    have hnd_in : innerIdxs.Nodup := by
      dsimp only [innerIdxs]; split_ifs
      · exact hnd_rev.filter _
      · exact List.nodup_nil
    have hnd_raw : leafIdxsRaw.Nodup := List.nodup_range.filter _
    have hnd_lf : leafIdxs.Nodup := by
      dsimp only [leafIdxs]; split_ifs with hm
      · refine List.nodup_cons.mpr ⟨fun h => ?_, hnd_raw.filter _⟩
        simp [List.mem_filter] at h
      · exact hnd_raw
    have hin_spec : ∀ k ∈ innerIdxs, k ≤ r0 ∧ k < N ∧ isResBool k = true := by
      intro k hk
      dsimp only [innerIdxs] at hk; split_ifs at hk
      · obtain ⟨hm, hb⟩ := List.mem_filter.mp hk
        rw [List.mem_reverse, List.mem_range] at hm
        exact ⟨Nat.lt_succ_iff.mp hm, lt_of_le_of_lt (Nat.lt_succ_iff.mp hm) hr0_lt, hb⟩
      · cases hk
    have hlf_spec : ∀ k ∈ leafIdxs, k < N ∧ isLeafBool k = true := by
      intro k hk
      dsimp only [leafIdxs] at hk; split_ifs at hk with hm
      · rcases List.mem_cons.mp hk with rfl | he
        · obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
          exact ⟨List.mem_range.mp h1, h2⟩
        · obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_filter.mp he).1
          exact ⟨List.mem_range.mp h1, h2⟩
      · obtain ⟨h1, h2⟩ := List.mem_filter.mp hk
        exact ⟨List.mem_range.mp h1, h2⟩
    refine ⟨hnd_in, hnd_lf, ?_, hin_spec, hlf_spec⟩
    intro k hki hkl
    have hr := (hin_spec k hki).2.2
    have hl := (hlf_spec k hkl).2
    dsimp only [isResBool, isLeafBool] at hr hl
    cases hst : δ.steps[k]? with
    | none => rw [hst] at hr; cases hr
    | some st => cases st <;> simp [hst] at hr hl
  obtain ⟨hnd_in, hnd_lf, hdisj_in_lf, hin_spec, hlf_spec⟩ := hdisj_nodup
  have hpw_in : innerIdxs.Pairwise (· > ·) := by
    dsimp only [innerIdxs]; split_ifs
    · refine List.Pairwise.filter _ ?_
      rw [List.pairwise_reverse]
      have hp : (List.range (r0 + 1)).Pairwise (· < ·) := by
        simpa [gt_iff_lt] using List.pairwise_lt_range (n := r0 + 1)
      exact hp.imp fun h => h
    · exact List.Pairwise.nil
  have h0_leaf : 0 ∈ leafIdxsRaw := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hN, ?_⟩
    have hv0 := dagXorStep_valid_indices δ.steps [] δ.valid 0 hN
    rw [List.nil_append] at hv0
    dsimp only [isLeafBool]
    rw [List.getElem?_eq_getElem hN]
    cases hst : δ.steps[0] with
    | axiomClause _ => rfl
    | taut _ _ => rfl
    | weaken _ _ _ => rw [hst] at hv0; simp [DAGResXorStep.isValid] at hv0
    | resolve _ _ _ _ => rw [hst] at hv0; simp [DAGResXorStep.isValid] at hv0
  have hleaf_pos : 0 < leafIdxs.length := by
    dsimp only [leafIdxs]; split_ifs with hm
    · simp
    · exact List.length_pos_of_ne_nil (List.ne_nil_of_mem h0_leaf)
  have hfw_mem : ∀ k : Nat, k < N → fw k ≤ r0 →
      (isResBool r0 = true → isResBool (fw k) = true → fw k ∈ innerIdxs) ∧
      (isLeafBool (fw k) = true → fw k ∈ leafIdxs) := by
    intro k hk hle
    obtain ⟨_, hflt, hnw, _, _⟩ := followWeaken_spec δ N k hk (Nat.le_of_lt hk)
    constructor
    · intro hr ht
      dsimp only [innerIdxs]; simp only [hr, ↓reduceIte]
      exact List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr (Nat.lt_succ_of_le hle)), ht⟩
    · intro ht
      have hraw : fw k ∈ leafIdxsRaw := List.mem_filter.mpr ⟨List.mem_range.mpr hflt, ht⟩
      dsimp only [leafIdxs]; split_ifs with hm
      · by_cases heq : fw k = r0
        · rw [heq]; exact List.mem_cons_self
        · right; exact List.mem_filter.mpr ⟨hraw, by simp [heq]⟩
      · exact hraw
  have hfw_res_or_leaf : ∀ k : Nat, k < N → isResBool (fw k) = true ∨ isLeafBool (fw k) = true := by
    intro k hk
    obtain ⟨_, hflt, hnw, _, _⟩ := followWeaken_spec δ N k hk (Nat.le_of_lt hk)
    dsimp only [isResBool, isLeafBool]
    rw [List.getElem?_eq_getElem hflt]
    cases hst : δ.steps[fw k] with
    | axiomClause _ => right; rfl
    | taut _ _ => right; rfl
    | weaken idx C W => exact False.elim (hnw idx C W (by rw [List.getElem?_eq_getElem hflt, hst]))
    | resolve _ _ _ _ => left; rfl
  let mapStep (m : Nat) : Nat :=
    if m ∈ innerIdxs then idxOfList innerIdxs m else innerIdxs.length + idxOfList leafIdxs m
  let getStepAt (u : Fin innerIdxs.length) :
      { p : LinLit n × Nat × Nat × LinClause n //
        δ.steps[innerIdxs[u.val]]? = some (.resolve p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        innerIdxs[u.val] < N ∧ innerIdxs[u.val] ≤ r0 ∧ p.2.1 < innerIdxs[u.val] ∧
        p.2.2.1 < innerIdxs[u.val] } :=
    let k := innerIdxs[u.val]
    have hk_mem : k ∈ innerIdxs := List.getElem_mem _
    have hk_sp := hin_spec k hk_mem
    match hst : δ.steps[k]'hk_sp.2.1 with
    | .resolve l iL iR C =>
        ⟨(l, iL, iR, C), by rw [List.getElem?_eq_getElem hk_sp.2.1, hst],
          hk_sp.2.1, hk_sp.1, (dagXor_resolve_lt δ hk_sp.2.1 hst).1,
          (dagXor_resolve_lt δ hk_sp.2.1 hst).2⟩
    | .axiomClause _ => False.elim (by
        have hr := hk_sp.2.2; dsimp only [isResBool] at hr
        rw [List.getElem?_eq_getElem hk_sp.2.1, hst] at hr; cases hr)
    | .taut _ _ => False.elim (by
        have hr := hk_sp.2.2; dsimp only [isResBool] at hr
        rw [List.getElem?_eq_getElem hk_sp.2.1, hst] at hr; cases hr)
    | .weaken _ _ _ => False.elim (by
        have hr := hk_sp.2.2; dsimp only [isResBool] at hr
        rw [List.getElem?_eq_getElem hk_sp.2.1, hst] at hr; cases hr)
  have htarget_bound : ∀ (u : Fin innerIdxs.length) (m : Nat),
      m < N → m < innerIdxs[u.val] →
      u.val < mapStep (fw m) ∧ mapStep (fw m) < innerIdxs.length + leafIdxs.length := by
    intro u m hmN hmlt
    have hu_mem : innerIdxs[u.val] ∈ innerIdxs := List.getElem_mem _
    have hu_sp := hin_spec _ hu_mem
    have hr0_res : isResBool r0 = true := by
      dsimp only [innerIdxs] at hu_mem; split_ifs at hu_mem with hr
      · exact hr
      · cases hu_mem
    obtain ⟨hfw_le, hfw_lt, _, _, _⟩ := followWeaken_spec δ N m hmN (Nat.le_of_lt hmN)
    have hfw_r0 : fw m ≤ r0 := le_trans hfw_le (le_trans (Nat.le_of_lt hmlt) hu_sp.1)
    have hlt_k : fw m < innerIdxs[u.val] := lt_of_le_of_lt hfw_le hmlt
    dsimp only [mapStep]
    rcases hfw_res_or_leaf m hmN with hres | hlf
    · have hmem : fw m ∈ innerIdxs := (hfw_mem m hmN hfw_r0).1 hr0_res hres
      simp only [hmem, ↓reduceIte]
      have hidx_u : idxOfList innerIdxs innerIdxs[u.val] = u.val :=
        idxOfList_inj_getElem? hnd_in (List.getElem?_eq_getElem u.isLt)
      have hlt_idx := idxOfList_lt_of_gt hpw_in hu_mem hmem hlt_k
      rw [hidx_u] at hlt_idx
      exact ⟨hlt_idx, lt_of_lt_of_le (idxOfList_lt_length hmem) (Nat.le_add_right _ _)⟩
    · have hlf_mem : fw m ∈ leafIdxs := (hfw_mem m hmN hfw_r0).2 hlf
      have hnot_in : fw m ∉ innerIdxs := fun h => hdisj_in_lf h hlf_mem
      simp only [hnot_in, ↓reduceIte]
      exact ⟨Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _),
        Nat.add_lt_add_left (idxOfList_lt_length hlf_mem) _⟩
  let bp : LinearBP n :=
    { numInner := innerIdxs.length
      numSinks := leafIdxs.length
      nonempty := Nat.lt_of_lt_of_le hleaf_pos (Nat.le_add_left _ _)
      nodes := fun u =>
        let p := (getStepAt u).1
        let cL := mapStep (fw p.2.1)
        let cR := mapStep (fw p.2.2.1)
        { query := p.1.vec
          child0 := if p.1.rhs then cL else cR
          child1 := if p.1.rhs then cR else cL }
      sinkLabel := fun _ => false
      child0_gt := fun u => by
        dsimp only
        have hp := (getStepAt u).2
        by_cases hr : (getStepAt u).1.1.rhs
        · simp only [hr, ↓reduceIte]
          exact (htarget_bound u _ (lt_trans hp.2.2.2.1 hp.2.1) hp.2.2.2.1).1
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          exact (htarget_bound u _ (lt_trans hp.2.2.2.2 hp.2.1) hp.2.2.2.2).1
      child0_lt := fun u => by
        dsimp only
        have hp := (getStepAt u).2
        by_cases hr : (getStepAt u).1.1.rhs
        · simp only [hr, ↓reduceIte]
          exact (htarget_bound u _ (lt_trans hp.2.2.2.1 hp.2.1) hp.2.2.2.1).2
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          exact (htarget_bound u _ (lt_trans hp.2.2.2.2 hp.2.1) hp.2.2.2.2).2
      child1_gt := fun u => by
        dsimp only
        have hp := (getStepAt u).2
        by_cases hr : (getStepAt u).1.1.rhs
        · simp only [hr, ↓reduceIte]
          exact (htarget_bound u _ (lt_trans hp.2.2.2.2 hp.2.1) hp.2.2.2.2).1
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          exact (htarget_bound u _ (lt_trans hp.2.2.2.1 hp.2.1) hp.2.2.2.1).1
      child1_lt := fun u => by
        dsimp only
        have hp := (getStepAt u).2
        by_cases hr : (getStepAt u).1.1.rhs
        · simp only [hr, ↓reduceIte]
          exact (htarget_bound u _ (lt_trans hp.2.2.2.2 hp.2.1) hp.2.2.2.2).2
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          exact (htarget_bound u _ (lt_trans hp.2.2.2.1 hp.2.1) hp.2.2.2.1).2 }
  let sinkClauseFn (s : Fin bp.numSinks) : Clause n :=
    match δ.steps[leafIdxs[s.val]]? with
    | some (.axiomClause C) => if C ∈ cnf then C else C_def
    | _ => C_def
  have hsink_mem : ∀ s : Fin bp.numSinks, sinkClauseFn s ∈ cnf := by
    intro s
    dsimp only [sinkClauseFn]
    cases h : δ.steps[leafIdxs[s.val]]? with
    | none => exact hC_def
    | some st =>
        cases st with
        | axiomClause C => dsimp only; split_ifs with hc; exact hc; exact hC_def
        | taut _ _ => exact hC_def
        | weaken _ _ _ => exact hC_def
        | resolve _ _ _ _ => exact hC_def
  let stepAtVertex (v : Nat) : Nat :=
    if hv : v < bp.numInner then innerIdxs[v]
    else if hs : v - bp.numInner < bp.numSinks then leafIdxs[v - bp.numInner]
    else 0
  have hroot_step : stepAtVertex 0 = r0 := by
    dsimp only [stepAtVertex, bp]
    split_ifs with h0 hs
    · have hr0_res : isResBool r0 = true := by
        have hm : innerIdxs[0] ∈ innerIdxs := List.getElem_mem _
        dsimp only [innerIdxs] at hm; split_ifs at hm with hr; exact hr; cases hm
      have hmem : r0 ∈ innerIdxs := by
        dsimp only [innerIdxs]; simp only [hr0_res, ↓reduceIte]
        exact List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr (Nat.lt_succ_self _)),
          hr0_res⟩
      have hge := (hin_spec innerIdxs[0] (List.getElem_mem _)).1
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact heq
      · exfalso
        have hlt_idx := idxOfList_lt_of_gt hpw_in hmem (List.getElem_mem _) hlt
        rw [idxOfList_inj_getElem? hnd_in (List.getElem?_eq_getElem h0)] at hlt_idx
        omega
    · have hr0_lf : isLeafBool r0 = true := by
        rcases hfw_res_or_leaf (N - 1) (Nat.sub_lt hN Nat.one_pos) with hr | hl
        · exfalso
          have hmem : r0 ∈ innerIdxs := by
            have hr' : isResBool r0 = true := hr
            dsimp only [innerIdxs]; simp only [hr', ↓reduceIte]
            exact List.mem_filter.mpr ⟨List.mem_reverse.mpr
              (List.mem_range.mpr (Nat.lt_succ_self r0)), hr'⟩
          have := List.length_pos_of_ne_nil (List.ne_nil_of_mem hmem)
          omega
        · exact hl
      have hraw : r0 ∈ leafIdxsRaw := List.mem_filter.mpr ⟨List.mem_range.mpr hr0_lt, hr0_lf⟩
      dsimp only [leafIdxs]; simp only [hraw, ↓reduceIte]
      have hsub : 0 - innerIdxs.length = 0 := by omega
      simp [hsub]
    · exfalso; omega
  have hstep_map : ∀ {v : Nat} (_hv : v < bp.size) {u : Nat} (hu : u < bp.numInner)
      (br : Bool) (_hc : bp.child ⟨u, hu⟩ br = v),
      ∃ p : LinLit n × Nat × Nat × LinClause n,
        δ.steps[stepAtVertex u]? = some (.resolve p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        ((stepAtVertex v = fw p.2.1 ∧
          (∀ x : Assignment n, f2Dot (bp.nodes ⟨u, hu⟩).query x = br → p.1.eval x = false)) ∨
         (stepAtVertex v = fw p.2.2.1 ∧
          (∀ x : Assignment n, f2Dot (bp.nodes ⟨u, hu⟩).query x = br → p.1.eval x = true))) := by
    intro v hv u hu br hc
    let hget := getStepAt ⟨u, hu⟩
    have hstep_u : stepAtVertex u = innerIdxs[u] := by
      dsimp only [stepAtVertex]; simp only [hu, ↓reduceDIte]
    refine ⟨hget.1, by rw [hstep_u]; exact hget.2.1, ?_⟩
    have hmap_eq : ∀ {m : Nat}, m < N → m < innerIdxs[u] →
        stepAtVertex (mapStep (fw m)) = fw m := by
      intro m hmN hmlt
      have hr0_res : isResBool r0 = true := by
        have hm := List.getElem_mem (l := innerIdxs) hu
        dsimp only [innerIdxs] at hm; split_ifs at hm with hr; exact hr; cases hm
      obtain ⟨hfw_le, _⟩ := followWeaken_spec δ N m hmN (Nat.le_of_lt hmN)
      have hfw_r0 : fw m ≤ r0 := le_trans hfw_le (le_trans (Nat.le_of_lt hmlt) hget.2.2.2.1)
      dsimp only [mapStep]
      rcases hfw_res_or_leaf m hmN with hr | hl
      · have hmem : fw m ∈ innerIdxs := (hfw_mem m hmN hfw_r0).1 hr0_res hr
        simp only [hmem, ↓reduceIte]
        dsimp only [stepAtVertex, bp]
        have hidx_lt : idxOfList innerIdxs (fw m) < innerIdxs.length := idxOfList_lt_length hmem
        simp only [hidx_lt, ↓reduceDIte]
        exact Option.some.inj ((List.getElem?_eq_getElem hidx_lt).symm.trans
          (getElem?_idxOfList hmem))
      · have hmem : fw m ∈ leafIdxs := (hfw_mem m hmN hfw_r0).2 hl
        have hnot : fw m ∉ innerIdxs := fun h => hdisj_in_lf h hmem
        simp only [hnot, ↓reduceIte]
        dsimp only [stepAtVertex, bp]
        have hnot_lt : ¬ (innerIdxs.length + idxOfList leafIdxs (fw m) < innerIdxs.length) := by
          omega
        have hsub : innerIdxs.length + idxOfList leafIdxs (fw m) - innerIdxs.length <
            leafIdxs.length := by
          rw [Nat.add_sub_cancel_left]; exact idxOfList_lt_length hmem
        simp only [hnot_lt, ↓reduceDIte, hsub]
        have hget_lf : leafIdxs[idxOfList leafIdxs (fw m)] = fw m :=
          Option.some.inj ((List.getElem?_eq_getElem (idxOfList_lt_length hmem)).symm.trans
            (getElem?_idxOfList hmem))
        simp [hget_lf]
    have hL_eq : stepAtVertex (mapStep (fw hget.1.2.1)) = fw hget.1.2.1 :=
      hmap_eq (lt_trans hget.2.2.2.2.1 hget.2.2.1) hget.2.2.2.2.1
    have hR_eq : stepAtVertex (mapStep (fw hget.1.2.2.1)) = fw hget.1.2.2.1 :=
      hmap_eq (lt_trans hget.2.2.2.2.2 hget.2.2.1) hget.2.2.2.2.2
    have hq_eq : (bp.nodes ⟨u, hu⟩).query = hget.1.1.vec := rfl
    have hget_eq : getStepAt ⟨u, hu⟩ = hget := rfl
    dsimp only [LinearBP.child, bp] at hc
    rw [hget_eq] at hc
    cases hrhs : hget.1.1.rhs <;> cases br
    · right; simp only [hrhs, Bool.false_eq_true, ↓reduceIte] at hc
      rw [← hc, hR_eq]; refine ⟨rfl, fun x hx => ?_⟩
      rw [hq_eq] at hx; rw [linLit_eval_iff_f2Dot, hx, hrhs]
    · left; simp only [hrhs, Bool.false_eq_true, ↓reduceIte] at hc
      rw [← hc, hL_eq]; refine ⟨rfl, fun x hx => ?_⟩
      rw [hq_eq] at hx
      cases hval : hget.1.1.eval x
      · rfl
      · rw [linLit_eval_iff_f2Dot, hx, hrhs] at hval; cases hval
    · left; simp only [hrhs, Bool.false_eq_true, ↓reduceIte] at hc
      rw [← hc, hL_eq]; refine ⟨rfl, fun x hx => ?_⟩
      rw [hq_eq] at hx
      cases hval : hget.1.1.eval x
      · rfl
      · rw [linLit_eval_iff_f2Dot, hx, hrhs] at hval; cases hval
    · right; simp only [hrhs, Bool.false_eq_true, ↓reduceIte] at hc
      rw [← hc, hR_eq]; refine ⟨rfl, fun x hx => ?_⟩
      rw [hq_eq] at hx; rw [linLit_eval_iff_f2Dot, hx, hrhs]
  have hstrict_of_reach_dir : ∀ {a b c : Nat},
      dagXorReach δ.steps a b → dagXorDirectUses δ.steps b c → dagXorStrictReach δ.steps a c := by
    intro a b c hab hbc
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨c, hbc, Relation.ReflTransGen.refl⟩
    | @head x y hxy hyb _ =>
        exact ⟨y, hxy, hyb.trans (Relation.ReflTransGen.single hbc)⟩
  have hstrict_trans_l : ∀ {a b c : Nat},
      dagXorReach δ.steps a b → dagXorStrictReach δ.steps b c → dagXorStrictReach δ.steps a c := by
    intro a b c hab ⟨k, hbk, hkc⟩
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨k, hbk, hkc⟩
    | @head x y hxy hyb _ => exact ⟨y, hxy, hyb.trans ((Relation.ReflTransGen.single hbk).trans hkc)⟩
  have hpath_reach : ∀ {a b : Nat} (p : BPPath bp a b),
      stepAtVertex a < N →
      stepAtVertex b < N ∧
      dagXorReach δ.steps (stepAtVertex b) (stepAtVertex a) ∧
      p.querySpan ≤ Submodule.span (ZMod 2)
        { w | ∃ (j : Nat) (hj : j < N) (l' : LinLit n) (jL jR : Nat) (C' : LinClause n),
            δ.steps[j] = .resolve l' jL jR C' ∧
            dagXorStrictReach δ.steps (stepAtVertex b) j ∧
            dagXorReach δ.steps j (stepAtVertex a) ∧ w = vecZMod l'.vec } := by
    intro a b p
    induction p with
    | nil _ _ =>
        intro haN
        refine ⟨haN, Relation.ReflTransGen.refl, ?_⟩
        dsimp only [BPPath.querySpan, BPPath.queries]
        have hemp : { w : Fin n → ZMod 2 | ∃ q ∈ ([] : List (Assignment n)), w = vecZMod q } = ∅ := by
          ext; simp
        rw [hemp, Submodule.span_empty]; exact bot_le
    | @cons u w v hu br hc rest ih =>
        intro huN
        obtain ⟨p_res, hres_u, hLR⟩ := hstep_map rest.start_lt hu br hc
        have hu_resolve : δ.steps[stepAtVertex u] =
            .resolve p_res.1 p_res.2.1 p_res.2.2.1 p_res.2.2.2 :=
          Option.some.inj ((List.getElem?_eq_getElem huN).symm.trans hres_u)
        have hlt_LR := dagXor_resolve_lt δ huN hu_resolve
        have hwN_and_strict : stepAtVertex w < N ∧
            dagXorStrictReach δ.steps (stepAtVertex w) (stepAtVertex u) := by
          rcases hLR with ⟨hw_eq, _⟩ | ⟨hw_eq, _⟩
          · have hm_lt := lt_trans hlt_LR.1 huN
            obtain ⟨_, hflt, _, hreach_fw, _⟩ := followWeaken_spec δ N p_res.2.1 hm_lt hm_lt.le
            have hdir : dagXorDirectUses δ.steps p_res.2.1 (stepAtVertex u) := by
              dsimp only [dagXorDirectUses]; rw [hres_u]; exact Or.inl rfl
            rw [hw_eq]
            exact ⟨hflt, hstrict_of_reach_dir hreach_fw hdir⟩
          · have hm_lt := lt_trans hlt_LR.2 huN
            obtain ⟨_, hflt, _, hreach_fw, _⟩ := followWeaken_spec δ N p_res.2.2.1 hm_lt hm_lt.le
            have hdir : dagXorDirectUses δ.steps p_res.2.2.1 (stepAtVertex u) := by
              dsimp only [dagXorDirectUses]; rw [hres_u]; exact Or.inr rfl
            rw [hw_eq]
            exact ⟨hflt, hstrict_of_reach_dir hreach_fw hdir⟩
        have hw_reach_u : dagXorReach δ.steps (stepAtVertex w) (stepAtVertex u) :=
          (Relation.ReflTransGen.single hwN_and_strict.2.choose_spec.1).trans
            hwN_and_strict.2.choose_spec.2
        obtain ⟨hvN, hv_reach_w, hrest_span⟩ := ih hwN_and_strict.1
        refine ⟨hvN, hv_reach_w.trans hw_reach_u, ?_⟩
        dsimp only [BPPath.querySpan, BPPath.queries]
        refine Submodule.span_le.mpr ?_
        rintro z ⟨q, hq, rfl⟩
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · have hstep_u_eq : stepAtVertex u = innerIdxs[u] := by
            dsimp only [stepAtVertex]; simp only [hu, ↓reduceDIte]
          let hget := getStepAt ⟨u, hu⟩
          have hst_eq : p_res.1 = hget.1.1 := by
            have h1 := hres_u; rw [hstep_u_eq, hget.2.1] at h1
            exact (DAGResXorStep.resolve.inj (Option.some.inj h1)).1.symm
          have hq_u : (bp.nodes ⟨u, hu⟩).query = p_res.1.vec := by
            change hget.1.1.vec = p_res.1.vec; rw [hst_eq]
          refine Submodule.subset_span ⟨stepAtVertex u, huN, p_res.1, p_res.2.1, p_res.2.2.1,
            p_res.2.2.2, hu_resolve, hstrict_trans_l hv_reach_w hwN_and_strict.2,
            Relation.ReflTransGen.refl, congrArg vecZMod hq_u⟩
        · have hz_rest : vecZMod q ∈ rest.querySpan :=
            Submodule.subset_span ⟨q, hq_rest, rfl⟩
          have hz_gen := hrest_span hz_rest
          refine Submodule.span_mono ?_ hz_gen
          rintro z' ⟨j, hj, l', jL, jR, C', hj_res, hstrict_j, hj_w, rfl⟩
          exact ⟨j, hj, l', jL, jR, C', hj_res, hstrict_j, hj_w.trans hw_reach_u, rfl⟩
  have hpath_eval : ∀ {a b : Nat} (p : BPPath bp a b) (x : Assignment n),
      stepAtVertex a < N →
      (∀ st, δ.steps[stepAtVertex a]? = some st → st.clause.eval x = false) →
      p.accepts x = true →
      ∀ st, δ.steps[stepAtVertex b]? = some st → st.clause.eval x = false := by
    intro a b p
    induction p with
    | nil _ _ => intro _ _ ha_ev _ st hst; exact ha_ev st hst
    | @cons u w v hu br hc rest ih =>
        intro x huN hu_ev hacc st_v hst_v
        dsimp only [BPPath.accepts] at hacc
        obtain ⟨hqx, hrest⟩ := Bool.and_eq_true_iff.mp hacc
        have hqx' : f2Dot (bp.nodes ⟨u, hu⟩).query x = br := of_decide_eq_true hqx
        obtain ⟨p_res, hres_u, hLR⟩ := hstep_map rest.start_lt hu br hc
        have hu_resolve : δ.steps[stepAtVertex u] =
            .resolve p_res.1 p_res.2.1 p_res.2.2.1 p_res.2.2.2 :=
          Option.some.inj ((List.getElem?_eq_getElem huN).symm.trans hres_u)
        have hC_fal : p_res.2.2.2.eval x = false :=
          hu_ev (.resolve p_res.1 p_res.2.1 p_res.2.2.1 p_res.2.2.2) hres_u
        have hv_valid := dagXorStep_valid_indices δ.steps [] δ.valid (stepAtVertex u) huN
        rw [hu_resolve, List.nil_append] at hv_valid
        dsimp only [DAGResXorStep.isValid] at hv_valid
        have hlt_LR := dagXor_resolve_lt δ huN hu_resolve
        let prev := (δ.steps.take (stepAtVertex u)).map DAGResXorStep.clause
        have hgetL : prev[p_res.2.1]? = some δ.steps[p_res.2.1].clause := by
          dsimp only [prev]
          rw [List.getElem?_map, List.getElem?_take_of_lt hlt_LR.1,
            List.getElem?_eq_getElem (lt_trans hlt_LR.1 huN)]; rfl
        have hgetR : prev[p_res.2.2.1]? = some δ.steps[p_res.2.2.1].clause := by
          dsimp only [prev]
          rw [List.getElem?_map, List.getElem?_take_of_lt hlt_LR.2,
            List.getElem?_eq_getElem (lt_trans hlt_LR.2 huN)]; rfl
        change (match prev[p_res.2.1]?, prev[p_res.2.2.1]? with
          | some C₁, some C₂ => _ | _, _ => false) = true at hv_valid
        rw [hgetL, hgetR] at hv_valid
        obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hv_valid
        obtain ⟨_, h3⟩ := Bool.and_eq_true_iff.mp h123
        have hC1_sub : ∀ e ∈ δ.steps[p_res.2.1].clause, e = p_res.1 ∨ e ∈ p_res.2.2.2 := by
          intro e he
          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h3 e he) with h | h
          · left; exact of_decide_eq_true h
          · right; exact of_decide_eq_true h
        have hC2_sub : ∀ e ∈ δ.steps[p_res.2.2.1].clause, e = p_res.1.neg ∨ e ∈ p_res.2.2.2 := by
          intro e he
          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h4 e he) with h | h
          · left; exact of_decide_eq_true h
          · right; exact of_decide_eq_true h
        rcases hLR with ⟨hw_eq, hpf⟩ | ⟨hw_eq, hpt⟩
        · have hlF := hpf x hqx'
          have hC1_fal : δ.steps[p_res.2.1].clause.eval x = false := by
            rw [linClause_eval_eq_false_iff]
            intro e he
            rcases hC1_sub e he with rfl | heC
            · exact hlF
            · exact (linClause_eval_eq_false_iff _ _).mp hC_fal e heC
          have hm_lt := lt_trans hlt_LR.1 huN
          obtain ⟨_, hwN, _, _, heval_fw⟩ := followWeaken_spec δ N p_res.2.1 hm_lt hm_lt.le
          have hw_fal : ∀ st, δ.steps[stepAtVertex w]? = some st → st.clause.eval x = false := by
            rw [hw_eq]
            exact heval_fw x (fun st hst => by
              rw [List.getElem?_eq_getElem hm_lt] at hst; cases hst; exact hC1_fal)
          exact ih x (hw_eq ▸ hwN) hw_fal hrest st_v hst_v
        · have hlT := hpt x hqx'
          have hC2_fal : δ.steps[p_res.2.2.1].clause.eval x = false := by
            rw [linClause_eval_eq_false_iff]
            intro e he
            rcases hC2_sub e he with rfl | heC
            · rw [LinLit.eval_neg, hlT]; rfl
            · exact (linClause_eval_eq_false_iff _ _).mp hC_fal e heC
          have hm_lt := lt_trans hlt_LR.2 huN
          obtain ⟨_, hwN, _, _, heval_fw⟩ := followWeaken_spec δ N p_res.2.2.1 hm_lt hm_lt.le
          have hw_fal : ∀ st, δ.steps[stepAtVertex w]? = some st → st.clause.eval x = false := by
            rw [hw_eq]
            exact heval_fw x (fun st hst => by
              rw [List.getElem?_eq_getElem hm_lt] at hst; cases hst; exact hC2_fal)
          exact ih x (hw_eq ▸ hwN) hw_fal hrest st_v hst_v
  have hr0_fal_of_root : ∀ x : Assignment n,
      ∀ st, δ.steps[stepAtVertex 0]? = some st → st.clause.eval x = false := by
    intro x st hst
    rw [hroot_step] at hst
    have hlast_fal : ∀ sl, δ.steps[N - 1]? = some sl → sl.clause.eval x = false := by
      intro sl hsl
      have hgl : sl = δ.steps.getLast δ.nonempty := Option.some.inj (hsl.symm.trans (by
        rw [List.getLast_eq_getElem, List.getElem?_eq_getElem (Nat.sub_lt hN Nat.one_pos)]))
      rw [hgl, δ.last_nil]; rfl
    exact hr0_eval x hlast_fal st hst
  have hbp_falsifies : ∀ (s : Nat) (hs : s < bp.numSinks) (p : BPPath bp 0 (bp.numInner + s))
      (x : Assignment n), p.accepts x = true → (sinkClauseFn ⟨s, hs⟩).eval x = false := by
    intro s hs p x hacc
    have hstep_s : stepAtVertex (bp.numInner + s) = leafIdxs[s] := by
      dsimp only [stepAtVertex]
      have hnot : ¬ (bp.numInner + s < bp.numInner) := by omega
      have hsub : bp.numInner + s - bp.numInner = s := Nat.add_sub_cancel_left _ _
      simp [hnot, hsub, hs]
    have h0N : stepAtVertex 0 < N := hroot_step ▸ hr0_lt
    have hev := hpath_eval p x h0N (hr0_fal_of_root x) hacc
    rw [hstep_s] at hev
    have hlf_sp := hlf_spec leafIdxs[s] (List.getElem_mem _)
    have hlf_lt := hlf_sp.1
    dsimp only [sinkClauseFn]
    rw [List.getElem?_eq_getElem hlf_lt]
    cases hst : δ.steps[leafIdxs[s]] with
    | axiomClause C =>
        have hfal := hev (.axiomClause C) (by rw [List.getElem?_eq_getElem hlf_lt, hst])
        dsimp only [DAGResXorStep.clause] at hfal
        rw [eval_clauseToLinClause] at hfal
        have hv := dagXorStep_valid_indices δ.steps [] δ.valid leafIdxs[s] hlf_lt
        rw [hst] at hv; dsimp only [DAGResXorStep.isValid] at hv
        simp only [of_decide_eq_true hv, ↓reduceIte]
        exact hfal
    | taut C S =>
        exfalso
        have hfal := hev (.taut C S) (by rw [List.getElem?_eq_getElem hlf_lt, hst])
        dsimp only [DAGResXorStep.clause] at hfal
        have hv := dagXorStep_valid_indices δ.steps [] δ.valid leafIdxs[s] hlf_lt
        rw [hst] at hv; dsimp only [DAGResXorStep.isValid] at hv
        rw [isLinTautCert_sound hv x] at hfal
        cases hfal
    | weaken _ _ _ =>
        exfalso; have h2 := hlf_sp.2; dsimp only [isLeafBool] at h2
        rw [List.getElem?_eq_getElem hlf_lt, hst] at h2; cases h2
    | resolve _ _ _ _ =>
        exfalso; have h2 := hlf_sp.2; dsimp only [isLeafBool] at h2
        rw [List.getElem?_eq_getElem hlf_lt, hst] at h2; cases h2
  refine ⟨⟨bp, sinkClauseFn, hsink_mem, hbp_falsifies⟩, ?_, fun hreg u hu => ?_⟩
  · change innerIdxs.length + leafIdxs.length ≤ N
    have hnodup : (innerIdxs ++ leafIdxs).Nodup :=
      List.nodup_append.mpr ⟨hnd_in, hnd_lf, fun a ha b hb hab => hdisj_in_lf ha (hab ▸ hb)⟩
    have hsub : ∀ k ∈ innerIdxs ++ leafIdxs, k ∈ List.range N := by
      intro k hk
      rcases List.mem_append.mp hk with h1 | h2
      · exact List.mem_range.mpr (hin_spec k h1).2.1
      · exact List.mem_range.mpr (hlf_spec k h2).1
    have hcard : ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ k ∈ l₁, k ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a t ih =>
          intro l₂ hnd hs
          obtain ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd
          have ha_in := hs a List.mem_cons_self
          have ht_in : ∀ k ∈ t, k ∈ l₂.erase a := fun k hk =>
            (List.mem_erase_of_ne (fun he => ha_not (by subst he; exact hk))).mpr
              (hs k (List.mem_cons_of_mem _ hk))
          have ih_le := ih (l₂.erase a) ht_nd ht_in
          have hlen_er := List.length_erase_of_mem ha_in
          have hpos : 0 < l₂.length := List.length_pos_of_mem ha_in
          simp only [List.length_cons]; omega
    have hle := hcard (innerIdxs ++ leafIdxs) (List.range N) hnodup hsub
    rw [List.length_append, List.length_range] at hle; exact hle
  · have h0N : stepAtVertex 0 < N := hroot_step ▸ hr0_lt
    have hu_eq : stepAtVertex u.val = innerIdxs[u.val] := by
      dsimp only [stepAtVertex]; simp [u.isLt]
    have huN : stepAtVertex u.val < N := by
      rw [hu_eq]; exact (hin_spec _ (List.getElem_mem _)).2.1
    let hget := getStepAt u
    have hres_u' : δ.steps[stepAtVertex u.val] =
        .resolve hget.1.1 hget.1.2.1 hget.1.2.2.1 hget.1.2.2.2 :=
      Option.some.inj ((List.getElem?_eq_getElem huN).symm.trans (by rw [hu_eq]; exact hget.2.1))
    obtain ⟨p₀⟩ := hu
    have hu_reach_last : dagXorReach δ.steps (stepAtVertex u.val) (N - 1) := by
      have hp_reach := (hpath_reach p₀ h0N).2.1
      rw [hroot_step] at hp_reach
      exact hp_reach.trans hr0_reach
    have hnot_anc := hreg (stepAtVertex u.val) huN hget.1.1 hget.1.2.1 hget.1.2.2.1
      hget.1.2.2.2 hres_u' hu_reach_last
    intro hmem
    change vecZMod hget.1.1.vec ∈ PreSubspace bp u.val at hmem
    apply hnot_anc
    refine Submodule.span_le.mpr ?_ hmem
    rintro z ⟨u', br', ⟨p0u'⟩, ⟨pu'u⟩, rfl⟩
    let p_via := p0u'.append (.cons u'.isLt br' rfl pu'u)
    have hspan_via := (hpath_reach p_via h0N).2.2
    have hsub_anc : p_via.querySpan ≤ dagXorAncSpan δ (stepAtVertex u.val) := by
      refine hspan_via.trans (Submodule.span_mono ?_)
      rintro w ⟨j, hj, l', jL, jR, C', hj_res, hstrict_j, hj_r0, rfl⟩
      rw [hroot_step] at hj_r0
      exact ⟨j, hj, l', jL, jR, C', hj_res, hstrict_j, hj_r0.trans hr0_reach, rfl⟩
    have hq_mem : (bp.nodes u').query ∈ p_via.queries := by
      dsimp only [p_via]; rw [BPPath.append_queries]
      exact List.mem_append_right _ List.mem_cons_self
    exact hsub_anc (Submodule.subset_span ⟨_, hq_mem, rfl⟩)

/-- **Refutation of `Theorem 20` Part 2 Case-1 Literal Preservation (`[F-GPT22-5]`):**
On `n = 2`, at node `v` with `Pre(v) = span{e₀}` querying `q = e₁`, the child clause
`C_u = [⟨e₀ ⊕ e₁, true⟩]` has `e₀ ⊕ e₁ ∈ span{e₀, e₁} \ span{e₀}`, violating Invariant 1
if kept unprojected, and dropping the guard `⟨e₁, true⟩` is semantically unsound (`(false, true)`
falsifies `[⟨e₀, true⟩]` while satisfying `C_u`). Projecting via `f2Add _ q` with guard
`⟨e₁, true⟩` produces a valid `isLinWeakenCert` whose non-pivot literal lies in `span{e₀}`. -/
theorem thm20_case1_three_node_counterexample :
    let e0 : F2Vec 2 := f2Unit 2 ⟨0, by decide⟩
    let e1 : F2Vec 2 := f2Unit 2 ⟨1, by decide⟩
    let preV : LinearSubspace 2 := Submodule.span (ZMod 2) {vecZMod e0}
    let l0 : LinLit 2 := ⟨f2Add e0 e1, true⟩
    let lProj : LinLit 2 := ⟨e0, true⟩
    let guard : LinLit 2 := ⟨e1, true⟩
    (vecZMod l0.vec ∉ preV ∧
      vecZMod l0.vec ∈ preV ⊔ Submodule.span (ZMod 2) {vecZMod e1}) ∧
    (∃ x : F2Vec 2, LinClause.eval [l0] x = true ∧ LinClause.eval [lProj] x = false) ∧
    (isLinWeakenCert [l0] [guard, lProj] [(l0, [guard, lProj])] = true ∧
      vecZMod lProj.vec ∈ preV) := by
  let e0 : F2Vec 2 := f2Unit 2 ⟨0, by decide⟩
  let e1 : F2Vec 2 := f2Unit 2 ⟨1, by decide⟩
  let preV : LinearSubspace 2 := Submodule.span (ZMod 2) {vecZMod e0}
  let l0 : LinLit 2 := ⟨f2Add e0 e1, true⟩
  let lProj : LinLit 2 := ⟨e0, true⟩
  let guard : LinLit 2 := ⟨e1, true⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, Submodule.subset_span (Set.mem_singleton _)⟩
  · intro hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc1 := congrFun hc ⟨1, by decide⟩
    rcases zmod2_eq_one_or_zero c with rfl | rfl <;>
      revert hc1 <;> decide
  · have hsum : vecZMod l0.vec = vecZMod e0 + vecZMod e1 := by
      change vecZMod (vecXor e0 e1) = _; rw [vecZMod_xor]
    rw [hsum]
    exact Submodule.add_mem_sup (Submodule.subset_span (Set.mem_singleton _))
      (Submodule.subset_span (Set.mem_singleton _))
  · refine ⟨fun i => decide (i.val = 1), by decide, by decide⟩
  · have hls : linNegSum [guard, lProj] = l0.neg := by
      dsimp only [linNegSum, LinLit.add, LinLit.neg, guard, lProj, l0]
      congr 1
      funext i; fin_cases i <;> decide
    dsimp only [isLinWeakenCert]
    rw [List.all_cons, List.all_nil, Bool.and_true]
    refine List.any_eq_true.mpr ⟨(l0, [guard, lProj]), List.mem_cons_self, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨⟨rfl, fun d hd => ?_⟩, hls⟩
    dsimp only [guard, lProj, e0, e1] at hd ⊢
    rcases hd with rfl | rfl <;> simp

private noncomputable def projLit {n : Nat} (Pre : LinearSubspace n) (q : Assignment n)
    (br : Bool) (l : LinLit n) : LinLit n :=
  letI := Classical.propDecidable (vecZMod l.vec ∈ Pre)
  if vecZMod l.vec ∈ Pre then l else ⟨f2Add l.vec q, xor l.rhs br⟩

private theorem projLit_spec {n : Nat} (Pre : LinearSubspace n) (q : Assignment n)
    (br : Bool) (l : LinLit n)
    (hmem : vecZMod l.vec ∈ Pre ⊔ Submodule.span (ZMod 2) {vecZMod q}) :
    vecZMod (projLit Pre q br l).vec ∈ Pre ∧
    (∀ x : Assignment n, f2Dot q x = br → (projLit Pre q br l).eval x = l.eval x) ∧
    (vecZMod l.vec ∈ Pre → projLit Pre q br l = l) := by
  let := Classical.propDecidable (vecZMod l.vec ∈ Pre)
  by_cases hpre : vecZMod l.vec ∈ Pre
  · refine ⟨by simp [projLit, hpre], fun _ _ => by simp [projLit, hpre],
      fun _ => by simp [projLit, hpre]⟩
  · refine ⟨?_, fun x hx => ?_, fun h => False.elim (hpre h)⟩
    · simp only [projLit, hpre, ↓reduceIte]
      rcases Submodule.mem_sup.mp hmem with ⟨a, ha, s, hs, heq⟩
      rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
      rcases zmod2_eq_one_or_zero c with rfl | rfl
      · exfalso; apply hpre
        rw [← heq, zero_smul, add_zero]; exact ha
      · have heq' : vecZMod (f2Add l.vec q) = a := by
          change vecZMod (vecXor l.vec q) = a
          rw [vecZMod_xor, ← heq, one_smul]
          ext i; dsimp only [Pi.add_apply]
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [add_assoc, ← two_mul, h2, zero_mul, add_zero]
        rw [heq']; exact ha
    · simp only [projLit, hpre, ↓reduceIte]
      rw [Bool.eq_iff_iff, linLit_eval_iff_f2Dot, linLit_eval_iff_f2Dot]
      change f2Dot (vecXor l.vec q) x = (l.rhs ^^ br) ↔ f2Dot l.vec x = l.rhs
      rw [f2Dot_xor_left, hx]
      cases f2Dot l.vec x <;> cases l.rhs <;> cases br <;> simp

private theorem linNegSum_projLit_cert {n : Nat} (Pre : LinearSubspace n) (q : Assignment n)
    (br : Bool) (C : LinClause n)
    (hmem : ∀ l ∈ C, vecZMod l.vec ∈ Pre ⊔ Submodule.span (ZMod 2) {vecZMod q}) :
    let C' := C.map (projLit Pre q br)
    let guard : LinLit n := ⟨q, !br⟩
    let cert : List (LinLit n × LinClause n) :=
      C.map fun l =>
        letI := Classical.propDecidable (vecZMod l.vec ∈ Pre)
        if vecZMod l.vec ∈ Pre then (l, [l]) else (l, [projLit Pre q br l, guard])
    isLinWeakenCert C (guard :: C') cert = true ∧
    (∀ l ∈ C', vecZMod l.vec ∈ Pre) := by
  classical
  intro C' guard cert
  constructor
  · dsimp only [isLinWeakenCert]
    rw [List.all_eq_true]
    intro l hl
    refine List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
    by_cases hpre : vecZMod l.vec ∈ Pre
    · simp only [hpre, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      have hl' : l ∈ C' := List.mem_map.mpr ⟨l, hl, by simp [projLit, hpre]⟩
      refine ⟨⟨trivial, fun d hd => by
        rcases List.mem_singleton.mp hd with rfl; exact List.mem_cons_of_mem _ hl'⟩, ?_⟩
      dsimp only [linNegSum, LinLit.add, LinLit.neg]
      congr 1; exact f2Add_zero_right _; exact Bool.xor_false _
    · simp only [hpre, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      have hl' : projLit Pre q br l ∈ C' := List.mem_map.mpr ⟨l, hl, rfl⟩
      refine ⟨⟨trivial, fun d hd => ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hd with rfl | h2
        · exact List.mem_cons_of_mem _ hl'
        · rcases List.mem_singleton.mp h2 with rfl
          exact List.mem_cons_self
      · dsimp only [linNegSum, LinLit.add, LinLit.neg, projLit, guard]
        simp only [hpre, ↓reduceIte]
        congr 1
        · funext i; simp only [f2Add, f2Zero]
          cases l.vec i <;> cases q i <;> rfl
        · cases l.rhs <;> cases br <;> decide
  · intro l' hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    exact (projLit_spec Pre q br l (hmem l hl)).1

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

private theorem orth_f2Dot_eq_false {n : Nat} {V : LinearSubspace n} {δ r : Assignment n}
    (hδ : vecZMod δ ∈ orthComp V) (hr : vecZMod r ∈ V) :
    f2Dot r δ = false :=
  (f2Dot_eq_false_iff_dot r δ).mpr (by
    rw [dotProduct_comm]; exact (mem_orthComp V (vecZMod δ)).mp hδ (vecZMod r) hr)

private theorem bpPath_accepts_xor_orthComp {n : Nat} {P : LinearBP n} {V : LinearSubspace n}
    {δ : Assignment n} (hδ : vecZMod δ ∈ orthComp V) {a b : Nat}
    (p : BPPath P a b) (hp : ∀ r ∈ p.queries, vecZMod r ∈ V) (x : Assignment n) :
    p.accepts (vecXor x δ) = p.accepts x := by
  induction p with
  | nil _ _ => rfl
  | cons hu _ _ r ih =>
      dsimp only [BPPath.accepts]
      rw [f2Dot_xor_right, orth_f2Dot_eq_false hδ (hp _ List.mem_cons_self), Bool.xor_false,
        ih fun q hq => hp q (List.mem_cons_of_mem _ hq)]

private theorem linClause_eval_xor_orthComp {n : Nat} {V : LinearSubspace n}
    {δ : Assignment n} (hδ : vecZMod δ ∈ orthComp V) (C : LinClause n)
    (hC : ∀ l ∈ C, vecZMod l.vec ∈ V) (x : Assignment n) :
    C.eval (vecXor x δ) = C.eval x := by
  induction C with
  | nil => rfl
  | cons l ls ih =>
      dsimp only [LinClause.eval] at ih ⊢
      simp only [List.any_cons]
      have hevl : l.eval (vecXor x δ) = l.eval x := by
        rw [Bool.eq_iff_iff, linLit_eval_iff_f2Dot, linLit_eval_iff_f2Dot,
          f2Dot_xor_right, orth_f2Dot_eq_false hδ (hC l List.mem_cons_self), Bool.xor_false]
      rw [hevl, ih fun l' hl' => hC l' (List.mem_cons_of_mem _ hl')]

private theorem bpPath_snoc_exists {n : Nat} {P : LinearBP n} :
    ∀ {u w : Nat} (p : BPPath P u w) (k : Nat), p.length = k + 1 →
      ∃ (mid : Nat) (hm : mid < P.numInner) (br : Bool) (_hc : P.child ⟨mid, hm⟩ br = w)
        (pref : BPPath P u mid), pref.length = k ∧ ∀ x,
        p.accepts x = (pref.accepts x && decide (f2Dot (P.nodes ⟨mid, hm⟩).query x = br))
  | _, _, .nil _ _, _, h => by simp [BPPath.length] at h
  | _, _, .cons ha br hc rest, k, hlen => by
      cases rest with
      | nil _ _ =>
          simp [BPPath.length] at hlen; subst hlen
          refine ⟨_, ha, br, hc, .nil _ (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)), rfl,
            fun x => by simp [BPPath.accepts]⟩
      | cons h2 b2 c2 r2 =>
          rw [BPPath.length] at hlen
          cases k with
          | zero => simp [BPPath.length] at hlen
          | succ k' =>
              obtain ⟨m, hm, bm, cm, pref', hpl, hacc⟩ :=
                bpPath_snoc_exists (.cons h2 b2 c2 r2) k' (Nat.succ.inj hlen)
              refine ⟨m, hm, bm, cm, .cons ha br hc pref', by simp [BPPath.length, hpl], fun x => ?_⟩
              dsimp only [BPPath.accepts]
              change (decide (f2Dot (P.nodes ⟨_, ha⟩).query x = br) &&
                (BPPath.cons h2 b2 c2 r2).accepts x) = _
              rw [hacc x, Bool.and_assoc]

private theorem bpPath_exists_accepts_of_weaklyRO {n : Nat} {P : LinearBP n}
    (hw : IsWeaklyReadOnce P) : ∀ {v : Nat} (p : BPPath P 0 v), ∃ x : Assignment n, p.accepts x = true := by
  suffices hlen : ∀ (k : Nat) {v : Nat} (p : BPPath P 0 v), p.length = k →
      ∃ x : Assignment n, p.accepts x = true from fun {v} p => hlen p.length p rfl
  intro k
  induction k with
  | zero =>
      intro v p hp
      cases p with
      | nil _ _ => exact ⟨fun _ => false, rfl⟩
      | cons _ _ _ _ => simp [BPPath.length] at hp
  | succ k' ih =>
      intro v p hp
      obtain ⟨mid, hm, br, _, pref, hpl, hacc⟩ := bpPath_snoc_exists p k' hp
      obtain ⟨x', hx'⟩ := ih pref hpl
      by_cases hmatch : f2Dot (P.nodes ⟨mid, hm⟩).query x' = br
      · exact ⟨x', by rw [hacc, hx', Bool.true_and, decide_eq_true hmatch]⟩
      · obtain ⟨δ, hδ_orth, hδ_q⟩ := exists_orthComp_dot_one (hw ⟨mid, hm⟩ ⟨pref⟩)
        refine ⟨vecXor x' δ, ?_⟩
        rw [hacc, bpPath_accepts_xor_orthComp hδ_orth pref
          (fun r hr => bpPath_querySpan_le_preSubspace pref (Submodule.subset_span ⟨r, hr, rfl⟩)),
          hx', Bool.true_and, decide_eq_true (by
            rw [f2Dot_xor_right, hδ_q]
            cases h : f2Dot (P.nodes ⟨mid, hm⟩).query x' <;> cases br <;> simp_all)]

private structure RegCompAcc {n : Nat} (P' : LinearBP n) (cnf : CNF n) (k : Nat) where
  builder : DAGResXorBuilder cnf
  owners : List Nat
  owners_len : owners.length = builder.steps.length
  owners_bound : ∀ idx v : Nat, owners[idx]? = some v → v < P'.size
  owners_ge : ∀ idx v : Nat, owners[idx]? = some v → P'.size - k ≤ v
  idx_reach : ∀ idx v : Nat, owners[idx]? = some v → CanReach P' 0 v
  steps_le : builder.steps.length ≤ 3 * k
  nodeClause : Nat → Option (LinClause n)
  nodeIdx : Nat → Option Nat
  reach_iff : ∀ v : Nat, P'.size - k ≤ v → v < P'.size →
    (CanReach P' 0 v ↔ (nodeClause v).isSome ∧ (nodeIdx v).isSome)
  node_spec : ∀ v : Nat, P'.size - k ≤ v → v < P'.size →
    ∀ C idx, nodeClause v = some C → nodeIdx v = some idx →
      builder.clauses[idx]? = some C ∧
      owners[idx]? = some v ∧
      (∀ l ∈ C, vecZMod l.vec ∈ PreSubspace P' v) ∧
      (∀ (p : BPPath P' 0 v) (x : Assignment n), p.accepts x = true → C.eval x = false) ∧
      (∀ hv : v < P'.numInner, ∃ iL iR,
        builder.steps[idx]? = some (.resolve ⟨(P'.nodes ⟨v, hv⟩).query, true⟩ iL iR C))
  resolve_lt_numInner : ∀ (idx v : Nat) (l : LinLit n) (iL iR : Nat) (C : LinClause n),
    owners[idx]? = some v → builder.steps[idx]? = some (.resolve l iL iR C) → v < P'.numInner
  resolve_eq_nodeIdx : ∀ (idx v : Nat) (l : LinLit n) (iL iR : Nat) (C : LinClause n),
    owners[idx]? = some v → builder.steps[idx]? = some (.resolve l iL iR C) → nodeIdx v = some idx
  edge_owner : ∀ a b : Nat, dagXorDirectUses builder.steps a b →
    ∃ va vb, owners[a]? = some va ∧ owners[b]? = some vb ∧
      ((va = vb ∧ some a ≠ nodeIdx va) ∨
       (∃ (hvb : vb < P'.numInner) (br : Bool), P'.child ⟨vb, hvb⟩ br = va ∧ nodeIdx va = some a))

private theorem regStepInner {n : Nat} {P' : LinearBP n} {cnf : CNF n} {k' : Nat}
    (hFull : IsFullBP P') (hwP' : IsWeaklyReadOnce P')
    (acc : RegCompAcc P' cnf k') (hk : k' + 1 ≤ P'.size)
    (hv_reach : CanReach P' 0 (P'.size - (k' + 1)))
    (hv_in : P'.size - (k' + 1) < P'.numInner) :
    Nonempty (RegCompAcc P' cnf (k' + 1)) := by
  classical
  let v := P'.size - (k' + 1)
  have hv_lt : v < P'.size := by omega
  let u := P'.child ⟨v, hv_in⟩ false
  let w := P'.child ⟨v, hv_in⟩ true
  have hu_gt := P'.child_gt ⟨v, hv_in⟩ false
  have hu_lt := P'.child_lt ⟨v, hv_in⟩ false
  have hw_gt := P'.child_gt ⟨v, hv_in⟩ true
  have hw_lt := P'.child_lt ⟨v, hv_in⟩ true
  have hu_ge : P'.size - k' ≤ u := by dsimp only [v, u] at hu_gt ⊢; omega
  have hw_ge : P'.size - k' ≤ w := by dsimp only [v, w] at hw_gt ⊢; omega
  have hu_reach : CanReach P' 0 u := hv_reach.trans (.step hv_in false rfl)
  have hw_reach : CanReach P' 0 w := hv_reach.trans (.step hv_in true rfl)
  obtain ⟨Cu, hCu⟩ := Option.isSome_iff_exists.mp ((acc.reach_iff u hu_ge hu_lt).mp hu_reach).1
  obtain ⟨iu, hiu⟩ := Option.isSome_iff_exists.mp ((acc.reach_iff u hu_ge hu_lt).mp hu_reach).2
  obtain ⟨Cw, hCw⟩ := Option.isSome_iff_exists.mp ((acc.reach_iff w hw_ge hw_lt).mp hw_reach).1
  obtain ⟨iw, hiw⟩ := Option.isSome_iff_exists.mp ((acc.reach_iff w hw_ge hw_lt).mp hw_reach).2
  obtain ⟨hbu, hou, hpre_u, hfal_u, _⟩ := acc.node_spec u hu_ge hu_lt Cu iu hCu hiu
  obtain ⟨hbw, how, hpre_w, hfal_w, _⟩ := acc.node_spec w hw_ge hw_lt Cw iw hCw hiw
  let q := (P'.nodes ⟨v, hv_in⟩).query
  have hPre_eq : ∀ (br : Bool) (ub : Nat) (hub : P'.child ⟨v, hv_in⟩ br = ub)
      (hlub : ub < P'.size) (hrub : CanReach P' 0 ub),
      PreSubspace P' ub = PreSubspace P' v ⊔ Submodule.span (ZMod 2) {vecZMod q} := by
    intro br ub hub hlub hrub
    obtain ⟨pv⟩ := hv_reach
    rw [← hFull v hv_lt ⟨pv⟩ pv, ← hFull ub hlub hrub (pv.snoc hv_in br hub),
      BPPath.snoc_querySpan]
  have hPre_eq_L := hPre_eq false u rfl hu_lt hu_reach
  have hPre_eq_R := hPre_eq true w rfl hw_lt hw_reach
  have hcertL := linNegSum_projLit_cert (PreSubspace P' v) q false Cu
    (fun l hl => hPre_eq_L ▸ hpre_u l hl)
  have hcertR := linNegSum_projLit_cert (PreSubspace P' v) q true Cw
    (fun l hl => hPre_eq_R ▸ hpre_w l hl)
  let Cu' := Cu.map (projLit (PreSubspace P' v) q false)
  let Cw' := Cw.map (projLit (PreSubspace P' v) q true)
  let guardL : LinLit n := ⟨q, true⟩
  let guardR : LinLit n := ⟨q, false⟩
  let certL := Cu.map fun l =>
    if vecZMod l.vec ∈ PreSubspace P' v then (l, [l])
    else (l, [projLit (PreSubspace P' v) q false l, guardL])
  let certR := Cw.map fun l =>
    if vecZMod l.vec ∈ PreSubspace P' v then (l, [l])
    else (l, [projLit (PreSubspace P' v) q true l, guardR])
  have hvL : (DAGResXorStep.weaken iu (guardL :: Cu') certL).isValid
      cnf acc.builder.clauses = true := by dsimp only [DAGResXorStep.isValid]; rw [hbu]; exact hcertL.1
  let p1 := acc.builder.push (.weaken iu (guardL :: Cu') certL) hvL
  let b1 := p1.1.1; let iwL := p1.1.2
  have hi1 := p1.2.2.1; have hm1 := p1.2.2.2.1; have hg1 := p1.2.2.2.2
  have hvR : (DAGResXorStep.weaken iw (guardR :: Cw') certR).isValid
      cnf b1.clauses = true := by
    dsimp only [DAGResXorStep.isValid]; rw [hm1 iw Cw hbw]; exact hcertR.1
  let p2 := b1.push (.weaken iw (guardR :: Cw') certR) hvR
  let b2 := p2.1.1; let iwR := p2.1.2
  have hi2 := p2.2.2.1; have hm2 := p2.2.2.2.1; have hg2 := p2.2.2.2.2
  have hg1' := hm2 iwL (guardL :: Cu') hg1
  have hvRes : (DAGResXorStep.resolve guardL iwL iwR (Cu' ++ Cw')).isValid
      cnf b2.clauses = true := by
    dsimp only [DAGResXorStep.isValid]; rw [hg1', hg2, show guardL.neg = guardR from rfl]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, fun e he => ?_⟩, fun e he => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he'
      · left; rfl
      · right; exact List.mem_append_left _ he'
    · rcases List.mem_cons.mp he with rfl | he'
      · left; rfl
      · right; exact List.mem_append_right _ he'
  let p3 := b2.push (.resolve guardL iwL iwR (Cu' ++ Cw')) hvRes
  let b3 := p3.1.1; let iRes := p3.1.2
  have hi3 := p3.2.2.1; have hm3 := p3.2.2.2.1; have hg3 := p3.2.2.2.2
  let Cv := Cu' ++ Cw'
  let owners3 := acc.owners ++ [v, v, v]
  have hb3_steps : b3.steps = acc.builder.steps ++
      [.weaken iu (guardL :: Cu') certL, .weaken iw (guardR :: Cw') certR,
       .resolve guardL iwL iwR Cv] := by
    change ((acc.builder.steps ++ [.weaken iu (guardL :: Cu') certL]) ++
      [.weaken iw (guardR :: Cw') certR]) ++ [.resolve guardL iwL iwR Cv] = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hfal_v : ∀ (p : BPPath P' 0 v) (x : Assignment n),
      p.accepts x = true → LinClause.eval Cv x = false := by
    intro p x hp_acc
    obtain ⟨δ, hδ_orth, hδ_q⟩ := exists_orthComp_dot_one (hwP' ⟨v, hv_in⟩ ⟨p⟩)
    have hp_flip : p.accepts (vecXor x δ) = true := by
      rw [bpPath_accepts_xor_orthComp hδ_orth p
        (fun r hr => bpPath_querySpan_le_preSubspace p (Submodule.subset_span ⟨r, hr, rfl⟩)) x]
      exact hp_acc
    have hbr_fal : ∀ (br : Bool) (Cb : LinClause n) (ub : Nat) (hub : P'.child ⟨v, hv_in⟩ br = ub)
        (hsp : PreSubspace P' ub = PreSubspace P' v ⊔ Submodule.span (ZMod 2) {vecZMod q})
        (hpr : ∀ l ∈ Cb, vecZMod l.vec ∈ PreSubspace P' ub)
        (hfa : ∀ (pb : BPPath P' 0 ub) (y : Assignment n), pb.accepts y = true → Cb.eval y = false),
        LinClause.eval (Cb.map (projLit (PreSubspace P' v) q br)) x = false := by
      intro br Cb ub hub hsp hpr hfa
      have hcb := (linNegSum_projLit_cert (PreSubspace P' v) q br Cb (fun l hl => hsp ▸ hpr l hl)).2
      by_cases hm : f2Dot q x = br
      · have hbf := hfa (p.snoc hv_in br hub) x (by
          dsimp only [BPPath.snoc]; rw [BPPath.append_accepts]
          simp [hp_acc, BPPath.accepts, show (P'.nodes ⟨v, hv_in⟩).query = q from rfl, hm])
        rw [linClause_eval_eq_false_iff]; intro l' hl'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        rw [(projLit_spec (PreSubspace P' v) q br l (hsp ▸ hpr l hl)).2.1 x hm]
        exact (linClause_eval_eq_false_iff Cb x).mp hbf l hl
      · have hqx' : f2Dot q (vecXor x δ) = br := by
          rw [f2Dot_xor_right, hδ_q]; cases h : f2Dot q x <;> cases br <;> simp_all
        have hbf := hfa (p.snoc hv_in br hub) (vecXor x δ) (by
          dsimp only [BPPath.snoc]; rw [BPPath.append_accepts]
          simp [hp_flip, BPPath.accepts, show (P'.nodes ⟨v, hv_in⟩).query = q from rfl, hqx'])
        rw [← linClause_eval_xor_orthComp hδ_orth _ hcb x, linClause_eval_eq_false_iff]
        intro l' hl'; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        rw [(projLit_spec (PreSubspace P' v) q br l (hsp ▸ hpr l hl)).2.1 (vecXor x δ) hqx']
        exact (linClause_eval_eq_false_iff Cb (vecXor x δ)).mp hbf l hl
    have h1 := hbr_fal false Cu u rfl hPre_eq_L hpre_u hfal_u
    have h2 := hbr_fal true Cw w rfl hPre_eq_R hpre_w hfal_w
    dsimp only [Cv, LinClause.eval]; rw [List.any_append]
    dsimp only [LinClause.eval] at h1 h2; rw [h1, h2]; rfl
  have hl3_eq : b3.steps.length = acc.builder.steps.length + 3 := by rw [hb3_steps]; simp
  have hiRes : iRes = acc.builder.steps.length + 2 := by
    dsimp only [iRes]; rw [hi3]; dsimp only [b2]; rw [p2.2.1]; dsimp only [b1]; rw [p1.2.1]
  have hiwL : iwL = acc.builder.steps.length := p1.2.2.1
  have hiwR : iwR = acc.builder.steps.length + 1 := by
    dsimp only [iwR]; rw [hi2]; dsimp only [b1]; rw [p1.2.1]
  have hv_lt_k : v < P'.size - k' := by dsimp only [v]; omega
  have how3_keep : ∀ idx' v' : Nat, acc.owners[idx']? = some v' → owners3[idx']? = some v' := by
    intro idx' v' h'
    have hlt : idx' < acc.owners.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h'; cases h'
    dsimp only [owners3]; rw [List.getElem?_append_left hlt]; exact h'
  have how3_inv : ∀ idx' v', owners3[idx']? = some v' →
      (idx' < acc.builder.steps.length ∧ acc.owners[idx']? = some v') ∨
      (v' = v ∧ acc.builder.steps.length ≤ idx' ∧ idx' < acc.builder.steps.length + 3) := by
    intro idx' v' h'; dsimp only [owners3] at h'
    by_cases hlt : idx' < acc.owners.length
    · rw [List.getElem?_append_left hlt] at h'; exact Or.inl ⟨acc.owners_len ▸ hlt, h'⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at h'
      have hdiff : idx' - acc.owners.length < 3 := by
        by_contra hge; rw [List.getElem?_eq_none (by simp; omega)] at h'; cases h'
      have hm := List.mem_of_getElem? h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact Or.inr ⟨by rcases hm with rfl | rfl | rfl <;> rfl, by rw [← acc.owners_len]; omega⟩
  refine ⟨{
    builder := b3
    owners := owners3
    owners_len := by dsimp only [owners3]; rw [hl3_eq, List.length_append, acc.owners_len]; simp
    owners_bound := fun idx' v' h' => by
      rcases how3_inv idx' v' h' with ⟨_, ha⟩ | ⟨rfl, _⟩
      · exact acc.owners_bound _ _ ha
      · exact hv_lt
    owners_ge := fun idx' v' h' => by
      rcases how3_inv idx' v' h' with ⟨_, ha⟩ | ⟨rfl, _⟩
      · exact Nat.le_trans (by omega) (acc.owners_ge _ _ ha)
      · exact Nat.le_refl _
    idx_reach := fun idx' v' h' => by
      rcases how3_inv idx' v' h' with ⟨_, ha⟩ | ⟨rfl, _⟩
      · exact acc.idx_reach _ _ ha
      · exact hv_reach
    steps_le := by rw [hl3_eq]; have := acc.steps_le; omega
    nodeClause := fun x => if x = v then some Cv else acc.nodeClause x
    nodeIdx := fun x => if x = v then some iRes else acc.nodeIdx x
    reach_iff := fun x hx1 hx2 => by
      by_cases hx : x = v <;> simp only [hx, ↓reduceIte]
      · subst hx; exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hv_reach⟩
      · exact acc.reach_iff x (by omega) hx2
    node_spec := fun x hx1 hx2 Cx idx_x hCx hix => by
      by_cases hx : x = v <;> simp only [hx, ↓reduceIte] at hCx hix
      · subst hx; cases hCx; cases hix
        refine ⟨hg3, ?_, fun l hl => ?_, hfal_v, fun _ => ⟨iwL, iwR, ?_⟩⟩
        · dsimp only [owners3]; rw [List.getElem?_append_right (by rw [acc.owners_len, hiRes]; omega),
            show iRes - acc.owners.length = 2 by rw [acc.owners_len, hiRes]; omega]; rfl
        · rcases List.mem_append.mp hl with h1 | h2
          · exact hcertL.2 l h1
          · exact hcertR.2 l h2
        · rw [hb3_steps, List.getElem?_append_right (by rw [hiRes]; omega),
            show iRes - acc.builder.steps.length = 2 by rw [hiRes]; omega]; rfl
      · obtain ⟨hb, ho, hpr, hfa, hre⟩ :=
          acc.node_spec x (by omega) hx2 Cx idx_x hCx hix
        refine ⟨hm3 _ _ (hm2 _ _ (hm1 _ _ hb)), how3_keep _ _ ho, hpr, hfa, fun hxin => ?_⟩
        obtain ⟨jL, jR, hj⟩ := hre hxin
        have hjlt : idx_x < acc.builder.steps.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj; cases hj
        rw [hb3_steps, List.getElem?_append_left hjlt]; exact ⟨jL, jR, hj⟩
    resolve_lt_numInner := fun idx' v' l' iL' iR' C' ho' hst' => by
      rcases how3_inv idx' v' ho' with ⟨hlt, ha⟩ | ⟨rfl, _⟩
      · rw [hb3_steps, List.getElem?_append_left hlt] at hst'
        exact acc.resolve_lt_numInner idx' v' l' iL' iR' C' ha hst'
      · exact hv_in
    resolve_eq_nodeIdx := fun idx' v' l' iL' iR' C' ho' hst' => by
      rcases how3_inv idx' v' ho' with ⟨hlt, ha⟩ | ⟨rfl, hge, _⟩
      · have hne : v' ≠ v := Nat.ne_of_gt (Nat.lt_of_lt_of_le hv_lt_k (acc.owners_ge idx' v' ha))
        rw [hb3_steps, List.getElem?_append_left hlt] at hst'
        simp only [hne, ↓reduceIte]; exact acc.resolve_eq_nodeIdx idx' v' l' iL' iR' C' ha hst'
      · rw [hb3_steps, List.getElem?_append_right hge] at hst'
        have h2 : idx' - acc.builder.steps.length = 2 := by
          have : idx' - acc.builder.steps.length = 0 ∨ idx' - acc.builder.steps.length = 1 ∨
              idx' - acc.builder.steps.length = 2 := by omega
          rcases this with h0 | h1 | h2
          · rw [h0] at hst'; cases hst'
          · rw [h1] at hst'; cases hst'
          · exact h2
        simp only [↓reduceIte, Option.some.injEq]; rw [hiRes]; omega
    edge_owner := fun a b hab => by
      dsimp only [dagXorDirectUses] at hab
      by_cases hltb : b < acc.builder.steps.length
      · have hab' : dagXorDirectUses acc.builder.steps a b := by
          dsimp only [dagXorDirectUses]; rw [hb3_steps, List.getElem?_append_left hltb] at hab; exact hab
        obtain ⟨va, vb, hoa, hob, hdisj⟩ := acc.edge_owner a b hab'
        have hva_ne : va ≠ v := Nat.ne_of_gt (Nat.lt_of_lt_of_le hv_lt_k (acc.owners_ge a va hoa))
        have hvb_ne : vb ≠ v := Nat.ne_of_gt (Nat.lt_of_lt_of_le hv_lt_k (acc.owners_ge b vb hob))
        refine ⟨va, vb, how3_keep _ _ hoa, how3_keep _ _ hob, ?_⟩
        simp only [hva_ne, hvb_ne, ↓reduceIte]; exact hdisj
      · rw [hb3_steps, List.getElem?_append_right (Nat.le_of_not_lt hltb)] at hab
        have hlt3 : b - acc.builder.steps.length < 3 := by
          by_contra hge; rw [List.getElem?_eq_none (by simp; omega)] at hab; cases hab
        have hsub : b - acc.builder.steps.length = 0 ∨ b - acc.builder.steps.length = 1 ∨
            b - acc.builder.steps.length = 2 := by omega
        rcases hsub with h0 | h1 | h2
        · rw [h0] at hab; subst hab
          refine ⟨u, v, how3_keep _ _ hou, ?_, Or.inr ⟨hv_in, false, rfl, ?_⟩⟩
          · dsimp only [owners3]; rw [List.getElem?_append_right (by rw [acc.owners_len]; omega),
              show b - acc.owners.length = 0 by rw [acc.owners_len]; omega]; rfl
          · simp only [show u ≠ v by omega, ↓reduceIte, hiu]
        · rw [h1] at hab; subst hab
          refine ⟨w, v, how3_keep _ _ how, ?_, Or.inr ⟨hv_in, true, rfl, ?_⟩⟩
          · dsimp only [owners3]; rw [List.getElem?_append_right (by rw [acc.owners_len]; omega),
              show b - acc.owners.length = 1 by rw [acc.owners_len]; omega]; rfl
          · simp only [show w ≠ v by omega, ↓reduceIte, hiw]
        · rw [h2] at hab
          change iwL = a ∨ iwR = a at hab
          have hab' : a = acc.builder.steps.length ∨ a = acc.builder.steps.length + 1 := by
            rcases hab with rfl | rfl
            · exact Or.inl hiwL
            · exact Or.inr hiwR
          have how_ab : ∀ x, x = acc.builder.steps.length ∨ x = acc.builder.steps.length + 1 →
              owners3[x]? = some v := by
            intro x hx; dsimp only [owners3]
            rw [List.getElem?_append_right (by rw [acc.owners_len]; omega)]
            rcases hx with rfl | rfl
            · rw [show acc.builder.steps.length - acc.owners.length = 0 by rw [acc.owners_len]; omega]; rfl
            · rw [show acc.builder.steps.length + 1 - acc.owners.length = 1 by rw [acc.owners_len]; omega]; rfl
          refine ⟨v, v, how_ab a hab', ?_, Or.inl ⟨rfl, ?_⟩⟩
          · dsimp only [owners3]; rw [List.getElem?_append_right (by rw [acc.owners_len]; omega),
              show b - acc.owners.length = 2 by rw [acc.owners_len]; omega]; rfl
          · simp only [↓reduceIte, ne_eq, Option.some.injEq]
            rcases hab' with rfl | rfl <;> rw [hiRes] <;> omega }⟩

private theorem regStepSink {n : Nat} {P' : LinearBP n} {cnf : CNF n} {k' : Nat}
    (hwP' : IsWeaklyReadOnce P') (sinkAx : Fin P'.numSinks → Clause n)
    (hsinkAx_mem : ∀ s', sinkAx s' ∈ cnf)
    (hsinkAx_falsifies : ∀ (s : Nat) (hs : s < P'.numSinks) (p : BPPath P' 0 (P'.numInner + s))
      (x : Assignment n), p.accepts x = true → (sinkAx ⟨s, hs⟩).eval x = false)
    (acc : RegCompAcc P' cnf k') (hk : k' + 1 ≤ P'.size)
    (hv_reach : CanReach P' 0 (P'.size - (k' + 1))) (hv_n : ¬ P'.size - (k' + 1) < P'.numInner) :
    Nonempty (RegCompAcc P' cnf (k' + 1)) := by
  let v := P'.size - (k' + 1)
  have hv_lt : v < P'.size := by omega
  let s := v - P'.numInner
  have hs : s < P'.numSinks := by dsimp only [LinearBP.size] at hv_lt; omega
  have hv_eq : P'.numInner + s = v := by omega
  let Cs := sinkAx ⟨s, hs⟩
  let Clin := clauseToLinClause Cs
  have hvS : (DAGResXorStep.axiomClause Cs).isValid cnf acc.builder.clauses = true :=
    decide_eq_true (hsinkAx_mem ⟨s, hs⟩)
  let p1 := acc.builder.push (.axiomClause Cs) hvS
  let b1 := p1.1.1; let iS := p1.1.2
  have hl1 := p1.2.1; have hm1 := p1.2.2.2.1; have hg1 := p1.2.2.2.2
  have hb1_steps : b1.steps = acc.builder.steps ++ [.axiomClause Cs] := rfl
  let owners1 := acc.owners ++ [v]
  have hfal_s : ∀ (p : BPPath P' 0 v) (x : Assignment n), p.accepts x = true → Clin.eval x = false := by
    intro p x hp_acc
    let hp' : BPPath P' 0 (P'.numInner + s) := hv_eq.symm ▸ p
    have hacc_eq : ∀ {w₁ w₂ : Nat} (h : w₁ = w₂) (q : BPPath P' 0 w₁),
        (h ▸ q).accepts x = q.accepts x := by rintro _ _ rfl _; rfl
    dsimp only [Clin]; rw [eval_clauseToLinClause]
    exact hsinkAx_falsifies s hs hp' x (by rw [hacc_eq hv_eq.symm p]; exact hp_acc)
  have hpre_s : ∀ l ∈ Clin, vecZMod l.vec ∈ PreSubspace P' v := by
    intro l hl; by_contra hl_not
    obtain ⟨p⟩ := hv_reach
    obtain ⟨x₀, hx₀⟩ := bpPath_exists_accepts_of_weaklyRO hwP' p
    obtain ⟨δ, hδ_orth, hδ_l⟩ := exists_orthComp_dot_one hl_not
    have hp_flip : p.accepts (vecXor x₀ δ) = true := by
      rw [bpPath_accepts_xor_orthComp hδ_orth p
        (fun r hr => bpPath_querySpan_le_preSubspace p (Submodule.subset_span ⟨r, hr, rfl⟩)) x₀]
      exact hx₀
    have hf0 := (linClause_eval_eq_false_iff Clin x₀).mp (hfal_s p x₀ hx₀) l hl
    have hf1 := (linClause_eval_eq_false_iff Clin (vecXor x₀ δ)).mp
      (hfal_s p (vecXor x₀ δ) hp_flip) l hl
    have hne : l.eval (vecXor x₀ δ) ≠ l.eval x₀ := by
      rw [ne_eq, Bool.eq_iff_iff, linLit_eval_iff_f2Dot, linLit_eval_iff_f2Dot,
        f2Dot_xor_right, hδ_l]
      cases f2Dot l.vec x₀ <;> cases l.rhs <;> decide
    rw [hf0, hf1] at hne; exact hne rfl
  have how1_keep : ∀ idx' v' : Nat, acc.owners[idx']? = some v' → owners1[idx']? = some v' := by
    intro idx' v' h'
    have hlt : idx' < acc.owners.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h'; cases h'
    dsimp only [owners1]; rw [List.getElem?_append_left hlt]; exact h'
  have how1_inv : ∀ idx' v', owners1[idx']? = some v' →
      (idx' < acc.builder.steps.length ∧ acc.owners[idx']? = some v') ∨
      (v' = v ∧ idx' = acc.builder.steps.length) := by
    intro idx' v' h'; dsimp only [owners1] at h'
    by_cases hlt : idx' < acc.owners.length
    · rw [List.getElem?_append_left hlt] at h'; exact Or.inl ⟨acc.owners_len ▸ hlt, h'⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at h'
      have h0 : idx' - acc.owners.length = 0 := by
        by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at h'; cases h'
      have hm := List.mem_of_getElem? h'; simp at hm; subst hm
      exact Or.inr ⟨rfl, by rw [← acc.owners_len]; omega⟩
  have hv_lt_k : v < P'.size - k' := by dsimp only [v]; omega
  refine ⟨{
    builder := b1
    owners := owners1
    owners_len := by dsimp only [owners1]; rw [hl1, List.length_append, acc.owners_len]; simp
    owners_bound := fun idx' v' h' => by
      rcases how1_inv idx' v' h' with ⟨_, ha⟩ | ⟨rfl, _⟩
      · exact acc.owners_bound _ _ ha
      · exact hv_lt
    owners_ge := fun idx' v' h' => by
      rcases how1_inv idx' v' h' with ⟨_, ha⟩ | ⟨rfl, _⟩
      · exact Nat.le_trans (by omega) (acc.owners_ge _ _ ha)
      · exact Nat.le_refl _
    idx_reach := fun idx' v' h' => by
      rcases how1_inv idx' v' h' with ⟨_, ha⟩ | ⟨rfl, _⟩
      · exact acc.idx_reach _ _ ha
      · exact hv_reach
    steps_le := by rw [hl1]; have := acc.steps_le; omega
    nodeClause := fun x => if x = v then some Clin else acc.nodeClause x
    nodeIdx := fun x => if x = v then some iS else acc.nodeIdx x
    reach_iff := fun x hx1 hx2 => by
      by_cases hx : x = v <;> simp only [hx, ↓reduceIte]
      · subst hx; exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hv_reach⟩
      · exact acc.reach_iff x (by omega) hx2
    node_spec := fun x hx1 hx2 Cx idx_x hCx hix => by
      by_cases hx : x = v <;> simp only [hx, ↓reduceIte] at hCx hix
      · subst hx; cases hCx; cases hix
        refine ⟨hg1, ?_, hpre_s, hfal_s, fun h => False.elim (hv_n h)⟩
        dsimp only [owners1]; rw [List.getElem?_append_right (by rw [acc.owners_len]; omega),
          show iS - acc.owners.length = 0 by rw [acc.owners_len]; omega]; rfl
      · obtain ⟨hb, ho, hpr, hfa, hre⟩ :=
          acc.node_spec x (by omega) hx2 Cx idx_x hCx hix
        refine ⟨hm1 _ _ hb, how1_keep _ _ ho, hpr, hfa, fun hxin => ?_⟩
        obtain ⟨jL, jR, hj⟩ := hre hxin
        have hjlt : idx_x < acc.builder.steps.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj; cases hj
        rw [hb1_steps, List.getElem?_append_left hjlt]; exact ⟨jL, jR, hj⟩
    resolve_lt_numInner := fun idx' v' l' iL' iR' C' ho' hst' => by
      rcases how1_inv idx' v' ho' with ⟨hlt, ha⟩ | ⟨_, heq⟩
      · rw [hb1_steps, List.getElem?_append_left hlt] at hst'
        exact acc.resolve_lt_numInner idx' v' l' iL' iR' C' ha hst'
      · rw [hb1_steps, heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hst'
        cases hst'
    resolve_eq_nodeIdx := fun idx' v' l' iL' iR' C' ho' hst' => by
      rcases how1_inv idx' v' ho' with ⟨hlt, ha⟩ | ⟨_, heq⟩
      · have hne : v' ≠ v := Nat.ne_of_gt (Nat.lt_of_lt_of_le hv_lt_k (acc.owners_ge idx' v' ha))
        rw [hb1_steps, List.getElem?_append_left hlt] at hst'
        simp only [hne, ↓reduceIte]; exact acc.resolve_eq_nodeIdx idx' v' l' iL' iR' C' ha hst'
      · rw [hb1_steps, heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hst'
        cases hst'
    edge_owner := fun a b hab => by
      dsimp only [dagXorDirectUses] at hab
      by_cases hltb : b < acc.builder.steps.length
      · have hab' : dagXorDirectUses acc.builder.steps a b := by
          dsimp only [dagXorDirectUses]; rw [hb1_steps, List.getElem?_append_left hltb] at hab; exact hab
        obtain ⟨va, vb, hoa, hob, hdisj⟩ := acc.edge_owner a b hab'
        have hva_ne : va ≠ v := Nat.ne_of_gt (Nat.lt_of_lt_of_le hv_lt_k (acc.owners_ge a va hoa))
        have hvb_ne : vb ≠ v := Nat.ne_of_gt (Nat.lt_of_lt_of_le hv_lt_k (acc.owners_ge b vb hob))
        refine ⟨va, vb, how1_keep _ _ hoa, how1_keep _ _ hob, ?_⟩
        simp only [hva_ne, hvb_ne, ↓reduceIte]; exact hdisj
      · rw [hb1_steps, List.getElem?_append_right (Nat.le_of_not_lt hltb)] at hab
        have h0 : b - acc.builder.steps.length = 0 := by
          by_contra hne; rw [List.getElem?_eq_none (by simp; omega)] at hab; cases hab
        rw [h0] at hab; cases hab }⟩

private def regStepUnreach {n : Nat} {P' : LinearBP n} {cnf : CNF n} {k' : Nat}
    (acc : RegCompAcc P' cnf k') (hk : k' + 1 ≤ P'.size)
    (hv_unreach : ¬ CanReach P' 0 (P'.size - (k' + 1))) :
    RegCompAcc P' cnf (k' + 1) :=
  let v := P'.size - (k' + 1)
  { builder := acc.builder
    owners := acc.owners
    owners_len := acc.owners_len
    owners_bound := acc.owners_bound
    owners_ge := fun idx' v' h' => Nat.le_trans (by omega) (acc.owners_ge idx' v' h')
    idx_reach := acc.idx_reach
    steps_le := by have := acc.steps_le; omega
    nodeClause := fun x => if x = v then none else acc.nodeClause x
    nodeIdx := fun x => if x = v then none else acc.nodeIdx x
    reach_iff := fun x hx1 hx2 => by
      have hv_def : v = P'.size - (k' + 1) := rfl
      by_cases hx : x = v <;> simp only [hx, ↓reduceIte]
      · subst hx; simp [hv_def, hv_unreach]
      · exact acc.reach_iff x (by rw [← hv_def] at hx1; omega) hx2
    node_spec := fun x hx1 hx2 Cx idx_x hCx hix => by
      have hv_def : v = P'.size - (k' + 1) := rfl
      by_cases hx : x = v <;> simp only [hx, ↓reduceIte] at hCx hix
      · cases hCx
      · exact acc.node_spec x (by rw [← hv_def] at hx1; omega) hx2 Cx idx_x hCx hix
    resolve_lt_numInner := acc.resolve_lt_numInner
    resolve_eq_nodeIdx := fun idx' v' l' iL' iR' C' ho' hst' => by
      have hne : v' ≠ v := by have := acc.owners_ge idx' v' ho'; omega
      simp only [hne, ↓reduceIte]; exact acc.resolve_eq_nodeIdx idx' v' l' iL' iR' C' ho' hst'
    edge_owner := fun a b hab => by
      obtain ⟨va, vb, hoa, hob, hdisj⟩ := acc.edge_owner a b hab
      have hva_ne : va ≠ v := by have := acc.owners_ge a va hoa; omega
      have hvb_ne : vb ≠ v := by have := acc.owners_ge b vb hob; omega
      refine ⟨va, vb, hoa, hob, ?_⟩; simp only [hva_ne, hvb_ne, ↓reduceIte]; exact hdisj }

/-- **Theorem 20 Part 2 (`gpt22_thm20_part2_weaklyRO_to_regularResXor`, `[F-GPT22-5]` repaired):**
Every weakly read-once `LinearBPSearchSolver cnf` of BP size `s` in `n` variables compiles to a
regular parity-resolution refutation `π : RegularResXorProof cnf` of size at most
`3 * (2 * n + 1) * s + 1`. -/
theorem gpt22_thm20_part2_weaklyRO_to_regularResXor {n : Nat} {cnf : CNF n}
    (S : LinearBPSearchSolver cnf) (hw : IsWeaklyReadOnce S.bp) :
    ∃ π : RegularResXorProof cnf, π.size ≤ 3 * (2 * n + 1) * S.size + 1 := by
  classical
  have hL16 := gpt22_lemma16_repaired_full_bp (Or.inl hw)
  let P' : LinearBP n := mkFullBP S.bp
  have hFull : IsFullBP P' := hL16.2.1
  have hP'sz : P'.size ≤ (2 * n + 1) * S.bp.size := hL16.2.2.1
  have hwP' : IsWeaklyReadOnce P' := hL16.2.2.2.2.2.1 hw
  have hP'_sink_exists : ∀ s' : Fin P'.numSinks, ∃ s₀ : Fin S.bp.numSinks,
      ∀ (p : BPPath P' 0 (P'.numInner + s'.val)) (x : Assignment n),
        p.accepts x = true → (S.sinkClause s₀).eval x = false := by
    intro s'
    obtain ⟨s₀, hs₀⟩ := PNP.GPT22FullBPAndRefutationCore.mkFullBP_sink_to_orig_path S.bp s'
    exact ⟨s₀, fun p x hacc => let ⟨qp, hqp⟩ := hs₀ p x hacc; S.falsifies s₀.val s₀.isLt qp x hqp⟩
  let sinkAx (s' : Fin P'.numSinks) : Clause n := S.sinkClause (hP'_sink_exists s').choose
  have hsinkAx_mem : ∀ s' : Fin P'.numSinks, sinkAx s' ∈ cnf := fun s' => S.mem_cnf _
  have hsinkAx_falsifies : ∀ (s : Nat) (hs : s < P'.numSinks)
      (p : BPPath P' 0 (P'.numInner + s)) (x : Assignment n),
      p.accepts x = true → (sinkAx ⟨s, hs⟩).eval x = false :=
    fun s hs p x hacc => (hP'_sink_exists ⟨s, hs⟩).choose_spec p x hacc
  have hcomp : ∀ k : Nat, k ≤ P'.size → Nonempty (RegCompAcc P' cnf k) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨{
          builder := DAGResXorBuilder.empty cnf
          owners := []
          owners_len := rfl
          owners_bound := fun _ _ h => by cases h
          owners_ge := fun _ _ h => by cases h
          idx_reach := fun _ _ h => by cases h
          steps_le := by simp [DAGResXorBuilder.empty]
          nodeClause := fun _ => none
          nodeIdx := fun _ => none
          reach_iff := fun _ _ _ => by omega
          node_spec := fun _ _ _ => by omega
          resolve_lt_numInner := fun _ _ _ _ _ _ h => by cases h
          resolve_eq_nodeIdx := fun _ _ _ _ _ _ h => by cases h
          edge_owner := fun _ _ h => by
            dsimp only [dagXorDirectUses, DAGResXorBuilder.empty] at h; simp at h }⟩
    | succ k' ih =>
        intro hk
        obtain ⟨acc⟩ := ih (Nat.le_of_succ_le hk)
        by_cases hr : CanReach P' 0 (P'.size - (k' + 1))
        · by_cases hi : P'.size - (k' + 1) < P'.numInner
          · exact regStepInner hFull hwP' acc hk hr hi
          · exact regStepSink hwP' sinkAx hsinkAx_mem hsinkAx_falsifies acc hk hr hi
        · exact ⟨regStepUnreach acc hk hr⟩
  obtain ⟨acc⟩ := hcomp P'.size (Nat.le_refl _)
  have h0_some := (acc.reach_iff 0 (by simp) P'.nonempty).mp (.refl P' P'.nonempty)
  obtain ⟨C0, hC0⟩ := Option.isSome_iff_exists.mp h0_some.1
  obtain ⟨i0, hi0⟩ := Option.isSome_iff_exists.mp h0_some.2
  obtain ⟨hb0, _, hpre0, hfal0, _⟩ := acc.node_spec 0 (by simp) P'.nonempty C0 i0 hC0 hi0
  have hPre0_bot : PreSubspace P' 0 = ⊥ := preSubspace_root P'
  have hC0_all : ∀ l ∈ C0, l = ⟨f2Zero n, true⟩ := by
    intro l hl
    have hlvec : l.vec = f2Zero n := by
      apply vecZMod_injective n; change vecZMod l.vec = vecZMod (vecZero n)
      rw [vecZMod_zero, ← Submodule.mem_bot (R := ZMod 2), ← hPre0_bot]; exact hpre0 l hl
    have hlf := (linClause_eval_eq_false_iff C0 (fun _ => false)).mp
      (hfal0 (.nil 0 P'.nonempty) (fun _ => false) rfl) l hl
    have hl_rhs : l.rhs = true := by
      cases h : l.rhs
      · exfalso
        have ht : l.eval (fun _ => false) = true := by
          rw [linLit_eval_iff_f2Dot, hlvec]
          change f2Dot (vecZero n) (fun _ => false) = l.rhs
          rw [f2Dot_zero_left, h]
        rw [ht] at hlf; cases hlf
      · rfl
    cases l; dsimp only at hlvec hl_rhs; subst hlvec; subst hl_rhs; rfl
  let finCert : List (LinLit n × LinClause n) := C0.map fun l => (l, [])
  have hfin_valid : (DAGResXorStep.weaken i0 [] finCert).isValid cnf acc.builder.clauses = true := by
    dsimp only [DAGResXorStep.isValid]; rw [hb0]; dsimp only [isLinWeakenCert, finCert]
    rw [List.all_eq_true]; intro l hl
    refine List.any_eq_true.mpr ⟨(l, []), List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
    rw [hC0_all l hl]
    have hneg_nil : linNegSum ([] : LinClause n) = ({ vec := f2Zero n, rhs := true } : LinLit n).neg := rfl
    simp [hneg_nil]
  let pFin := acc.builder.push (.weaken i0 [] finCert) hfin_valid
  let bFin := pFin.1.1
  let iFin := pFin.1.2
  have hlFin : bFin.steps.length = acc.builder.steps.length + 1 := pFin.2.1
  have hiFin : iFin = acc.builder.steps.length := pFin.2.2.1
  have hne : bFin.steps ≠ [] := fun h => by rw [h, List.length_nil] at hlFin; omega
  have hlast_eq : bFin.clauses[bFin.steps.length - 1]? = some [] := by
    rw [show bFin.steps.length - 1 = iFin by rw [hlFin, hiFin]; simp]
    exact pFin.2.2.2.2
  let δ : DAGResXorProof cnf :=
    ⟨bFin.steps, bFin.valid, hne, (bFin.finish hne hlast_eq).1.last_nil⟩
  have hδ_sz : δ.size = bFin.steps.length := rfl
  have hδ_steps : δ.steps = acc.builder.steps ++ [.weaken i0 [] finCert] := rfl
  have hreg : IsRegularDAGResXor δ := by
    have hreach_pref : ∀ {x y : Nat}, dagXorReach δ.steps x y → y < acc.builder.steps.length →
        x < acc.builder.steps.length ∧ dagXorReach acc.builder.steps x y := by
      intro x y hxy
      induction hxy with
      | refl => intro hy; exact ⟨hy, .refl⟩
      | tail _ hzy ih =>
          intro hy
          have hzy_restrict : ∀ {z w : Nat}, dagXorDirectUses δ.steps z w →
              w < acc.builder.steps.length → dagXorDirectUses acc.builder.steps z w :=
            fun hzw hw => by
              dsimp only [dagXorDirectUses] at hzw ⊢
              rw [hδ_steps, List.getElem?_append_left hw] at hzw; exact hzw
          have hzy' := hzy_restrict hzy hy
          obtain ⟨_, _, hoz, _, _⟩ := acc.edge_owner _ _ hzy'
          have hlt_len : ∀ {idx val : Nat},
              acc.owners[idx]? = some val → idx < acc.builder.steps.length := by
            intro idx val hidx
            rw [← acc.owners_len]; by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx; cases hidx
          obtain ⟨hx_lt, hxz⟩ := ih (hlt_len hoz)
          exact ⟨hx_lt, .tail hxz hzy'⟩
    have howner_mono : ∀ {x y : Nat}, dagXorReach acc.builder.steps x y →
        ∀ vx vy, acc.owners[x]? = some vx → acc.owners[y]? = some vy →
        vy ≤ vx ∧ CanReach P' vy vx := by
      intro x y hxy
      induction hxy with
      | refl =>
          intro vx vy hox hoy; rw [hox] at hoy; cases hoy
          exact ⟨Nat.le_refl _, .refl P' (acc.owners_bound _ _ hox)⟩
      | tail _ hzy ih =>
          intro vx vy hox hoy
          obtain ⟨vz, vy', hoz, hoy', hdisj⟩ := acc.edge_owner _ _ hzy
          rw [hoy] at hoy'; cases hoy'
          obtain ⟨hle_zx, hreach_zx⟩ := ih vx vz hox hoz
          rcases hdisj with ⟨rfl, _⟩ | ⟨hvy, br, hch, _⟩
          · exact ⟨hle_zx, hreach_zx⟩
          · have hlt := P'.child_gt ⟨vy, hvy⟩ br; rw [hch] at hlt
            exact ⟨Nat.le_trans (Nat.le_of_lt hlt) hle_zx, (CanReach.step hvy br hch).trans hreach_zx⟩
    have hstep_res_info : ∀ (x : Nat), x < acc.builder.steps.length → ∀ (lx : LinLit n)
        (xL xR : Nat) (Cx : LinClause n), acc.builder.steps[x]? = some (.resolve lx xL xR Cx) →
        ∃ vx, acc.owners[x]? = some vx ∧ ∃ (hvx : vx < P'.numInner),
          CanReach P' 0 vx ∧ acc.nodeIdx vx = some x ∧
          lx = ⟨(P'.nodes ⟨vx, hvx⟩).query, true⟩ := by
      intro x hx lx xL xR Cx hst
      have hlen_x : x < acc.owners.length := acc.owners_len ▸ hx
      let vx := acc.owners[x]'hlen_x
      have hox : acc.owners[x]? = some vx := List.getElem?_eq_getElem hlen_x
      have hvx_in := acc.resolve_lt_numInner x vx lx xL xR Cx hox hst
      have hreach_vx := acc.idx_reach x vx hox
      have hnode_vx := acc.resolve_eq_nodeIdx x vx lx xL xR Cx hox hst
      have hvx_some := (acc.reach_iff vx (acc.owners_ge x vx hox)
        (acc.owners_bound x vx hox)).mp hreach_vx
      obtain ⟨Cvx, hCvx⟩ := Option.isSome_iff_exists.mp hvx_some.1
      obtain ⟨_, _, _, _, hres⟩ := acc.node_spec vx (acc.owners_ge x vx hox)
        (acc.owners_bound x vx hox) Cvx x hCvx hnode_vx
      obtain ⟨_, _, hi'⟩ := hres hvx_in; rw [hi'] at hst; cases hst
      exact ⟨vx, hox, hvx_in, hreach_vx, hnode_vx, rfl⟩
    intro a ha l aL aR Ca ha_res _ hbad
    have ha_get : δ.steps[a]? = some (.resolve l aL aR Ca) :=
      (List.getElem?_eq_getElem ha).trans (congrArg some ha_res)
    have ha_lt_acc : a < acc.builder.steps.length := by
      by_contra hge
      have ha_eq : a = iFin := by rw [hδ_steps, List.length_append] at ha; simp at ha; omega
      rw [hδ_steps, ha_eq, hiFin, List.getElem?_append_right (Nat.le_refl _)] at ha_get
      rw [Nat.sub_self] at ha_get; cases ha_get
    have ha_step_acc : acc.builder.steps[a]? = some (.resolve l aL aR Ca) := by
      rw [hδ_steps, List.getElem?_append_left ha_lt_acc] at ha_get; exact ha_get
    obtain ⟨va, hoa, hva_in, hreach_va, ha_node, hl_eq⟩ :=
      hstep_res_info a ha_lt_acc l aL aR Ca ha_step_acc
    obtain ⟨pva⟩ := hreach_va
    apply (by rw [hl_eq]; exact hwP' ⟨va, hva_in⟩ ⟨pva⟩ : vecZMod l.vec ∉ PreSubspace P' va)
    refine Submodule.span_le.mpr ?_ hbad
    rintro w ⟨j, hj, l', jL, jR, C', hj_res, ⟨k, hak, hkj⟩, _, rfl⟩
    have hj_get : δ.steps[j]? = some (.resolve l' jL jR C') :=
      (List.getElem?_eq_getElem hj).trans (congrArg some hj_res)
    have hj_lt_acc : j < acc.builder.steps.length := by
      by_contra hge
      have hj_eq : j = iFin := by rw [hδ_steps, List.length_append] at hj; simp at hj; omega
      rw [hδ_steps, hj_eq, hiFin, List.getElem?_append_right (Nat.le_refl _)] at hj_get
      rw [Nat.sub_self] at hj_get; cases hj_get
    have hj_step_acc : acc.builder.steps[j]? = some (.resolve l' jL jR C') := by
      rw [hδ_steps, List.getElem?_append_left hj_lt_acc] at hj_get; exact hj_get
    obtain ⟨vj, hoj, hvj_in, hreach_vj, _, hl'_eq⟩ :=
      hstep_res_info j hj_lt_acc l' jL jR C' hj_step_acc
    obtain ⟨hk_lt_acc, hkj_acc⟩ := hreach_pref hkj hj_lt_acc
    have hak_acc : dagXorDirectUses acc.builder.steps a k := by
      dsimp only [dagXorDirectUses] at hak ⊢
      rw [hδ_steps, List.getElem?_append_left hk_lt_acc] at hak; exact hak
    obtain ⟨va', vk, hoa', hok, hdisj⟩ := acc.edge_owner a k hak_acc
    rw [hoa] at hoa'; cases hoa'
    have hvk_lt_va : vk < va ∧ CanReach P' vk va := by
      rcases hdisj with ⟨_, hne⟩ | ⟨hvk, br, hch, _⟩
      · exfalso; exact hne ha_node.symm
      · have hlt := P'.child_gt ⟨vk, hvk⟩ br; rw [hch] at hlt; exact ⟨hlt, .step hvk br hch⟩
    obtain ⟨hvj_le_vk, hreach_vj_vk⟩ := howner_mono hkj_acc vk vj hok hoj
    have hvj_lt_va : vj < va := Nat.lt_of_le_of_lt hvj_le_vk hvk_lt_va.1
    obtain ⟨pvj⟩ := hreach_vj
    obtain ⟨p_mid⟩ := CanReach.trans hreach_vj_vk hvk_lt_va.2
    have hq_mem : (P'.nodes ⟨vj, hvj_in⟩).query ∈ (pvj.append p_mid).queries := by
      rw [BPPath.append_queries]; apply List.mem_append_right
      cases p_mid with | nil => omega | cons _ _ _ _ => exact List.mem_cons_self
    rw [hl'_eq]
    exact bpPath_querySpan_le_preSubspace (pvj.append p_mid)
      (Submodule.subset_span ⟨_, hq_mem, rfl⟩)
  refine ⟨⟨δ, hreg⟩, ?_⟩
  change δ.size ≤ 3 * (2 * n + 1) * S.bp.size + 1
  rw [hδ_sz, hlFin]
  have hle := Nat.le_trans acc.steps_le (Nat.mul_le_mul_left 3 hP'sz)
  rw [← Nat.mul_assoc] at hle
  omega

end PNP.GPT22AverageCaseAndRegularResXorCore
